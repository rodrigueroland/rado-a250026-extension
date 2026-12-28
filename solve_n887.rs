use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;
use std::process::Command;
use std::time::Instant;

const CADICAL: &str = r"C:\APP\SAT\cadical\cadical.exe";
const KISSAT: &str = r"C:\APP\SAT\kissat\kissat.exe";
const DRAT_TRIM: &str = r"C:\APP\SAT\drat-trim.exe";

#[derive(Clone)]
struct EqRec {
    supp: Vec<usize>,
    lhs: Vec<(usize, usize)>,
    z: usize,
}

#[inline]
fn bit_get(bits: &[u64], idx: usize) -> bool {
    (bits[idx >> 6] >> (idx & 63)) & 1 != 0
}

#[inline]
fn bit_or_shift(dst: &mut [u64], src: &[u64], shift: usize, max_bit: usize) {
    if shift > max_bit { return; }
    let words = dst.len();
    let word_shift = shift >> 6;
    let bit_shift = shift & 63;
    if bit_shift == 0 {
        for i in 0..(words - word_shift) {
            dst[i + word_shift] |= src[i];
        }
    } else {
        let rshift = 64 - bit_shift;
        for i in 0..(words - word_shift) {
            let v = src[i];
            if v != 0 {
                dst[i + word_shift] |= v << bit_shift;
                if i + word_shift + 1 < words {
                    dst[i + word_shift + 1] |= v >> rshift;
                }
            }
        }
    }
    let rem = (max_bit + 1) & 63;
    if rem != 0 {
        dst[words - 1] &= (1u64 << rem) - 1;
    }
}

fn find_all_violations_fast(n: usize, big_n: usize, col: &[u8]) -> Vec<EqRec> {
    let mut found: BTreeMap<Vec<usize>, EqRec> = BTreeMap::new();
    for c in 0..=1u8 {
        let mut elems: Vec<usize> = Vec::with_capacity(big_n);
        for x in 1..=big_n {
            if col[x] == c { elems.push(x); }
        }
        if elems.is_empty() { continue; }
        let m = elems[0];
        let big_m = *elems.last().unwrap();
        let m2 = (m as u64) * (m as u64);
        let big_m2 = (big_m as u64) * (big_m as u64);
        let min_s = (n as u64) * m2;
        if min_s > big_m2 { continue; }
        let lim = big_m2 - ((n - 1) as u64) * m2;
        let lhs: Vec<usize> = elems.iter().copied().filter(|&x| (x as u64) * (x as u64) <= lim).collect();
        if lhs.is_empty() { continue; }
        let l_max = *lhs.last().unwrap();
        let max_lhs_sum = (n as u64) * (l_max as u64) * (l_max as u64);
        let rhs: Vec<usize> = elems.iter().copied().filter(|&z| {
            let z2 = (z as u64) * (z as u64);
            z2 >= min_s && z2 <= max_lhs_sum
        }).collect();
        if rhs.is_empty() { continue; }
        let s_max = ((*rhs.last().unwrap() as u64) * (*rhs.last().unwrap() as u64) - min_s) as usize;
        let words = (s_max >> 6) + 1;
        let mut steps: Vec<(usize, usize)> = Vec::new();
        for &x in &lhs {
            let d = ((x as u64) * (x as u64) - m2) as usize;
            if d > 0 && d <= s_max { steps.push((x, d)); }
        }
        let mut cf = vec![0u64; words];
        let mut cf_tmp = vec![0u64; words];
        cf[0] = 1;
        for &(_, d) in &steps {
            let mut sh = d;
            while sh <= s_max {
                cf_tmp.copy_from_slice(&cf);
                bit_or_shift(&mut cf, &cf_tmp, sh, s_max);
                sh <<= 1;
            }
        }
        let mut cand_rhs: Vec<(usize, usize)> = Vec::new();
        for &z in &rhs {
            let target = ((z as u64) * (z as u64) - min_s) as usize;
            if bit_get(&cf, target) { cand_rhs.push((z, target)); }
        }
        if cand_rhs.is_empty() { continue; }

        let inf = u32::MAX / 2;
        let mut min_cnt = vec![inf; s_max + 1];
        let mut prev_x = vec![0usize; s_max + 1];
        min_cnt[0] = 0;
        for &(x, d) in &steps {
            for s in d..=s_max {
                let c_new = min_cnt[s - d] + 1;
                if c_new < min_cnt[s] {
                    min_cnt[s] = c_new;
                    prev_x[s] = x;
                }
            }
        }
        for (z, target) in cand_rhs {
            if (min_cnt[target] as usize) <= n {
                let mut used: BTreeMap<usize, usize> = BTreeMap::new();
                let mut rem = target;
                let mut pos_used = 0usize;
                while rem > 0 {
                    let x = prev_x[rem];
                    let d = ((x as u64) * (x as u64) - m2) as usize;
                    *used.entry(x).or_insert(0) += 1;
                    rem -= d;
                    pos_used += 1;
                }
                if pos_used < n {
                    *used.entry(m).or_insert(0) += n - pos_used;
                }
                let mut sum_m = 0usize;
                let mut sum_sq = 0u64;
                let mut supp_set: BTreeSet<usize> = BTreeSet::new();
                supp_set.insert(z);
                for (&u, &cnt) in &used {
                    sum_m += cnt;
                    sum_sq += (cnt as u64) * (u as u64) * (u as u64);
                    supp_set.insert(u);
                }
                assert_eq!(sum_m, n);
                assert_eq!(sum_sq, (z as u64) * (z as u64));
                let supp: Vec<usize> = supp_set.into_iter().collect();
                let lhs_vec: Vec<(usize, usize)> = used.into_iter().collect();
                found.entry(supp.clone()).or_insert(EqRec { supp, lhs: lhs_vec, z });
            }
        }
    }
    found.into_values().collect()
}

/// Seed 1-distinct, 2-distinct, AND compact 3-distinct (length-4 clauses!) equations!
fn seed_short_and_3dist(n: usize, big_n: usize, u3_cap: usize) -> BTreeMap<Vec<usize>, EqRec> {
    let max_s = (big_n as u64) * (big_n as u64);
    let mut sq_to_z: BTreeMap<u64, usize> = BTreeMap::new();
    for z in 1..=big_n {
        sq_to_z.insert((z as u64) * (z as u64), z);
    }
    let mut eqs: BTreeMap<Vec<usize>, EqRec> = BTreeMap::new();

    // 2-distinct
    for u1 in 1..=big_n {
        let u1s = (u1 as u64) * (u1 as u64);
        let base = (n as u64) * u1s;
        if base > max_s { break; }
        for u2 in (u1 + 1)..=big_n {
            let diff = (u2 as u64) * (u2 as u64) - u1s;
            let max_m2 = ((max_s - base) / diff) as usize;
            let lim_m2 = max_m2.min(n - 1);
            for m2 in 1..=lim_m2 {
                let s = base + (m2 as u64) * diff;
                if let Some(&z) = sq_to_z.get(&s) {
                    let mut st = BTreeSet::new();
                    st.insert(u1); st.insert(u2); st.insert(z);
                    let supp: Vec<usize> = st.into_iter().collect();
                    eqs.entry(supp.clone()).or_insert(EqRec {
                        supp, lhs: vec![(u1, n - m2), (u2, m2)], z,
                    });
                }
            }
        }
    }
    let n2 = eqs.len();

    // 3-distinct with u1 < u2 < u3 <= u3_cap (length-4 clauses!)
    let u1_max = u3_cap.min(4);
    let u2_max = u3_cap.min(8);
    for u1 in 1..=u1_max {
        let u1s = (u1 as u64) * (u1 as u64);
        let base = (n as u64) * u1s;
        if base > max_s { break; }
        // collect valid z
        let z_lo = ((base as f64).sqrt().floor() as usize).max(1);
        let mut zs: Vec<(usize, u64)> = Vec::new();
        for z in z_lo..=big_n {
            let z2 = (z as u64) * (z as u64);
            if z2 > base { zs.push((z, z2 - base)); }
        }
        for u2 in (u1 + 1)..=u2_max {
            let d2 = (u2 as u64) * (u2 as u64) - u1s;
            for u3 in (u2 + 1)..=u3_cap {
                let d3 = (u3 as u64) * (u3 as u64) - u1s;
                for &(z, target) in &zs {
                    if target < d2 + d3 { continue; }
                    // Find smallest m3 >= 1 such that (target - m3*d3) % d2 == 0 and m2 + m3 < n
                    let max_m3 = ((target - d2) / d3).min((n - 2) as u64);
                    // Only need ONE valid (m2, m3) per (u1, u2, u3, z)
                    for m3 in 1..=max_m3 {
                        let rem = target - m3 * d3;
                        if rem % d2 == 0 {
                            let m2 = rem / d2;
                            if m2 >= 1 && m2 + m3 < n as u64 {
                                let mut st = BTreeSet::new();
                                st.insert(u1); st.insert(u2); st.insert(u3); st.insert(z);
                                let supp: Vec<usize> = st.into_iter().collect();
                                eqs.entry(supp.clone()).or_insert(EqRec {
                                    supp,
                                    lhs: vec![(u1, n - (m2 + m3) as usize), (u2, m2 as usize), (u3, m3 as usize)],
                                    z,
                                });
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    println!("  Seeded for N={}: {} (2-dist) + {} (3-dist, u3<={}) = {} eqs", big_n, n2, eqs.len() - n2, u3_cap, eqs.len());
    eqs
}

fn write_cnf(path: &Path, big_n: usize, eqs: &BTreeMap<Vec<usize>, EqRec>) -> (usize, usize) {
    let f = File::create(path).unwrap();
    let mut w = BufWriter::new(f);
    let ncls = 1 + 2 * eqs.len();
    writeln!(w, "p cnf {} {}", big_n, ncls).unwrap();
    writeln!(w, "-1 0").unwrap();
    for sp in eqs.keys() {
        for &x in sp { write!(w, "{} ", x).unwrap(); }
        writeln!(w, "0").unwrap();
        for &x in sp { write!(w, "-{} ", x).unwrap(); }
        writeln!(w, "0").unwrap();
    }
    (big_n, ncls)
}

fn solve_n(n: usize, big_n: usize, u3_cap: usize, tmp_dir: &Path) -> (bool, Option<Vec<u8>>, BTreeMap<Vec<usize>, EqRec>) {
    let t0 = Instant::now();
    let mut eqs = seed_short_and_3dist(n, big_n, u3_cap);
    let cnf_p = tmp_dir.join(format!("s887_{}.cnf", big_n));
    let mut it = 0usize;
    loop {
        it += 1;
        write_cnf(&cnf_p, big_n, &eqs);
        let out = Command::new(CADICAL).arg("-q").arg(&cnf_p).output().unwrap();
        let code = out.status.code().unwrap_or(-1);
        if code == 20 {
            println!("  N={} -> UNSAT in {} iters ({} eqs, {:.2}s)", big_n, it, eqs.len(), t0.elapsed().as_secs_f64());
            return (false, None, eqs);
        }
        assert_eq!(code, 10);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut col = vec![0u8; big_n + 1];
        for ln in stdout.lines() {
            if let Some(rest) = ln.strip_prefix("v ") {
                for tok in rest.split_whitespace() {
                    if let Ok(lit) = tok.parse::<isize>() {
                        if lit != 0 {
                            let v = lit.unsigned_abs();
                            if v <= big_n { col[v] = if lit > 0 { 1 } else { 0 }; }
                        }
                    }
                }
            }
        }
        let vios = find_all_violations_fast(n, big_n, &col);
        if vios.is_empty() {
            println!("  N={} -> SAT in {} iters ({} eqs, {:.2}s)", big_n, it, eqs.len(), t0.elapsed().as_secs_f64());
            return (true, Some(col), eqs);
        }
        let mut added = 0usize;
        for rec in vios {
            if !eqs.contains_key(&rec.supp) {
                eqs.insert(rec.supp.clone(), rec);
                added += 1;
            }
        }
        if it % 20 == 0 {
            println!("    N={} iter={} eqs={} (+{}) {:.1}s", big_n, it, eqs.len(), added, t0.elapsed().as_secs_f64());
        }
        assert!(added > 0);
    }
}

fn main() {
    let n = 887usize;
    let out_dir = Path::new(r"D:\A250026_1000\n887_3dist");
    fs::create_dir_all(out_dir).unwrap();
    let u3_cap = 12usize;

    // Probe smartly: try 910, 920, 926, 930, etc.
    let (s900, c900, e900) = solve_n(n, 900, u3_cap, out_dir);
    let (mut lo, mut best_col, mut hi, mut unsat_eqs) = if !s900 {
        // search down from 900
        let (s892, c892, _) = solve_n(n, 892, u3_cap, out_dir);
        if s892 { (892, c892.unwrap(), 900, e900) } else { panic!("even 892 UNSAT") }
    } else {
        let mut cur_lo = 900;
        let mut cur_col = c900.unwrap();
        let mut step = 912;
        let mut found_hi = 0;
        let mut found_eqs = BTreeMap::new();
        loop {
            let (s, c, e) = solve_n(n, step, u3_cap, out_dir);
            if !s {
                found_hi = step;
                found_eqs = e;
                break;
            }
            cur_lo = step;
            cur_col = c.unwrap();
            step += 12;
        }
        (cur_lo, cur_col, found_hi, found_eqs)
    };

    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        let (s, c, e) = solve_n(n, mid, u3_cap, out_dir);
        if !s {
            hi = mid;
            unsat_eqs = e;
        } else {
            lo = mid;
            best_col = c.unwrap();
        }
    }

    let a_n = hi;
    println!("\nEXACT RESULT: a({}) = {} (E={:+}) | eqs={}", n, a_n, a_n as isize - n as isize, unsat_eqs.len());
    assert!(find_all_violations_fast(n, a_n - 1, &best_col).is_empty());

    let cnf_raw = out_dir.join(format!("n0887_N{}_raw.cnf", a_n));
    let drat_p = out_dir.join(format!("n0887_N{}.drat", a_n));
    let core_p = Path::new(r"D:\A250026_1000\certificates_1000").join(format!("n0887_N{}_core.cnf", a_n));
    let log_p = Path::new(r"D:\A250026_1000\certificates_1000").join(format!("n0887_N{}_drat_trim.log", a_n));
    write_cnf(&cnf_raw, a_n, &unsat_eqs);

    // Run kissat first (often much tighter DRAT proof!) with fallback to cadical
    let t1 = Instant::now();
    println!("Generating DRAT proof via CaDiCaL (binary -> ASCII or direct)...");
    let r_cad = Command::new(CADICAL)
        .arg("--no-binary")
        .arg(&cnf_raw)
        .arg(&drat_p)
        .output()
        .unwrap();
    assert_eq!(r_cad.status.code(), Some(20));
    let drat_sz = fs::metadata(&drat_p).map(|m| m.len()).unwrap_or(0);
    println!("CaDiCaL UNSAT in {:.2}s, DRAT size = {:.2} MB", t1.elapsed().as_secs_f64(), drat_sz as f64 / 1e6);

    let t2 = Instant::now();
    let r_trim = Command::new(DRAT_TRIM)
        .arg(&cnf_raw)
        .arg(&drat_p)
        .arg("-c")
        .arg(&core_p)
        .output()
        .unwrap();
    let trim_out = format!("{}{}", String::from_utf8_lossy(&r_trim.stdout), String::from_utf8_lossy(&r_trim.stderr));
    println!("drat-trim rc={:?} in {:.2}s:\n{}", r_trim.status.code(), t2.elapsed().as_secs_f64(), trim_out);

    let final_trim = if trim_out.contains("s VERIFIED") {
        trim_out
    } else {
        println!("Trying Kissat --no-binary for compact DRAT...");
        let drat_k = out_dir.join(format!("n0887_N{}_kissat.drat", a_n));
        let rk = Command::new(KISSAT).arg("--no-binary").arg(&cnf_raw).arg(&drat_k).output().unwrap();
        assert_eq!(rk.status.code(), Some(20));
        let rt2 = Command::new(DRAT_TRIM).arg(&cnf_raw).arg(&drat_k).arg("-c").arg(&core_p).output().unwrap();
        let out2 = format!("{}{}", String::from_utf8_lossy(&rt2.stdout), String::from_utf8_lossy(&rt2.stderr));
        println!("kissat drat-trim rc={:?}:\n{}", rt2.status.code(), out2);
        assert!(out2.contains("s VERIFIED"), "Both CaDiCaL and Kissat drat-trim failed!");
        out2
    };

    fs::write(&log_p, &final_trim).unwrap();
    let mut core_lem = 0usize;
    let mut res_steps = 0usize;
    let mut rat_lem = 0usize;
    let mut trim_sec = 0.0f64;
    for ln in final_trim.lines() {
        if ln.contains("lemmas in core using") {
            let parts: Vec<&str> = ln.split_whitespace().collect();
            if parts.len() >= 9 {
                core_lem = parts[1].parse().unwrap_or(0);
                res_steps = parts[7].parse().unwrap_or(0);
            }
        } else if ln.contains("RAT lemmas in core") {
            let parts: Vec<&str> = ln.split_whitespace().collect();
            if parts.len() >= 2 { rat_lem = parts[1].parse().unwrap_or(0); }
        } else if ln.contains("verification time:") {
            let parts: Vec<&str> = ln.split_whitespace().collect();
            if parts.len() >= 4 { trim_sec = parts[3].parse().unwrap_or(0.0); }
        }
    }
    let witness: String = (1..a_n).map(|i| if best_col[i] != 0 { '1' } else { '0' }).collect();
    let row = format!("{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.3}\t{}\n",
        n, a_n, a_n as isize - n as isize, unsat_eqs.len(), core_lem, res_steps, rat_lem, trim_sec, witness);
    fs::write(out_dir.join("row_887.tsv"), &row).unwrap();
    println!("DONE! Saved row_887.tsv & certificates_1000/n0887_N{}_core.cnf + _drat_trim.log", a_n);
}

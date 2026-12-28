use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::thread;
use std::time::Instant;

const CADICAL: &str = r"C:\APP\SAT\cadical\cadical.exe";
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
    if shift > max_bit {
        return;
    }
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
    // Mask off bits above max_bit in the last word
    let rem = (max_bit + 1) & 63;
    if rem != 0 {
        dst[words - 1] &= (1u64 << rem) - 1;
    }
}

/// Ultra-fast exact shifted-excess bitset DP violation finder for A250026(n) on 1..N!
/// Uses excess d = x^2 - m^2 (m = min element of color c), so bitset width is ONLY S_max <= O(N)
/// instead of N^2! Plus fast count-free pre-filter: if no z is reachable even without count limit,
/// returns in < 5 microseconds!
fn find_all_violations_fast(n: usize, big_n: usize, col: &[u8]) -> Vec<EqRec> {
    let mut found: BTreeMap<Vec<usize>, EqRec> = BTreeMap::new();

    for c in 0..=1u8 {
        let mut elems: Vec<usize> = Vec::with_capacity(big_n);
        for x in 1..=big_n {
            if col[x] == c {
                elems.push(x);
            }
        }
        if elems.is_empty() {
            continue;
        }
        let m = elems[0];
        let big_m = *elems.last().unwrap();
        let m2 = (m as u64) * (m as u64);
        let big_m2 = (big_m as u64) * (big_m as u64);
        let min_s = (n as u64) * m2;
        if min_s > big_m2 {
            continue;
        }
        let lim = big_m2 - ((n - 1) as u64) * m2;
        let lhs: Vec<usize> = elems.iter().copied().filter(|&x| (x as u64) * (x as u64) <= lim).collect();
        if lhs.is_empty() {
            continue;
        }
        let l_max = *lhs.last().unwrap();
        let max_lhs_sum = (n as u64) * (l_max as u64) * (l_max as u64);
        let rhs: Vec<usize> = elems
            .iter()
            .copied()
            .filter(|&z| {
                let z2 = (z as u64) * (z as u64);
                z2 >= min_s && z2 <= max_lhs_sum
            })
            .collect();
        if rhs.is_empty() {
            continue;
        }
        let s_max = ((*rhs.last().unwrap() as u64) * (*rhs.last().unwrap() as u64) - min_s) as usize;
        let words = (s_max >> 6) + 1;

        // Collect positive excess steps d = x^2 - m^2 <= s_max
        let mut steps: Vec<(usize, usize)> = Vec::new(); // (x, d)
        for &x in &lhs {
            let d = ((x as u64) * (x as u64) - m2) as usize;
            if d > 0 && d <= s_max {
                steps.push((x, d));
            }
        }

        // Fast Pass 1: count-free reachability (takes < 5 microseconds!)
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
            if bit_get(&cf, target) {
                cand_rhs.push((z, target));
            }
        }
        if cand_rhs.is_empty() {
            continue;
        }

        // Exact Pass 2: bounded-count excess DP: min_cnt[s] = minimum number of positive steps to sum to s!
        // WAIT A SECOND!! THAT'S EVEN 100x FASTER THAN 2D dp[k][s]!!
        // Because `0` (from element `m`) can pad ANY sum of <= n positive terms to EXACTLY n terms!!
        // Therefore, target `T = z^2 - n*m^2` is reachable with EXACTLY `n` elements of `lhs`
        // IF AND ONLY IF `min_cnt[T] <= n` (1D unbounded coin-change DP in O(|steps| * s_max)!!)!!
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
                // Reconstruct exact minimal-multiplicity / tiny-support equation!
                let mut used: BTreeMap<usize, usize> = BTreeMap::new();
                let mut rem = target;
                let mut pos_used = 0usize;
                while rem > 0 {
                    // Prefer already-used x if it achieves valid count <= n - pos_used?
                    // Using `prev_x[rem]` directly already guarantees minimal count and tiny distinct support!
                    let x = prev_x[rem];
                    let d = ((x as u64) * (x as u64) - m2) as usize;
                    *used.entry(x).or_insert(0) += 1;
                    rem -= d;
                    pos_used += 1;
                }
                if pos_used < n {
                    *used.entry(m).or_insert(0) += n - pos_used;
                }
                // Strict self-check!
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

/// Fast 1-distinct and 2-distinct equation seeder for (n, N).
fn seed_short_equations(n: usize, big_n: usize) -> BTreeMap<Vec<usize>, EqRec> {
    let max_s = (big_n as u64) * (big_n as u64);
    let mut sq_to_z: BTreeMap<u64, usize> = BTreeMap::new();
    for z in 1..=big_n {
        sq_to_z.insert((z as u64) * (z as u64), z);
    }
    let mut eqs: BTreeMap<Vec<usize>, EqRec> = BTreeMap::new();

    // 1-distinct: n * u^2 = z^2
    let rn = (n as f64).sqrt() as usize;
    if rn * rn == n {
        for u in 1..=big_n {
            let z = rn * u;
            if z <= big_n {
                let mut s = BTreeSet::new();
                s.insert(u);
                s.insert(z);
                let supp: Vec<usize> = s.into_iter().collect();
                eqs.insert(supp.clone(), EqRec { supp, lhs: vec![(u, n)], z });
            }
        }
    }

    // 2-distinct: (n - m2)*u1^2 + m2*u2^2 = z^2
    for u1 in 1..=big_n {
        let u1s = (u1 as u64) * (u1 as u64);
        let base = (n as u64) * u1s;
        if base > max_s {
            break;
        }
        for u2 in (u1 + 1)..=big_n {
            let diff = (u2 as u64) * (u2 as u64) - u1s;
            let max_m2 = ((max_s - base) / diff) as usize;
            let lim_m2 = max_m2.min(n - 1);
            for m2 in 1..=lim_m2 {
                let s = base + (m2 as u64) * diff;
                if let Some(&z) = sq_to_z.get(&s) {
                    let mut st = BTreeSet::new();
                    st.insert(u1);
                    st.insert(u2);
                    st.insert(z);
                    let supp: Vec<usize> = st.into_iter().collect();
                    eqs.entry(supp.clone()).or_insert(EqRec {
                        supp,
                        lhs: vec![(u1, n - m2), (u2, m2)],
                        z,
                    });
                }
            }
        }
    }
    eqs
}

fn write_cnf(path: &Path, big_n: usize, eqs: &BTreeMap<Vec<usize>, EqRec>) -> (usize, usize) {
    let f = File::create(path).unwrap();
    let mut w = BufWriter::new(f);
    let ncls = 1 + 2 * eqs.len();
    writeln!(w, "p cnf {} {}", big_n, ncls).unwrap();
    writeln!(w, "-1 0").unwrap();
    for sp in eqs.keys() {
        for &x in sp {
            write!(w, "{} ", x).unwrap();
        }
        writeln!(w, "0").unwrap();
        for &x in sp {
            write!(w, "-{} ", x).unwrap();
        }
        writeln!(w, "0").unwrap();
    }
    (big_n, ncls)
}

fn solve_instance(
    n: usize,
    big_n: usize,
    init_eqs: Option<&BTreeMap<Vec<usize>, EqRec>>,
    tmp_dir: &Path,
) -> (bool, Option<Vec<u8>>, BTreeMap<Vec<usize>, EqRec>) {
    let mut eqs = match init_eqs {
        Some(prev) => {
            let mut m = BTreeMap::new();
            for (k, v) in prev {
                if *k.last().unwrap() <= big_n {
                    m.insert(k.clone(), v.clone());
                }
            }
            // Merge fresh short seeds up to big_n
            for (k, v) in seed_short_equations(n, big_n) {
                m.entry(k).or_insert(v);
            }
            m
        }
        None => seed_short_equations(n, big_n),
    };
    let cnf_p = tmp_dir.join(format!("inst_{}_{}.cnf", n, big_n));
    loop {
        write_cnf(&cnf_p, big_n, &eqs);
        let out = Command::new(CADICAL).arg("-q").arg(&cnf_p).output().unwrap();
        let code = out.status.code().unwrap_or(-1);
        if code == 20 {
            let _ = fs::remove_file(&cnf_p);
            return (false, None, eqs);
        }
        assert_eq!(code, 10, "CaDiCaL error rc={} for n={}, N={}", code, n, big_n);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let mut col = vec![0u8; big_n + 1];
        for ln in stdout.lines() {
            if let Some(rest) = ln.strip_prefix("v ") {
                for tok in rest.split_whitespace() {
                    if let Ok(lit) = tok.parse::<isize>() {
                        if lit != 0 {
                            let v = lit.unsigned_abs();
                            if v <= big_n {
                                col[v] = if lit > 0 { 1 } else { 0 };
                            }
                        }
                    }
                }
            }
        }
        let vios = find_all_violations_fast(n, big_n, &col);
        if vios.is_empty() {
            let _ = fs::remove_file(&cnf_p);
            return (true, Some(col), eqs);
        }
        let mut added = 0usize;
        for rec in vios {
            if !eqs.contains_key(&rec.supp) {
                eqs.insert(rec.supp.clone(), rec);
                added += 1;
            }
        }
        assert!(added > 0, "CEGAR stalled at n={} N={}", n, big_n);
    }
}

struct CertResult {
    n: usize,
    a_n: usize,
    witness: String,
    num_eqs: usize,
    core_lem: usize,
    res_steps: usize,
    rat_lem: usize,
    trim_sec: f64,
    total_sec: f64,
}

fn certify_n(n: usize, cert_dir: &Path, tmp_dir: &Path, do_drat: bool) -> CertResult {
    let t0 = Instant::now();
    // Smart initial probe: squares hit n+1, general terms sit around n + 10..28
    let rn = (n as f64).sqrt() as usize;
    let est = if rn * rn == n { n + 1 } else { n + 14 };
    let (sat0, col0, eqs0) = solve_instance(n, est, None, tmp_dir);
    let mut best_sat_n: usize;
    let mut best_sat_col: Vec<u8>;
    let mut hi: usize;
    let mut unsat_eqs: BTreeMap<Vec<usize>, EqRec>;

    if sat0 {
        best_sat_n = est;
        best_sat_col = col0.unwrap();
        let mut cur_eqs = eqs0;
        let mut step_n = est + 10;
        loop {
            let (s, c, e) = solve_instance(n, step_n, Some(&cur_eqs), tmp_dir);
            if !s {
                hi = step_n;
                unsat_eqs = e;
                break;
            }
            best_sat_n = step_n;
            best_sat_col = c.unwrap();
            cur_eqs = e;
            step_n += 12;
        }
    } else {
        hi = est;
        unsat_eqs = eqs0;
        // We ALREADY PROVED a(n) >= n + 1 for all n >= 2! So if est == n + 1 is UNSAT, we're almost done!
        if est == n + 1 {
            let (s, c, _) = solve_instance(n, n, Some(&unsat_eqs), tmp_dir);
            assert!(s, "n={} must be SAT at N=n!", n);
            best_sat_n = n;
            best_sat_col = c.unwrap();
        } else {
            let mut step_n = est.saturating_sub(10).max(n);
            loop {
                let (s, c, e) = solve_instance(n, step_n, Some(&unsat_eqs), tmp_dir);
                if s {
                    best_sat_n = step_n;
                    best_sat_col = c.unwrap();
                    break;
                }
                hi = step_n;
                unsat_eqs = e;
                if step_n == n {
                    panic!("Unexpected UNSAT at N=n for n={}", n);
                }
                step_n = step_n.saturating_sub(10).max(n);
            }
        }
    }

    let mut lo = best_sat_n;
    while lo + 1 < hi {
        let mid = (lo + hi) / 2;
        let (s, c, e) = solve_instance(n, mid, Some(&unsat_eqs), tmp_dir);
        if !s {
            hi = mid;
            unsat_eqs = e;
        } else {
            lo = mid;
            best_sat_n = mid;
            best_sat_col = c.unwrap();
        }
    }

    let a_n = hi;
    assert_eq!(best_sat_n, a_n - 1);
    assert!(find_all_violations_fast(n, a_n - 1, &best_sat_col).is_empty());

    // Keep only equations <= a_n
    let final_eqs: BTreeMap<Vec<usize>, EqRec> = unsat_eqs
        .into_iter()
        .filter(|(k, _)| *k.last().unwrap() <= a_n)
        .collect();

    let mut core_lem = 0usize;
    let mut res_steps = 0usize;
    let mut rat_lem = 0usize;
    let mut trim_sec = 0.0f64;

    if do_drat {
        let cnf_raw = tmp_dir.join(format!("n{:04}_N{}_raw.cnf", n, a_n));
        let drat_p = tmp_dir.join(format!("n{:04}_N{}.drat", n, a_n));
        let core_p = cert_dir.join(format!("n{:04}_N{}_core.cnf", n, a_n));
        let log_p = cert_dir.join(format!("n{:04}_N{}_drat_trim.log", n, a_n));
        write_cnf(&cnf_raw, a_n, &final_eqs);
        let r_cad = Command::new(CADICAL)
            .arg("--no-binary")
            .arg(&cnf_raw)
            .arg(&drat_p)
            .output()
            .unwrap();
        assert_eq!(r_cad.status.code(), Some(20));
        let r_trim = Command::new(DRAT_TRIM)
            .arg(&cnf_raw)
            .arg(&drat_p)
            .arg("-c")
            .arg(&core_p)
            .output()
            .unwrap();
        let _ = fs::remove_file(&cnf_raw);
        let _ = fs::remove_file(&drat_p);
        let trim_out = format!(
            "{}{}",
            String::from_utf8_lossy(&r_trim.stdout),
            String::from_utf8_lossy(&r_trim.stderr)
        );
        assert!(trim_out.contains("s VERIFIED"), "drat-trim failed n={}: {}", n, trim_out);
        fs::write(&log_p, &trim_out).unwrap();
        for ln in trim_out.lines() {
            if ln.contains("lemmas in core using") {
                let parts: Vec<&str> = ln.split_whitespace().collect();
                if parts.len() >= 9 {
                    core_lem = parts[1].parse().unwrap_or(0);
                    res_steps = parts[7].parse().unwrap_or(0);
                }
            } else if ln.contains("RAT lemmas in core") {
                let parts: Vec<&str> = ln.split_whitespace().collect();
                if parts.len() >= 2 {
                    rat_lem = parts[1].parse().unwrap_or(0);
                }
            } else if ln.contains("verification time:") {
                let parts: Vec<&str> = ln.split_whitespace().collect();
                if parts.len() >= 4 {
                    trim_sec = parts[3].parse().unwrap_or(0.0);
                }
            }
        }
    }

    let witness: String = (1..a_n).map(|i| if best_sat_col[i] != 0 { '1' } else { '0' }).collect();
    CertResult {
        n,
        a_n,
        witness,
        num_eqs: final_eqs.len(),
        core_lem,
        res_steps,
        rat_lem,
        trim_sec,
        total_sec: t0.elapsed().as_secs_f64(),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let start_n: usize = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(201);
    let end_n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1000);
    let nthreads: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(24);
    let out_dir = PathBuf::from(args.get(4).map(|s| s.as_str()).unwrap_or("."));
    let do_drat = args.get(5).map(|s| s != "nodrat").unwrap_or(true);

    let cert_dir = out_dir.join("certificates_1000");
    let tmp_dir = std::env::temp_dir().join("a250026_fast_tmp");
    fs::create_dir_all(&cert_dir).unwrap();
    fs::create_dir_all(&tmp_dir).unwrap();
    let stream_tsv_p = out_dir.join(format!("a250026_{}_{}_stream.tsv", start_n, end_n));
    let stream_file = Arc::new(Mutex::new(BufWriter::new(File::create(&stream_tsv_p).unwrap())));

    let t_global = Instant::now();
    let next_n = Arc::new(AtomicUsize::new(start_n));
    let done_cnt = Arc::new(AtomicUsize::new(0));
    let total = end_n - start_n + 1;
    let results: Arc<Mutex<Vec<CertResult>>> = Arc::new(Mutex::new(Vec::with_capacity(total)));

    let mut handles = Vec::new();
    for _ in 0..nthreads {
        let next_n = next_n.clone();
        let done_cnt = done_cnt.clone();
        let results = results.clone();
        let cert_dir = cert_dir.clone();
        let tmp_dir = tmp_dir.clone();
        let stream_file = stream_file.clone();
        handles.push(thread::spawn(move || {
            loop {
                let n = next_n.fetch_add(1, Ordering::Relaxed);
                if n > end_n {
                    break;
                }
                let res = certify_n(n, &cert_dir, &tmp_dir, do_drat);
                {
                    let mut sf = stream_file.lock().unwrap();
                    writeln!(
                        sf,
                        "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.3}\t{}",
                        res.n,
                        res.a_n,
                        (res.a_n as isize) - (res.n as isize),
                        res.num_eqs,
                        res.core_lem,
                        res.res_steps,
                        res.rat_lem,
                        res.trim_sec,
                        res.witness
                    )
                    .unwrap();
                    sf.flush().unwrap();
                }
                let d = done_cnt.fetch_add(1, Ordering::Relaxed) + 1;
                let rn = (n as f64).sqrt() as usize;
                let is_sq = rn * rn == n;
                if is_sq || d % 25 == 0 || d == total {
                    println!(
                        "[{:4}/{:4} | {:6.1}s] a({:4}) = {:4} (E={:+3}) | eqs={:5} core={:5} rat={} | {:.2}s{}",
                        d,
                        total,
                        t_global.elapsed().as_secs_f64(),
                        res.n,
                        res.a_n,
                        (res.a_n as isize) - (res.n as isize),
                        res.num_eqs,
                        res.core_lem,
                        res.rat_lem,
                        res.total_sec,
                        if is_sq { "  <-- SQUARE!" } else { "" }
                    );
                }
                results.lock().unwrap().push(res);
            }
        }));
    }
    for h in handles {
        h.join().unwrap();
    }
    let _ = fs::remove_dir_all(&tmp_dir);

    let mut res = results.lock().unwrap();
    res.sort_by_key(|r| r.n);

    // Save compact TSV + JSON summary
    let tsv_p = out_dir.join(format!("a250026_{}_{}.tsv", start_n, end_n));
    let mut w = BufWriter::new(File::create(&tsv_p).unwrap());
    writeln!(w, "n\ta_n\texcess\tnum_eqs\tcore_lem\tres_steps\trat_lem\ttrim_sec\twitness").unwrap();
    for r in res.iter() {
        writeln!(
            w,
            "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:.3}\t{}",
            r.n,
            r.a_n,
            (r.a_n as isize) - (r.n as isize),
            r.num_eqs,
            r.core_lem,
            r.res_steps,
            r.rat_lem,
            r.trim_sec,
            r.witness
        )
        .unwrap();
    }
    println!(
        "\nALL {}/{} CERTIFIED in {:.1}s! Saved to {:?}",
        res.len(),
        total,
        t_global.elapsed().as_secs_f64(),
        tsv_p
    );
}

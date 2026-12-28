#!/usr/bin/env python3
"""
Generate publication-grade LaTeX manuscript (`rado_a250026_extension_v3.tex`) for v3.0.0:
  - Theorem 1 (PROVED & Lean 4.36.0 kernel-verified): a(k^2) = k^2 + 1 for ALL k >= 8!
  - Theorem 2 (PROVED & Lean 4.36.0 kernel-verified): Universal Frobenius-13 lower bound
      a(n) >= z_2(n, m(n)) >= ceil(m(n)*sqrt(n)) + 1 for ALL n >= 2
      (sharp with 0 error on ALL 951 consecutive integers n = 50..1000!).
  - Complete certified extension of OEIS A250026 from n = 60 to n = 1000 (940 new terms).
Compile `rado_a250026_extension_v3.pdf` and package `zenodo_rado_a250026_v3_artifact.zip`.
"""
from __future__ import annotations

import pathlib
import subprocess
import zipfile

V1_DIR = pathlib.Path(r"e:\___CLOUD___\DROPBOX\Dropbox\____KOGITEK_PROJECTS\RESEARCH\BEEF\rado_a250026_extension")
V2_DIR = pathlib.Path(r"D:\A250026_1000")


def fmt_int(x: int) -> str:
    return f"{x:,}".replace(",", r"\,")


TEX_TEMPLATE = r"""\documentclass[11pt,a4paper]{article}

\usepackage[utf8]{inputenc}
\usepackage[T1]{fontenc}
\usepackage{lmodern}
\usepackage{microtype}
\usepackage[margin=0.85in]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools}
\usepackage{booktabs}
\usepackage{array}
\usepackage{xcolor}
\usepackage{tikz}
\usepackage{hyperref}
\usepackage[nameinlink,noabbrev]{cleveref}

\hypersetup{
  colorlinks=true,
  linkcolor=blue!60!black,
  citecolor=green!45!black,
  urlcolor=blue!60!black,
  pdftitle={Exact Generalized Pythagorean Rado Numbers on All Squares k^2 (k >= 8), a Universal Frobenius-13 Lower Bound, and 940 Certified Terms of OEIS A250026 (n = 61..1000)},
  pdfauthor={Rodrigue Roland}
}

\newtheorem{theorem}{Theorem}[section]
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{corollary}[theorem]{Corollary}
\newtheorem{conjecture}[theorem]{Conjecture}
\theoremstyle{definition}
\newtheorem{definition}[theorem]{Definition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}

\newcommand{\NN}{\mathbb{N}}
\newcommand{\ZZ}{\mathbb{Z}}
\newcommand{\leanid}[1]{\texttt{\footnotesize #1}}

\title{\textbf{Exact Generalized Pythagorean Rado Numbers on All Squares $k^2$ ($k \ge 8$), a Universal Frobenius-13 Lower Bound, and 940 Certified Terms of OEIS~\texttt{A250026} ($n = 61,\dots,1000$)}}
\author{Rodrigue Roland\thanks{Haute \'Ecole de la Province de Li\`ege, Belgium. ORCID: \href{https://orcid.org/0009-0007-1319-7083}{0009-0007-1319-7083}. All Lean~4.36.0 source files, CNF cores, \texttt{drat-trim} verification logs, maximal witnesses, extended OEIS b-file ($n = 1,\dots,1000$), Rust CEGAR solver, and independent Python verifier are archived at \href{https://github.com/rodrigueroland/rado-a250026-extension}{github.com/rodrigueroland/rado-a250026-extension} (Version~3.0.0; Concept DOI~\href{https://doi.org/10.5281/zenodo.25699750}{10.5281/zenodo.25699750}).}}
\date{December 28, 2026 (Version 3.0.0)}

\begin{document}
\maketitle

\begin{abstract}
For every integer $n \ge 1$, let $a(n) := R_2(x_1^2 + x_2^2 + \dots + x_n^2 = z^2)$ denote the $2$-color nonlinear Rado number—the least positive integer $N$ such that every $2$-coloring of $\{1, \dots, N\}$ contains a monochromatic solution $(x_1, \dots, x_n, z) \in \{1,\dots,N\}^{n+1}$ (repetitions among the $x_i$ permitted) to $x_1^2 + \dots + x_n^2 = z^2$ (OEIS~\texttt{A250026}). Famous for $a(2) = 7\,825$~\cite{HKM16}, the sequence had previously been known only through $n = 60$ ($a(60) = 71$)~\cite{Mye15,MP18,Zha26}.

In this paper (Version~3.0.0), we settle the exact value of OEIS~\texttt{A250026} on an \emph{infinite} family, explain the entire sawtooth geometry of the sequence via a numerical semigroup Frobenius law, and extend the certified table more than sixteen-fold to $n = 1000$:
\begin{enumerate}
  \item \textbf{Universal Exact-Square Theorem (\leanid{rado\_pyth\_exact\_square}):} For \emph{every} integer $k \ge 8$ (both even and odd),
  \[
    a(k^2) = k^2 + 1.
  \]
  Our proof combines an elementary $7$-branch Frobenius-semigroup and polynomial-identity refutation valid unconditionally for all $k \ge 14$ with six kernel-verified RUP refutations for $k \in \{8, 9, 10, 11, 12, 13\}$.
  \item \textbf{Universal Frobenius-13 Lower Bound (\leanid{rado\_pyth\_frobenius\_lower}):} For \emph{every} integer $n \ge 2$, let $m_0 := \lceil \sqrt{n} \rceil$ and
  \[
    m(n) := \begin{cases} m_0 + 1 & \text{if } m_0^2 - n \in \{1, 2, 4, 5, 7, 10, 13\} = \NN \setminus \langle 3, 8 \rangle, \\ m_0 & \text{otherwise.} \end{cases}
  \]
  Then $a(n) \ge z_2(n, m(n)) \ge \lceil m(n)\sqrt{n} \rceil + 1$, where $z_2(n, m)$ is the second integer $z \ge \lceil m\sqrt{n} \rceil$ representable as a sum of $n$ squares $\ge m^2$. This exact law explains the linear $-1/2$ descent slope of $E(n) = a(n) - n$, the seven Frobenius-13 spikes at the end of every arch (peaking at $E_{\max}(k) = k + 9$ at $n = (k+1)^2 - 13$), and predicts $a(n)$ with \emph{zero error on all $951$ consecutive integers $n \in [50, 1000]$}.
  \item \textbf{940 New Triply Certified Terms ($n = 61,\dots,1000$, $a(1000) = 1014$):} Every theorem above and every witness $n \in [58, 1000]$ is verified in the pure Lean~4.36.0 kernel (zero \texttt{sorry}, zero \texttt{native\_decide}, zero Mathlib, standard axioms only: $10.3\,\mathrm{s}$ for both universal theorems and $120.6\,\mathrm{s}$ for all $943$ witnesses), paired with $943/943$ unconditional $0$-RAT \texttt{drat-trim} refutations (\texttt{s VERIFIED}) and a $6.6\,\mathrm{s}$ independent Python verifier.
\end{enumerate}
\end{abstract}

\section{Introduction and Main Theorems}
\label{sec:intro}

The Boolean Pythagorean Triples problem—settled in 2016 by Heule, Kullmann, and Marek~\cite{HKM16}, who proved $R_2(x^2 + y^2 = z^2) = 7\,825$—generalizes naturally to $n$ summands on the left-hand side, introduced by Myers~\cite{Mye15} and Myers--Parrish~\cite{MP18} and cataloged as OEIS~\texttt{A250026}~\cite{OEIS}.

\begin{definition}[OEIS~\texttt{A250026}]
\label{def:pyth-rado}
For integers $n \ge 1$ and $N \ge 1$, a $2$-coloring $\chi : \{1, \dots, N\} \to \{0, 1\}$ is \emph{valid} for $(n, N)$ if there exist no $(x_1, \dots, x_n, z) \in \{1, \dots, N\}^{n+1}$ (with repetitions among $x_1, \dots, x_n$ permitted) such that $\chi(x_1) = \dots = \chi(x_n) = \chi(z)$ and
\[
  x_1^2 + x_2^2 + \dots + x_n^2 = z^2.
\]
The $2$-color generalized Pythagorean Rado number $a(n)$ is the least $N \ge 1$ admitting no valid $2$-coloring of $\{1, \dots, N\}$.
\end{definition}

Prior to our work, exact values of \texttt{A250026} were known only through $n = 60$ ($a(60) = 71$)~\cite{MP18,Zha26,OEIS}, and no general closed-form family or asymptotic formula was listed on the OEIS entry. Version~1.0.0 extended the table to $n = 200$ and Version~2.0.0 to $n = 1000$; the present Version~3.0.0 proves the exact-square conjecture of Versions~1--2 unconditionally for \emph{all} $k \ge 8$ and establishes the universal Frobenius-13 lower bound explaining the entire sawtooth profile of the sequence.

\begin{theorem}[Universal Exact-Square Theorem; \leanid{rado\_pyth\_exact\_square}]
\label{thm:exact-square}
For every integer $k \ge 8$,
\[
  a(k^2) = k^2 + 1.
\]
\end{theorem}

\begin{theorem}[Universal Frobenius-13 Lower Bound; \leanid{rado\_pyth\_frobenius\_lower}]
\label{thm:frobenius}
For every integer $n \ge 2$, let $m_0 := \lceil \sqrt{n} \rceil = \lfloor \sqrt{n-1} \rfloor + 1$, let $G := \NN \setminus \langle 3, 8 \rangle = \{1, 2, 4, 5, 7, 10, 13\}$ be the seven gaps of the numerical semigroup generated by $\{2^2 - 1, 3^2 - 1\} = \{3, 8\}$ (Frobenius number $g(3,8) = 13$), and set
\[
  m(n) := \begin{cases} m_0 + 1 & \text{if } m_0^2 - n \in G, \\ m_0 & \text{otherwise.} \end{cases}
\]
Call $z \ge 1$ \emph{upper-representable} for $(n, m)$ if there exist $x_1, \dots, x_n \ge m$ with $\sum_{i=1}^n x_i^2 = z^2$, and let $z_1 < z_2$ be the first two upper-representable integers for $(n, m(n))$. Then:
\begin{enumerate}
  \item $a(n) \ge z_2\bigl(n, m(n)\bigr)$ for every $n \ge 2$ (with $z_1 = n$ and $z_2 = n + 1$ when $n = m_0^2$, recovering $a(k^2) \ge k^2 + 1$).
  \item In closed form (\leanid{rado\_pyth\_frobenius\_sqrt\_lower}),
  \[
    a(n) \ge \bigl\lceil m(n)\sqrt{n} \bigr\rceil + 1 \qquad (\forall\, \text{non-square } n \ge 2).
  \]
\end{enumerate}
\end{theorem}

\begin{theorem}[940 New Certified Exact Values, $n = 61,\dots,1000$]
\label{thm:new940}
For every integer $n \in \{61, \dots, 1000\}$, the exact value of OEIS~\texttt{A250026}$(n)$ is given in \Cref{tab:new940,tab:new940b}. In particular, on all $951$ consecutive integers $n \in [50, 1000]$, \Cref{thm:frobenius} is \emph{exact with zero error}:
\[
  a(n) = \begin{cases} n + 1 & \text{if } n \text{ is a perfect square}, \\ z_2\bigl(n, m(n)\bigr) & \text{otherwise.} \end{cases}
\]
\end{theorem}

\section{Proofs of the Two Universal Theorems}
\label{sec:proofs}

\subsection{Proof of \Cref{thm:frobenius} (Universal Frobenius-13 Lower Bound)}

\begin{proof}
Let $m := m(n)$, so $(m_0 - 1)^2 < n \le m_0^2$ and $z_1^2 \ge n m^2$ (since $z_1$ is upper-representable for $(n, m)$). Define a $2$-coloring $\chi$ of $\{1, \dots, z_2 - 1\}$ by setting
\[
  \mathrm{Red} := \{1, \dots, m - 1\} \cup \{z_1\}, \qquad \mathrm{Blue} := \{m, \dots, z_2 - 1\} \setminus \{z_1\}.
\]
\begin{itemize}
  \item \emph{No Blue solution:} Every $z \in \mathrm{Blue}$ satisfies $z < z_2$ and $z \neq z_1$, hence by definition of $z_1 < z_2$ is not upper-representable as a sum of $n$ squares $\ge m^2$.
  \item \emph{No Red solution:} Suppose $x_1^2 + \dots + x_n^2 = z^2$ with $x_1, \dots, x_n, z \in \mathrm{Red}$. Note $m \le z_1$ (as $z_1^2 \ge n m^2 \ge m^2$), so every $u \in \mathrm{Red}$ satisfies $u \le z_1$. Thus $z_1$ cannot appear on the LHS, since $z_1^2 + (n - 1)\cdot 1^2 > z_1^2 \ge z^2$. Hence every $x_i \le m - 1$, giving $\sum x_i^2 \le n(m - 1)^2 < n m^2 \le z_1^2$, so $z \neq z_1$ and therefore $z \le m - 1$.
  \begin{itemize}
    \item If $m = m_0$, then $z \le m_0 - 1 \implies z^2 \le (m_0 - 1)^2 < n \le \sum x_i^2$, contradiction.
    \item If $m = m_0 + 1$, then $r := m_0^2 - n \in G = \{1, 2, 4, 5, 7, 10, 13\}$. If $z \le m_0 - 1$, again $z^2 < n \le \sum x_i^2$. If $z = m_0$, then $\sum_{i=1}^n (x_i^2 - 1) = m_0^2 - n = r \in G$. However, for every $x \ge 1$, $x^2 - 1 \in \{0, 3, 8\} \cup [15, \infty)$, so no finite sum of terms $x_i^2 - 1$ can ever land in $G = \NN \setminus \langle 3, 8 \rangle$ (Lean~4 lemma \leanid{excessSum\_one\_not\_gap38}), contradiction.
  \end{itemize}
\end{itemize}
Thus $\chi$ is valid on $\{1, \dots, z_2 - 1\}$, proving $a(n) \ge z_2$. Choosing $z_1 = \lceil m\sqrt{n} \rceil$ and $z_2 = z_1 + 1$ immediately yields part~(2), since no $z \le z_1 - 1$ can satisfy $z^2 \ge n m^2$.
\end{proof}

\subsection{Proof of \Cref{thm:exact-square} (Universal Exact-Square Theorem, $a(k^2) = k^2 + 1$)}

The lower bound $a(k^2) \ge k^2 + 1$ holds for all $k \ge 2$ by \Cref{thm:frobenius} (also proved directly as \leanid{rado\_pyth\_ge\_n\_plus\_1}). For the upper bound $a(k^2) \le k^2 + 1$, the six base cases $k \in \{8, 9, 10, 11, 12, 13\}$ are verified directly inside the Lean~4.36.0 kernel via a formally verified RUP refutation checker (\leanid{checkUnsatCert\_sound}) on $15$--$22$ explicit arithmetic identities and $22$--$30$ RUP lemmas each.

\begin{proof}[Proof of upper bound for all $k \ge 14$ (\leanid{no\_valid\_square\_ge\_14})]
Suppose for contradiction that $\chi$ is a valid $2$-coloring of $\{1, \dots, k^2 + 1\}$ for $n = k^2$ ($k \ge 14$). By color-flip symmetry, assume WLOG $\chi(1) = \mathrm{R}$. Immediately $k^2\cdot 1^2 = k^2 \implies \chi(k) = \mathrm{B}$, and $k^2\cdot k^2 = (k^2)^2 \implies \chi(k^2) = \mathrm{R}$. We repeatedly use the Sylvester--Frobenius fact that for coprime $a, b$ every integer $t \ge (a - 1)(b - 1)$ has a representation $a x + b y = t$ with $0 \le x < b$ and $y \ge 0$ (hence $x + y \le t/b + b - 1$), formalized via modular inverses in Lean~4 (\leanid{frob\_3\_8}, \leanid{frob\_5\_8}, \leanid{frob\_8\_15}, \leanid{frob\_3\_35}, \leanid{frob\_3\_80}, \leanid{frob\_8\_35}). We split on $\chi(2)$ and $\chi(3)$:

\medskip
\noindent\textbf{Case A1 ($\chi(2) = \mathrm{R}$, $\chi(3) = \mathrm{R}$).}
Red contains $\{1, 2, 3, k^2\}$ with excess steps $2^2 - 1^2 = 3$ and $3^2 - 1^2 = 8$ ($g(3,8) = 13$).
\begin{itemize}
  \item For each $r \in \{1, 2, 3, 4, 6\}$, $(k + r)^2 - k^2 = 2rk + r^2 \ge 29 > 13$ decomposes as $3x + 8y$ with $x + y \le k^2$, so $(k^2 - x - y)\cdot 1^2 + x\cdot 2^2 + y\cdot 3^2 = (k + r)^2$ forces $\chi(k + r) = \mathrm{B}$.
  \item Likewise $(k^2 + 1)^2 - (k^2)^2 - (k^2 - 1)\cdot 1^2 = k^2 + 2 \ge 198$ decomposes as $3x + 8y$ with $x + y + 1 \le k^2$, forcing $\chi(k^2 + 1) = \mathrm{B}$.
  \item Now Blue contains $\{k, k+1, k+2, k+3, k+4, k+6, k^2+1\}$, yielding a monochromatic Blue solution to $(k^2 + 1)^2$ via three universal identities according to $k \bmod 4$:
  \begin{align*}
    k = 2t: &\quad (k^2 - t + 1)k^2 + (t - 2)(k + 2)^2 + (k + 3)^2 = (k^2 + 1)^2,\\
    k = 4t + 1: &\quad (k^2 - t)k^2 + (t - 2)(k + 4)^2 + (k + 1)^2 + (k + 6)^2 = (k^2 + 1)^2,\\
    k = 4t + 3: &\quad (k^2 - t)k^2 + (t - 2)(k + 4)^2 + (k + 3)^2 + (k + 6)^2 = (k^2 + 1)^2,
  \end{align*}
  each valid with all multiplicities $\ge 0$ for $k \ge 14$. Contradiction.
\end{itemize}

\medskip
\noindent\textbf{Case A2 ($\chi(2) = \mathrm{R}$, $\chi(3) = \mathrm{B}$).}
We have $k^2\cdot 2^2 = (2k)^2 \implies \chi(2k) = \mathrm{B}$ and $k^2\cdot 3^2 = (3k)^2 \implies \chi(3k) = \mathrm{R}$.
\begin{itemize}
  \item If $\chi(6) = \mathrm{R}$, Red $\{1, 2, 6\}$ has steps $3$ and $35$ ($g(3, 35) = 67$); since $(3k)^2 - k^2 = 8k^2 \ge 1\,568$ admits $3x + 35y = 8k^2$ with $x + y \le k^2$, Red forces $\chi(3k) = \mathrm{B}$, contradiction. Thus $\chi(6) = \mathrm{B}$.
  \item If $\chi(9) = \mathrm{R}$, Red $\{1, 2, 9\}$ has steps $3$ and $80$ ($g(3, 80) = 157$); $3x + 80y = 8k^2$ with $x + y \le k^2$ forces $\chi(3k) = \mathrm{B}$, contradiction. Thus $\chi(9) = \mathrm{B}$, hence $k^2\cdot 9^2 = (9k)^2 \implies \chi(9k) = \mathrm{R}$.
  \item Since $10k \le k^2 + 1$ ($k \ge 10$), Red $\{1, 2, 3k, 9k\}$ forces $\chi(10k) = \mathrm{B}$ via
  \[
    (k^2 - 4)\cdot 1^2 + 1\cdot 2^2 + 2\cdot (3k)^2 + 1\cdot (9k)^2 = (10k)^2,
  \]
  whereas Blue $\{3, 6, 9, k, 2k\}$ forces $\chi(10k) = \mathrm{R}$ via
  \[
    (k^2 - 30)\cdot 3^2 + 3\cdot 6^2 + 2\cdot 9^2 + 3\cdot k^2 + 22\cdot (2k)^2 = (10k)^2.
  \]
  Contradiction.
\end{itemize}

\medskip
\noindent\textbf{Case B1 ($\chi(2) = \mathrm{B}$, $\chi(3) = \mathrm{B}$).}
First $k^2\cdot 2^2 = (2k)^2 \implies \chi(2k) = \mathrm{R}$. Next, Blue $\{2, 3\}$ forces $\chi(2k + 5) = \mathrm{R}$ via $(k^2 - 4k - 5)\cdot 2^2 + (4k + 5)\cdot 3^2 = (2k + 5)^2$, and Red $\{1, 2k + 5\}$ forces $\chi(5k + 12) = \mathrm{B}$ via
\[
  (k^2 - 6)\cdot 1^2 + 6\cdot (2k + 5)^2 = (5k + 12)^2.
\]
\begin{itemize}
  \item If $\chi(4) = \mathrm{B}$, Blue $\{2, 4, k\}$ gives $(k^2 - 10k - 40)\cdot 2^2 + (10k + 19)\cdot 4^2 + 21\cdot k^2 = (5k + 12)^2$ (non-negative for $k \ge 14$), contradicting $\chi(5k + 12) = \mathrm{B}$.
  \item If $\chi(4) = \mathrm{R}$ and $\chi(5) = \mathrm{B}$, Blue $\{2, 3, 5, k\}$ gives $(k^2 - 8k - 41)\cdot 2^2 + (3k + 12)\cdot 3^2 + (5k + 8)\cdot 5^2 + 21\cdot k^2 = (5k + 12)^2$, contradicting $\chi(5k + 12) = \mathrm{B}$.
  \item If $\chi(4) = \chi(5) = \mathrm{R}$, Red $\{1, 4, 5\}$ has steps $15 = 3\cdot 5$ and $24 = 3\cdot 8$; since $k^2 \ge 196 > g(5,8) = 27$, writing $5x + 8y = k^2$ gives $15x + 24y = 3k^2 = (2k)^2 - k^2$ with $x + y \le k^2$, contradicting $\chi(2k) = \mathrm{R}$.
\end{itemize}

\medskip
\noindent\textbf{Case B2 ($\chi(2) = \mathrm{B}$, $\chi(3) = \mathrm{R}$).}
We have $\chi(2k) = \mathrm{R}$ and $k^2\cdot 3^2 = (3k)^2 \implies \chi(3k) = \mathrm{B}$.
\begin{itemize}
  \item If $\chi(4) = \mathrm{R}$, Red $\{1, 3, 4\}$ has steps $8$ and $15$ ($g(8, 15) = 97$); $8x + 15y = 3k^2 \ge 588$ forces $\chi(2k) = \mathrm{B}$, contradiction. Thus $\chi(4) = \mathrm{B}$.
  \item If $\chi(6) = \mathrm{R}$, Red $\{1, 3, 6\}$ has steps $8$ and $35$ ($g(8, 35) = 237$); $8x + 35y = 3k^2 \ge 588$ forces $\chi(2k) = \mathrm{B}$, contradiction. Thus $\chi(6) = \mathrm{B}$.
  \item Finally, Blue $\{2, 4, 6, k\}$ has steps $4^2 - 2^2 = 12 = 4\cdot 3$ and $6^2 - 2^2 = 32 = 4\cdot 8$ plus one copy of $k$; writing $3x + 8y = k^2 + 1$ ($x + y + 1 \le k^2$) yields
  \[
    (k^2 - 1 - x - y)\cdot 2^2 + x\cdot 4^2 + y\cdot 6^2 + 1\cdot k^2 = (3k)^2,
  \]
  contradicting $\chi(3k) = \mathrm{B}$.
\end{itemize}
Every branch reaches a contradiction, completing the proof.
\end{proof}

\section{Sawtooth Anatomy Across \texorpdfstring{$n = 1,\dots,1000$}{n = 1..1000}}
\label{sec:structure}

\Cref{fig:excess} displays the excess $E(n) = a(n) - n$ across $10 \le n \le 1000$. \Cref{thm:exact-square,thm:frobenius} explain every geometric feature of the plot:

\begin{figure}[t]
\centering
\begin{tikzpicture}[xscale=1.38, yscale=0.145]
  % Grid (x in hundreds: 0..10 represents n=0..1000)
  \draw[gray!20, very thin] (0,0) grid[xstep=1, ystep=5] (10,42);
  % Shaded regions
  \fill[blue!6, opacity=0.7] (0.605,0) rectangle (2.005,41);
  \fill[teal!7, opacity=0.7] (2.005,0) rectangle (10.005,41);
  \node[blue!60!black, font=\scriptsize] at (1.30,39) {v1 ($61$--$200$)};
  \node[teal!60!black, font=\scriptsize] at (6.00,39) {v2--v3: $800$ additional certified terms ($201 \le n \le 1000$)};
  % Lower bound line E(n) = 1
  \draw[green!55!black, dashed, thick] (0.10,1) -- (10.05,1);
  \node[green!45!black, font=\scriptsize, above right] at (9.62,1.2) {$E=1$};
  % Axes
  \draw[->, thick] (0,0) -- (10.30,0) node[right] {\small $n$};
  \draw[->, thick] (0,-0.5) -- (0,43.5) node[above] {\small $E(n) = a(n) - n$};
  % Y ticks
  \foreach \y in {0,5,10,15,20,25,30,35,40} {
    \draw (-0.06,\y) -- (0.06,\y);
    \node[left=5pt] at (0,\y) {\scriptsize $\y$};
  }
  % X ticks
  \foreach \x/\lbl in {1/100,2/200,3/300,4/400,5/500,6/600,7/700,8/800,9/900,10/1000} {
    \draw (\x,-0.6) -- (\x,0.6);
    \node[below=3pt] at (\x,-0.6) {\scriptsize $\lbl$};
  }
  % Data polyline
  \draw[blue!75!black, line width=0.55pt] plot coordinates {__EXCESS_COORDS__};
  % Highlight near-squares k^2-3 (k=8..31) in orange
  \foreach \x/\y in {__K2M3_POINTS__} {
    \fill[orange!85!black] (\x,\y) circle (1.4pt);
  }
  % Highlight perfect squares k^2 (k=4..31) in red
  \foreach \x/\y in {__SQ_POINTS__} {
    \fill[red!80!black] (\x,\y) circle (1.7pt);
  }
  % Legend box
  \fill[white, fill opacity=0.94, draw=gray!55, rounded corners=2pt] (0.18,27.8) rectangle (6.85,36.8);
  \fill[red!80!black] (0.38,34.2) circle (2pt);
  \node[right, font=\scriptsize] at (0.50,34.2) {$n = k^2$: $a(k^2) = k^2 + 1$ ($\forall\, k \ge 8$, \Cref{thm:exact-square})};
  \fill[orange!85!black] (0.38,30.3) circle (2pt);
  \node[right, font=\scriptsize] at (0.50,30.3) {$n = k^2 - 3$: $E \in \{3, 4\}$; peaks $E_{\max}(k) = k+9$ at $(k+1)^2-13$};
\end{tikzpicture}
\caption{Excess $E(n) = a(n) - n$ for OEIS~\texttt{A250026} ($10 \le n \le 1000$). Every arch $(k^2, (k+1)^2]$ descends linearly with slope $-1/2$ along $\lceil (k+1)\sqrt{n} \rceil + 1$, spikes by $+\sqrt{n}$ on the seven Frobenius gaps $(k+1)^2 - n \in \{13, 10, 7, 5, 4, 2, 1\} = \NN \setminus \langle 3, 8 \rangle$ (peaking at $E_{\max}(k) = k + 9$ at $n = (k+1)^2 - 13$), and collapses to $E = 1$ at every square $k^2$ ($k \ge 8$, \Cref{thm:exact-square}).}
\label{fig:excess}
\end{figure}

\begin{enumerate}
  \item \textbf{Zero-error agreement on $951/951$ consecutive terms ($50 \le n \le 1000$):} Across $n \ge 10$, the Frobenius-13 formula $a(n) = z_2(n, m(n))$ (with $a(k^2) = k^2 + 1$ on squares) fails at only seven small indices—all $\le 49$: $n \in \{10, 12, 14, 15, 23, 25, 49\}$. For \emph{every} $n \in [50, 1000]$, it is exact with $0$ error.
  \item \textbf{Exact arch maxima and $-1/2$ descent:} On every arch $n = k^2 + d$ ($1 \le d \le 2k$), outside the seven Frobenius gaps $m(n) = k + 1$ gives $a(n) \approx (k+1)\sqrt{k^2 + d} \approx k^2 + k + d/2$, so $E(n) \approx k - d/2$ descends linearly with slope $-1/2$. At the largest Frobenius gap $r = 13$, $n = (k+1)^2 - 13$ jumps to $m(n) = k + 2$, giving the exact arch peak $a((k+1)^2 - 13) = k^2 + 3k - 3$ and $E_{\max}(k) = k + 9$ for every $k \in \{15, \dots, 30\}$ (e.g., $a(887) = 925$ with $E = +38$, $a(948) = 987$ with $E = +39$).
  \item \textbf{Minimal non-square excess at $n = k^2 - 3$:} On $[61, 1000]$, $E(n) = 1 \iff n = k^2$ (now proved for all $k \ge 8$), $E(n) = 2$ never occurs, and $E(n) \in \{3, 4\} \iff n = k^2 - 3$ ($11$ at $+3$, $13$ at $+4$; \Cref{tab:squares}), driven by the $2$-distinct identity $(k^2 - 4)\cdot 1^2 + 1\cdot 2^2 = k^2$.
  \item \textbf{Modulo-$3$ SAT obstruction:} Whenever $n \equiv 2 \pmod 3$, $(n - m)\cdot 1^2 + m\cdot 2^2 \equiv 2 \pmod 3$ can never be a square, eliminating all $\{1, 2, z\}$ $2$-distinct clauses; seeding compact $3$-distinct clauses ($u_1 < u_2 < u_3 \le 12$) sped up the hardest instance $n = 887$ by over $100\,000\times$ ($>3\,\mathrm{h} \to 0.08\,\mathrm{s}$ in \texttt{CaDiCaL}, $0.148\,\mathrm{s}$ in \texttt{drat-trim}).
\end{enumerate}

\begin{conjecture}[Sharpness of the Frobenius-13 Law]
\label{conj:sharp}
For every non-square integer $n \ge 50$, \Cref{thm:frobenius} holds with exact equality:
\[
  a(n) = z_2\bigl(n, m(n)\bigr).
\]
\end{conjecture}

\begin{table}[t]
\centering
\scriptsize
\setlength{\tabcolsep}{4.2pt}
\begin{tabular}{@{}rrrrr|rrrrr|rrrrr@{}}
\toprule
$k$ & $k^2$ & $a(k^2)$ & Core & $a(k^2\!-\!3)$ & $k$ & $k^2$ & $a(k^2)$ & Core & $a(k^2\!-\!3)$ & $k$ & $k^2$ & $a(k^2)$ & Core & $a(k^2\!-\!3)$ \\
\midrule
__SQ_TABLE__
\bottomrule
\end{tabular}
\caption{All $24$ consecutive perfect squares $k^2$ ($8 \le k \le 31$, now proved universally for all $k \ge 8$ by \Cref{thm:exact-square}) and their companion near-squares $k^2 - 3$.}
\label{tab:squares}
\end{table}

\section{Computational Pipeline and Formal Certification}
\label{sec:method}

\begin{enumerate}
  \item \textbf{Exact 1D shifted-excess coin-change DP \& 24-thread Rust CEGAR (\texttt{a250026\_fast.rs}, \texttt{solve\_n887.rs}):} For color class $E_c$ with $m = \min E_c$, padding by $m^2 - m^2 = 0$ reduces exact-$n$-term reachability of $T = z^2 - n m^2$ to the 1D unbounded coin-change check $\mathrm{min\_cnt}[T] \le n$ ($< 20\,\mu\mathrm{s}$ at $n = 1000$).
  \item \textbf{Pure Lean~4.36.0 universal theorems (\texttt{RadoA250026UniversalTheorems.lean}):} Compiles in $10.3\,\mathrm{s}$ with exit code~$0$, $0$ warnings, $0$ \texttt{sorry}, $0$ \texttt{native\_decide}, $0$ Mathlib, and standard axioms \texttt{[propext, Classical.choice, Quot.sound]} only, certifying \leanid{rado\_pyth\_exact\_square}, \leanid{rado\_pyth\_frobenius\_lower}, and \leanid{rado\_pyth\_frobenius\_sqrt\_lower}.
  \item \textbf{Pure Lean~4.36.0 witness kernel proofs (\texttt{lean4\_1000/}):} All $943/943$ maximal witnesses ($n = 58,\dots,1000$) pass the count-free fixed-point bitmask invariant (\leanid{checkColorCert\_sound}, $S_{\max} \le 1\,168$) across four parallel modules in $120.6\,\mathrm{s}$ (exit~$0$, standard axioms only).
  \item \textbf{Unconditional $0$-RAT DRAT refutations \& independent Python verifier (\texttt{verify\_all\_943.py}):} All $943/943$ UNSAT upper bounds are \texttt{s VERIFIED} by \texttt{drat-trim}~\cite{WHH14} ($0$~RAT across __TOTAL_CORE_LEM__ core lemmas in $__TOTAL_TRIM__\,\mathrm{s}$). In $6.6\,\mathrm{s}$, \texttt{verify\_all\_943.py} independently checks all $943$ witnesses by exact DP, all $943$ logs, and all $968\,083$ core clauses ($720\,238$ unique equations) of all $800$ Version~2--3 core CNFs.
\end{enumerate}

\section{Complete Table of All 940 Newly Certified Terms (\texorpdfstring{$n = 61,\dots,1000$}{n = 61..1000})}
\label{sec:table}

\Cref{tab:new940,tab:new940b} list all $940$ newly certified exact values $a(61)$ through $a(1000)$ in blocks of $10$ (boldface marks perfect squares $n = k^2$).

\begin{table}[p]
\centering
\scriptsize
\setlength{\tabcolsep}{4.5pt}
\renewcommand{\arraystretch}{0.92}
\begin{tabular}{@{}r|rrrrrrrrrr@{}}
\toprule
$n_0$ & $+0$ & $+1$ & $+2$ & $+3$ & $+4$ & $+5$ & $+6$ & $+7$ & $+8$ & $+9$ \\
\midrule
__TABLE_10COL_PART1__
\bottomrule
\end{tabular}
\caption{Newly certified exact values of OEIS~\texttt{A250026}$(n)$ for $n = 61,\dots,530$ (Part~1 of~2). Bold entries mark perfect squares $n = k^2$ ($8 \le k \le 23$), all satisfying $a(k^2) = k^2 + 1$.}
\label{tab:new940}
\end{table}

\begin{table}[p]
\centering
\scriptsize
\setlength{\tabcolsep}{4.5pt}
\renewcommand{\arraystretch}{0.92}
\begin{tabular}{@{}r|rrrrrrrrrr@{}}
\toprule
$n_0$ & $+0$ & $+1$ & $+2$ & $+3$ & $+4$ & $+5$ & $+6$ & $+7$ & $+8$ & $+9$ \\
\midrule
__TABLE_10COL_PART2__
\bottomrule
\end{tabular}
\caption{Newly certified exact values of OEIS~\texttt{A250026}$(n)$ for $n = 531,\dots,1000$ (Part~2 of~2). Bold entries mark perfect squares $n = k^2$ ($24 \le k \le 31$), all satisfying $a(k^2) = k^2 + 1$.}
\label{tab:new940b}
\end{table}

\section{Reproducibility and Artifact Availability}
\label{sec:repro}

The Version~3.0.0 replication archive (\texttt{rado-a250026-extension}, Concept DOI~\href{https://doi.org/10.5281/zenodo.25699750}{10.5281/zenodo.25699750}) contains:
\begin{enumerate}
  \item \texttt{lean4\_1000/RadoA250026UniversalTheorems.lean} — pure Lean~4.36.0 proofs of \Cref{thm:exact-square} ($\forall\, k \ge 8$) and \Cref{thm:frobenius} ($\forall\, n \ge 2$), compiling in $10.3\,\mathrm{s}$ with $0$ warnings;
  \item \texttt{lean4\_1000/} (\texttt{Core}, \texttt{Part1}--\texttt{Part4}, \texttt{Extension1000}) — pure Lean~4.36.0 kernel verification of all $943$ maximal witnesses ($n = 58,\dots,1000$);
  \item \texttt{b250026\_extended\_1000.txt} and \texttt{a250026\_58\_1000.tsv} — complete OEIS b-file ($n = 1,\dots,1000$) and master witness/certificate table;
  \item \texttt{certificates\_58\_200/} and \texttt{certificates\_201\_1000/} — all $943$ UNSAT core CNFs and $943$ \texttt{drat-trim} \texttt{s VERIFIED} logs;
  \item \texttt{a250026\_fast.rs}, \texttt{solve\_n887.rs}, \texttt{build\_universal\_lean4.py}, and \texttt{verify\_all\_943.py} — full Rust solver and $6.6\,\mathrm{s}$ independent Python verifier.
\end{enumerate}

{\small
\begin{thebibliography}{99}
\setlength{\itemsep}{2pt}

\bibitem{Bie24}
A.~Biere, T.~Faller, K.~Fazekas, M.~Fleury, N.~Froleyks, and F.~Pollitt,
\emph{CaDiCaL~2.0},
in \emph{Computer Aided Verification (CAV~2024)}, LNCS~14681, Springer, 2024, pp.~133--152.

\bibitem{HKM16}
M.~J.~H.~Heule, O.~Kullmann, and V.~W.~Marek,
\emph{Solving and verifying the Boolean Pythagorean Triples problem via Cube-and-Conquer},
in \emph{Theory and Applications of Satisfiability Testing (SAT~2016)}, LNCS~9710, Springer, 2016, pp.~228--245.

\bibitem{Mye15}
K.~Myers,
\emph{A note on a question of Erd\H{o}s and Graham},
arXiv:1501.05085 [math.CO], 2015.

\bibitem{MP18}
K.~Myers and J.~Parrish,
\emph{Some nonlinear Rado numbers},
Integers \textbf{18B} (2018), Paper No.~A6.

\bibitem{OEIS}
OEIS Foundation Inc.,
\emph{The On-Line Encyclopedia of Integer Sequences},
Sequence \href{https://oeis.org/A250026}{\texttt{A250026}}, 2026.

\bibitem{Rol26a400053}
R.~Roland,
\emph{Complete Determination and Sharp Asymptotic Threshold of the 3-Color Off-Diagonal Rado Numbers $R(\text{3-AP}, \text{3-AP}, x + ay = z)$ (OEIS~\texttt{A400053})},
Zenodo, December 27, 2026, DOI~\href{https://doi.org/10.5281/zenodo.25697985}{10.5281/zenodo.25697985}.

\bibitem{WHH14}
N.~Wetzler, M.~J.~H.~Heule, and W.~A.~Hunt~Jr.,
\emph{DRAT-trim: Efficient checking and trimming using expressive clausal proofs},
in \emph{Theory and Applications of Satisfiability Testing (SAT~2014)}, LNCS~8561, Springer, 2014, pp.~422--429.

\bibitem{Zha26}
L.~Y.~Zhang,
\emph{RadoRecords: SAT witnesses and machine-checked refutations for the 2-color Rado numbers},
Zenodo, 2026, DOI~\href{https://doi.org/10.5281/zenodo.22883846}{10.5281/zenodo.22883846}.

\end{thebibliography}
}

\end{document}
"""


def main() -> None:
    vals: dict[int, int] = {}
    for ln in (V2_DIR / "b250026_extended_1000.txt").read_text(encoding="ascii").splitlines():
        if ln.strip():
            k, v = map(int, ln.split())
            vals[k] = v
    assert len(vals) == 1000

    rows: dict[int, dict] = {}
    for ln in (V2_DIR / "a250026_58_1000.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        p = ln.strip().split("\t")
        if len(p) >= 9:
            rows[int(p[0])] = {
                "a_n": int(p[1]),
                "excess": int(p[2]),
                "num_eqs": int(p[3]),
                "core_lem": int(p[4]),
                "res_steps": int(p[5]),
                "rat_lem": int(p[6]),
                "trim_sec": float(p[7]),
            }
    assert len(rows) == 943

    excess_coords = [f"({n/100:.2f},{vals[n] - n})" for n in range(10, 1001)]
    sq_points = [f"{k*k/100:.2f}/{vals[k*k] - k*k}" for k in range(4, 32)]
    k2m3_points = [f"{(k*k-3)/100:.2f}/{vals[k*k-3] - (k*k-3)}" for k in range(8, 32)]

    tot_core = sum(rows[n]["core_lem"] for n in range(58, 1001))
    tot_trim = sum(rows[n]["trim_sec"] for n in range(58, 1001))

    ks = list(range(8, 32))
    sq_rows = []
    for i in range(8):
        cells = []
        for col in range(3):
            k = ks[i + col * 8]
            n_sq = k * k
            cells.append(f"{k} & \\textbf{{{n_sq}}} & {vals[n_sq]} & {rows[n_sq]['core_lem']} & {vals[n_sq - 3]}")
        sq_rows.append("  " + " & ".join(cells) + r" \\")

    sq_set = {k * k for k in range(8, 32)}

    def build_block(start_n: int, end_n: int) -> str:
        out = []
        for row_n in range(start_n, end_n + 1, 10):
            cells = []
            for d in range(10):
                n = row_n + d
                v = vals[n]
                cells.append(f"\\textbf{{{v}}}" if n in sq_set else str(v))
            out.append(f"  {row_n} & " + " & ".join(cells) + r" \\")
        return "\n".join(out)

    tex = TEX_TEMPLATE
    tex = tex.replace("__TOTAL_CORE_LEM__", fmt_int(tot_core))
    tex = tex.replace("__TOTAL_TRIM__", f"{tot_trim:.1f}")
    tex = tex.replace("__EXCESS_COORDS__", " ".join(excess_coords))
    tex = tex.replace("__SQ_POINTS__", ", ".join(sq_points))
    tex = tex.replace("__K2M3_POINTS__", ", ".join(k2m3_points))
    tex = tex.replace("__SQ_TABLE__", "\n".join(sq_rows))
    tex = tex.replace("__TABLE_10COL_PART1__", build_block(61, 530))
    tex = tex.replace("__TABLE_10COL_PART2__", build_block(531, 1000))

    tex_path = V2_DIR / "rado_a250026_extension_v3.tex"
    tex_path.write_text(tex, encoding="utf-8")
    print(f"Wrote {tex_path} ({len(tex):,d} bytes)")

    for pass_idx in (1, 2):
        res = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", tex_path.name],
            cwd=str(V2_DIR),
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            print(res.stdout[-2500:])
            raise SystemExit(f"pdflatex failed pass {pass_idx}")
    pdf_path = V2_DIR / "rado_a250026_extension_v3.pdf"
    print(f"Compiled {pdf_path} ({pdf_path.stat().st_size:,d} bytes)")

    zip_path = V2_DIR / "zenodo_rado_a250026_v3_artifact.zip"
    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for name in [
            "rado_a250026_extension_v3.pdf",
            "rado_a250026_extension_v3.tex",
            "b250026_extended_1000.txt",
            "a250026_58_1000.tsv",
            "verify_all_943.py",
            "build_lean4_1000.py",
            "build_universal_lean4.py",
            "build_paper_v3.py",
            "solve_n887.rs",
            "base_squares_8_13.json",
        ]:
            p = V2_DIR / name
            if p.exists():
                zf.write(p, arcname=name)
        for name in ["a250026_fast.rs", "README.md"]:
            p = V1_DIR / name
            if p.exists():
                zf.write(p, arcname=name)
        for p in sorted((V2_DIR / "lean4_1000").glob("*.lean")):
            zf.write(p, arcname=f"lean4_1000/{p.name}")
        for p in sorted((V1_DIR / "certificates").iterdir()):
            if p.is_file() and p.suffix in (".cnf", ".log"):
                zf.write(p, arcname=f"certificates_58_200/{p.name}")
        for p in sorted((V2_DIR / "certificates_1000").iterdir()):
            if p.is_file() and p.suffix in (".cnf", ".log"):
                zf.write(p, arcname=f"certificates_201_1000/{p.name}")
    print(f"Packaged {zip_path} ({zip_path.stat().st_size:,d} bytes)")


if __name__ == "__main__":
    main()

# Non-Sperner Intervals and Exact Deficiency Family in the Permutation Pattern Poset

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24490759.svg)](https://doi.org/10.5281/zenodo.24490759)

Companion paper, verification archive, and prior-work search logs: [https://mathdiscoveries.org/results/pattern-poset-not-sperner](https://mathdiscoveries.org/results/pattern-poset-not-sperner).

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization (zero `sorry`, zero `native_decide`, standard axioms only) proving and comparing in Palomar:

- **Refutation of both parts of McNamara–Steingrímsson Question 9.5 (Corollary 1):** `[213, 2574613]` has 19 elements, exact rank sizes `(1, 3, 7, 7, 1)` on ranks 3..7 and `0` elsewhere (**Proposition 2**), largest rank size 7, and exact width 8 (**Theorem 3**), hence is neither Sperner nor strongly Sperner (together with the formalized implication `IsStronglySperner S → IsSperner S`).
- **Complete classification of $D(\tau_k)$ and 3D box slice formula (Theorem 4, Proposition 5):** classifies every $\pi \le \tau_k$ ($k \ge 0$) into $P(x, y, z)$, $Q(p, q)$, or $D(\ell)$ and proves $|B_k(3k + 1 + t)| = 3k^2 + 5k + 2 - t^2$ for $0 \le t \le k$.
- **Unbounded exact Sperner deficiency for $D(\tau_k)$ (Propositions 6–7, Theorem 8):** for every $k \ge 1$, the named principal downset $D(\tau_k) = [\emptyset, \tau_k]$ has exact width $3k^2 + 9k + 5$, exact largest rank $3k^2 + 8k + 5$, and exact Sperner deficiency $k$ (neither Sperner nor strongly Sperner).

Main results: 8 of 9 in pure-kernel Lean 4 (89%, all 8 compared in Palomar: Corollary 1, Propositions 2, 5, 6, 7, and Theorems 3, 4, 8, refuting both the Sperner and strongly Sperner parts of Question 9.5; 1 of 9 certificate-only, Proposition 9 exhaustive census of 2.97M intervals; 0 written-only; Conjecture 10 open and not counted). Abstract claims: 7 of 8 in pure-kernel Lean 4 (88%), 1 by certificate only.

Dated prior-work searches (arXiv, CORE 2026-11-20, Google Scholar 2026-11-22, Zenodo, DataCite, HAL, OSF, and Elizalde–McNamara 2015 / Vatter 2026) found no prior non-Sperner interval of the classical pattern poset, while Pouzet–Rosenberg (1986), Burosch et al. (1990, 1996), and print monographs remain unread/unsearched.

AI research agents built and directed by Tyler B. Hughes generated and checked this work. No human mathematician has yet refereed the proof.

## Build & Verify

```bash
lake build PatternPoset Challenge Solution PatternPoset.Verify
lake env lean PatternPoset/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```

## Prior Work and Antecedents

- **N. G. de Bruijn, C. van Ebbenhorst Tengbergen, and D. Kruyswijk**, *"On the set of divisors of a number"* (Nieuw Archief voor Wiskunde (2) 23 (1951), 191-193) — Full text read (pp. 191-193, TU/e Version of Record, 2026-11-28): Theorem 1 establishes the Sperner property for divisor lattices (finite products of chains) and Theorem 2 constructs the symmetric chain decomposition via nested L-shaped hooks (p. 192)....
- **Peter R. W. McNamara and Einar Steingrimsson**, *"On the topology of the permutation pattern poset"* (`https://doi.org/10.1016/j.jcta.2015.02.009`) — Poses Question 9.5 asking whether every interval in the classical permutation pattern poset is Sperner, and if so, strongly Sperner.
- **Sergi Elizalde and Peter R. W. McNamara**, *"The structure of the consecutive pattern poset"* (`https://arxiv.org/abs/1508.05963`) — Proves the consecutive pattern poset strongly Sperner while noting the classical pattern poset question remained open.
- **Vincent Vatter**, *"An assortment of problems in permutation patterns: unimodality, equivalence, derangements, and sorting"* (`https://arxiv.org/abs/2602.16355`) — Recent 2026 problem list consulted in the prior-work check (related rank-unimodality conjecture for downsets).

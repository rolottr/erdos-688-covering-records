# Erdős Problem #688 — New Exact $L(n) = 5$ Records ($241 \le n \le 247$) and First Explicit $L(n) \ge 7$ Coverings ($n \ge 2477$)

This repository provides self-contained, independently dual-verified covering constructions and zero-branching (1-leaf) exact integer LP-dual impossibility certificates advancing the finite computational frontier of **Erdős Problem #688** ([erdosproblems.com/688](https://www.erdosproblems.com/688), [erdosproblemaday.com/problem/688](https://erdosproblemaday.com/problem/688)).

> **Scope note.** Erdős Problem #688 asks for the asymptotic behavior of $\varepsilon_n = \frac{\log L(n)}{\log n}$ as $n \to \infty$, which remains **open**. All results here are exact finite determinations and explicit lower bounds; nothing here resolves the asymptotic conjecture.

## Problem Definition

For an integer $n \ge 2$, let $L(n)$ be the largest prime $q \le n$ such that there exist residue classes $a_p \in \{0, 1, \dots, p-1\}$ for every prime $p \in [q, n]$ whose union covers $\{1, 2, \dots, n\}$:
$$\{1, 2, \dots, n\} \subseteq \bigcup_{\substack{q \le p \le n \\ p\text{ prime}}} \{x \in \mathbb{Z} : x \equiv a_p \pmod{p}\}.$$
Equivalently, $\varepsilon_n = \frac{\log L(n)}{\log n}$ is the largest exponent with $q = n^{\varepsilon_n}$ admitting such a prime-residue covering.

## Summary of New Results

Previously verified frontier (December 2026):
- `backlands420` ([e2ytdw](https://erdosproblemaday.com/submission/e2ytdw)): $L(n) = 3$ for $71 \le n \le 162$.
- Fernando Moreno Ruiz ([vjsrpz](https://erdosproblemaday.com/submission/vjsrpz)): exact $L(n)$ for $11 \le n \le 179$ ($L(n) = 3$ for $71 \le n \le 179$).
- David Balsa ([5g2wo9](https://erdosproblemaday.com/submission/5g2wo9), `davidbp87-droid/erdos-688-exact-L-to-229`): exact $L(n) = 3$ for $180 \le n \le 229$ and first known $L(n) = 5$ at $n = 251$. No $n < 251$ was known to satisfy $L(n) \ge 5$, and no explicit $L(n) \ge 7$ covering was known at any $n$.

Our verified certificates establish:

1. **New smallest known $L(n) = 5$ (lowered by <!-- const:first_L5_improvement -->10<!-- /const --> from $n = $ <!-- const:prior_first_L5_n -->251<!-- /const --> to $n = $ <!-- const:new_first_L5_n -->241<!-- /const -->) and exact $L(n) = 5$ on all <!-- const:exact_L5_count -->7<!-- /const --> consecutive integers $241 \le n \le 247$:**
   - **Lower bound ($L(n) \ge 5$):** A single explicit $q = 5$ covering of $\{1, \dots, 247\}$ using the <!-- const:q5_cover_primes -->51<!-- /const --> primes in $[5, 241]$ (stored in `data/coverings.json`). Because $242, 243, 244, 245, 246, 247$ are all composite, the available prime set $[5, n]$ is identical for all $n \in [241, 247]$, so restricting the covering to $\{1, \dots, n\}$ immediately proves $L(n) \ge 5$ for every $n \in \{241, 242, 243, 244, 245, 246, 247\}$.
   - **Upper bound ($L(n) \le 5$):** Exact 1-leaf (zero-branching) non-negative integer weight certificates $w: \{1, \dots, n\} \to \mathbb{Z}_{\ge 0}$ for $q = 7$ at every $n \in \{241, \dots, 251\}$ (<!-- const:q7_unsat_count -->11<!-- /const --> certificates in `data/root_certs_q7.json`, including baseline $n = 251$). Each satisfies the strict LP-duality inequality
     $$\sum_{\substack{7 \le p \le n \\ p\text{ prime}}} \max_{0 \le r < p} \sum_{\substack{1 \le x \le n \\ x \equiv r \pmod{p}}} w(x) < \sum_{x=1}^n w(x).$$
     For all $241 \le n \le 247$, the dual weights lie in $\{1, \dots, 6\}$ (at $n = 241$: $\text{LHS} =$ <!-- const:cert_241_lhs -->1005<!-- /const --> $< \text{RHS} =$ <!-- const:cert_241_rhs -->1010<!-- /const -->, $\max w =$ <!-- const:cert_241_max_weight -->6<!-- /const -->; at $n = 247$: $\text{LHS} =$ <!-- const:cert_247_lhs -->1013<!-- /const --> $< \text{RHS} =$ <!-- const:cert_247_rhs -->1018<!-- /const -->; at baseline $n = 251$: $\text{LHS} =$ <!-- const:cert_251_lhs -->9812<!-- /const --> $< \text{RHS} =$ <!-- const:cert_251_rhs -->10004<!-- /const -->).
   - Combining both bounds yields exact **$L(n) = 5$ for $241 \le n \le 247$** ($\varepsilon_{241} \approx$ <!-- const:eps_241_6dp -->0.293436<!-- /const -->, $\varepsilon_{247} \approx$ <!-- const:eps_247_6dp -->0.292126<!-- /const -->), plus exact $L(n) \le 5$ for $248 \le n \le 251$.

2. **First known explicit $L(n) \ge 7$ coverings — <!-- const:q7_covering_witness_count -->8<!-- /const --> verified witnesses down to $n = $ <!-- const:first_L7_n -->2477<!-- /const -->:**
   - Explicit verified $q = 7$ prime-residue coverings at $n \in \{2477, 2557, 2621, 2659, 2800, 2900, 3000, 3200\}$ in `data/coverings.json`.
   - At $n = $ <!-- const:first_L7_n -->2477<!-- /const -->, the <!-- const:first_L7_primes -->364<!-- /const --> primes in $[7, 2477]$ cover $\{1, \dots, 2477\}$, establishing $L(2477) \ge 7$ and $\varepsilon_{2477} \ge \log(7)/\log(2477) \approx$ <!-- const:eps_2477_lower_6dp -->0.249003<!-- /const -->.
   - Across composite tails immediately above prime thresholds ($2797\text{--}2800$, $2897\text{--}2900$, $2999\text{--}3000$, $3191\text{--}3200$), these <!-- const:q7_covering_witness_count -->8<!-- /const --> witnesses prove $L(n) \ge 7$ on <!-- const:q7_proved_integer_count -->24<!-- /const --> distinct integers.

3. **Composite-gap monotonicity corollary ($L(230) = L(231) = L(232) = 3$):**
   - Since <!-- const:composite_gap_L3_min -->230<!-- /const -->, $231$, and <!-- const:composite_gap_L3_max -->232<!-- /const --> are composite, the prime set $[5, n]$ equals $[5, 229]$ while $\{1, \dots, 229\} \subset \{1, \dots, n\}$. Thus any $q = 5$ covering of $\{1, \dots, n\}$ restricts to a $q = 5$ covering of $\{1, \dots, 229\}$.
   - Combining David Balsa's verified $q = 5$ impossibility at $n = 229$ (`5g2wo9`) with our explicit $q = 3$ covering of $\{1, \dots, 232\}$ using primes in $[3, 229]$ (`data/coverings.json`) immediately implies $L(230) = L(231) = L(232) = 3$.
   - The undecided transition interval where $L(n) \in \{3, 5\}$ is thereby narrowed to just <!-- const:undecided_L3_L5_count -->8<!-- /const --> integers: $n \in \{$ <!-- const:undecided_L3_L5_min -->233<!-- /const -->$, \dots, $ <!-- const:undecided_L3_L5_max -->240<!-- /const -->$\}$.

## Repository Contents

| File | Description |
|---|---|
| `data/coverings.json` | All 10 verified prime-residue coverings ($q=3$ at $n=232$; $q=5$ at $n=247$; eight $q=7$ coverings for $n \in \{2477, \dots, 3200\}$). SHA-256 prefix: `<!-- const:coverings_sha256_short -->90fdb050e046d443<!-- /const -->` |
| `data/root_certs_q7.json` | All 11 exact 1-leaf LP-dual $q=7$ UNSAT integer weight vectors ($241 \le n \le 251$). SHA-256 prefix: `<!-- const:root_certs_sha256_short -->c714c2157f119850<!-- /const -->` |
| `verify.py` | Fast (`< 0.5s`) Python 3.9+ stdlib-only exact integer verifier with `--self-test` and `--planted-fault` negative controls. SHA-256 prefix: `<!-- const:verify_sha256_short -->4ce782fc74fb57d3<!-- /const -->` |
| `verify_independent.cpp` | Independent zero-dependency C++17 verifier checking every covering and LP-dual certificate from scratch. |
| `constants.json` | Machine-readable constant manifest bound to this README. |

## Reproduction & Dual Verification

Both verifiers use exact integer arithmetic only and run in under 1 second:

```sh
# 1. Python stdlib verifier (main check + negative controls)
python3 verify.py
python3 verify.py --self-test
python3 verify.py --planted-fault   # exits 10 with VIOLATION:

# 2. Independent C++17 verifier
g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent
./verify_independent data
```

## Credits & Disclosure

- Prior finite frontier credits: Erdős / Bloom problem catalog ([erdosproblems.com/688](https://www.erdosproblems.com/688)), `backlands420` (`e2ytdw`), Fernando Moreno Ruiz (`vjsrpz`), and David Balsa (`5g2wo9`, `davidbp87-droid/erdos-688-exact-L-to-229`).
- Search and packaging were assisted by AI agents using simulated annealing / local search for coverings, LP-duality / multiplicative weights for 1-leaf integer impossibility certificates, and two independent exact verifiers (Python stdlib and C++17). All mathematical conclusions rest solely on the deterministic verification of the finite certificates in `data/`.

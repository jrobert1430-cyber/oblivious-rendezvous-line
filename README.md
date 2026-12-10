# Complete Characterization of Universal Oblivious Self-Distance Symmetric Rendezvous on $\mathbb{Z}$

**Resolving Open Problem 1 of Georgiou, Gravel, Kapusin & Mandic (2026, `arXiv:2609.13632`)**

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20standalone%20Init-blue)](#verification)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20native__decide-0-brightgreen)](#verification)

## Summary of Results

In *Oblivious Self-Distance Symmetric Rendezvous on the Integer Line* (`arXiv:2609.13632`, Section 5), Georgiou, Gravel, Kapusin, and Mandic construct a universal oblivious strategy achieving $\mathbb{E}[T_d] = O(d^{2+\eta})$ for every fixed $\eta > 0$ and pose as their flagship open problem:

> *"The most immediate concerns the unknown-distance setting: does there exist a universal oblivious strategy, independent of $d$, with expected rendezvous time $\Theta(d^2)$?"*

This repository gives a **complete negative resolution** together with an **exact Kraft–Cauchy–Schwarz characterization** of all achievable universal oblivious growth rates, formalized in standalone Lean 4.36.0 (`Init` only, `0` Mathlib, `0` `sorry`, `0` `native_decide`):

1. **Unconditional Boundary Exclusion (`finite_all_d_implies_open_unit_interval`):** Any admissible oblivious strategy $(a_i)_{i \ge 0}$ ($a_0 = 1/2$, $a_i \in [0, 1]$) with finite expected meeting time for every $d \ge 1$ MUST satisfy $0 < a_i < 1$ for every $i \ge 1$ (no $a_k = 0$ confinement trap and no $a_k = 1$ divergence trap).
2. **Invariant Mass Bound (`invariant_mass_bound`):** Setting $\tilde{c}_0 = \tilde{\pi}_0 = 1$, $\tilde{\pi}_i = \tilde{c}_{i-1}/(1 - a_i)$, $\tilde{c}_i = \tilde{\pi}_i a_i$, any strategy with $0 < a_i < 1$ (discharged unconditionally by item 1 whenever all $\mathbb{E}[T_d]$ are finite) and $\mathbb{E}[T_1] \le E(1)$ satisfies
   $$\sum_{k=1}^{N-2} \tilde{c}_k \le 2\,E(1) - \frac{7}{2} \qquad \forall N \ge 2.$$
3. **Distance Lower Bound (`distance_lower_bound`):** For every $d \ge 1$ with $\mathbb{E}[T_d] \le E(d)$,
   $$\frac{1}{2} + \sum_{k=1}^{d-1} \frac{1}{\tilde{c}_k} \le E(d).$$
4. **Exact Universal Dyadic Kraft–Cauchy–Schwarz Law (`dyadic_kraft_cauchy_schwarz`):** For **every** admissible strategy with finite bounds $E(d)$ for all $d \ge 1$,
   $$\sum_{m=1}^{M} \frac{(2^m)^2}{E(2^m)} \le 8\,E(1) - 14 \qquad \forall M \ge 1.$$
5. **Negative Resolution of Open Problem 1 & Sharp Logarithmic Obstruction:**
   - `no_universal_quadratic_strategy`: **NO** universal oblivious strategy achieves $\mathbb{E}[T_d] = O(d^2)$.
   - `no_universal_d2_log_strategy`: **NO** universal oblivious strategy achieves $\mathbb{E}[T_d] = O(d^2 \log_2 d)$.
   - `general_divergent_obstruction`: For **any** positive $f$ whose dyadic reciprocal series $\sum_{m \ge 1} 1/f(2^m)$ diverges, **NO** universal oblivious strategy achieves $\mathbb{E}[T_d] = O(d^2 f(d))$.
6. **Matching Constructive Upper Bound (Slashing $O(d^{2+\eta}) \to O(d^2 f(8d))$):**
   - Via conductance parametrization $c_0 = 1/2$, $c_k > 0$, $a_k = c_k / (c_{k-1} + c_k)$, we prove exact detailed balance (`conductance_detailed_balance`), exact alternating-path edge conductance $c(e_k) = c_k / 2$ along $(0,0) \to (1,-1) \to (2,0) \to \dots \to (2d-1,-1)$ (`alternating_path_conductance`), and even-component mass bound $2c_G \le 8 S^2$ (`even_component_total_mass`).
   - Whenever $f$ is non-decreasing on powers of $2$ and $\sum_{m \ge 1} 1/f(2^m) \le B < \infty$, the alternating-path electrical-network resistance bound (`general_summable_f_resistance_bound`) proves $\sum_{k=0}^{2d-2} 1/c_k \le 2 + (2^M)^2 f(2^{M+1})$ for $2d-1 \le 2^M$, yielding $O(d^2 f(8d))$ via Lemma 9 of `arXiv:2609.13632` (and $O(d^2 f(4d))$ whenever $f(2x)=O(f(x))$).
   - In particular, the explicit rational **dyadic telescoping** strategy $c_k = \frac{1}{2^{m-1} m (m+1)}$ ($m = \lfloor \log_2 k \rfloor + 1$) satisfies $S \le 3/2$ (`dyadic_telescoping_conductance_bound`) and
     $$16 S^2 \sum_{k=0}^{2d-2} \frac{1}{c_k} \le 72 + 36 \cdot (2^M)^2 (M+1)(M+2) = O\!\left(d^2 (\log_2 d)^2\right)$$
     (`dyadic_telescoping_resistance_bound`), improving `arXiv:2609.13632`'s $O(d^{2+\eta})$ by a full polynomial factor $d^\eta$ (and matching $O(d^2 (\log d)^{1+\varepsilon})$ or $O(d^2 \log d (\log\log d)^{1+\varepsilon})$ for any convergent Kraft tail).
7. **Non-Vacuity Witness:** Concrete Archimedean ordered field `RatQ` constructed from scratch in `Init` (`instArchFieldRatQ`, `no_universal_quadratic_strategy_RatQ`, `no_universal_d2_log_strategy_RatQ`).

## Formalization Scope

- **Lower bounds (Theorems 1–3, `no_universal_quadratic_strategy`, `no_universal_d2_log_strategy`, `general_divergent_obstruction`)** are proved **100% end-to-end inside Lean 4.36.0** directly on the exact absorbing Markov transition kernel `Pd` and finite-horizon truncated expected meeting time `H S d T 0 0` $= \sum_{t=0}^{T-1} \mathbb{P}(T_d > t)$ of `arXiv:2609.13632` Section 2.2 (with `∀ T, H S d T 0 0 ≤ E d` expressing $\mathbb{E}[T_d] \le E(d)$ via monotone convergence $\mathbb{E}[T_d] = \sup_T H_T$, over any Archimedean ordered field `ArchField R`, instantiated concretely on `RatQ`).
- **Upper bounds (Theorem 4)** formalize all algebraic and combinatorial ingredients inside Lean 4.36.0 (conductance detailed balance, exact alternating-path edge conductances $c_k/2$, total even-component mass $2c_G \le 8 S^2$, exact telescoping conductance sum $S \le 3/2$, and exact resistance sum bounds); connecting `2 c_G * R_path` to the countable-network hitting-time upper bound $\mathbb{E}[T_d] \le 2 c_G R(0 \leftrightarrow \mathcal{A}_d)$ invokes Lemma 9 of Georgiou–Gravel–Kapusin–Mandic (`arXiv:2609.13632`, Sec. 4.1) and is additionally confirmed numerically by `verify.py` and `sim_verify.c`.

## Verification

```bash
# 1. Standalone Lean 4.36.0 kernel check (Init only, ~3.3s, 0 warnings, 0 sorry, 0 native_decide)
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean ObliviousRendezvousLine.lean

# 2. Zero-dependency Python exact-Fraction & literal Monte Carlo verifier (6/6 checks)
python3 verify.py

# 3. Compiled C (gcc -O3) literal two-agent Monte Carlo verification
gcc -O3 -o sim_verify sim_verify.c -lm && ./sim_verify
```

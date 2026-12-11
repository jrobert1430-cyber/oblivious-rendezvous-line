# Alpöge B.6 Blind Critic Audit Report — DOI-76

**Targets:**
- `/home/jrob1/projects/oblivious-rendezvous-line` (`ObliviousRendezvousLine.lean`, `verify.py`, `sim_verify.c`, `README.md`)
- `/home/jrob1/projects/oblivious-rendezvous-known-d` (`ObliviousRendezvousKnownD.lean`, `verify.py`, `README.md`)

**Target Venues:** *Distributed Computing* / *SIAM J. Comput. (SICOMP)*  
**Audit Date:** 2026-12-11  
**Verdict:** **`CONDITIONAL SIGN-OFF`** (0 P0 defects; 4 P1 manuscript/verification conditions; 4 P2 presentation refinements)

---

## Executive Summary

Both standalone Lean 4.36.0 (`Init`-only, zero Mathlib) formalizations pass kernel type-checking cleanly (`0` warnings under `-DwarningAsError=true`, `0 sorry`, `0 admit`, `0 native_decide`, `0` custom axioms, strictly standard axioms `{propext, Classical.choice, Quot.sound}`), and all independent Python (`12/12` checks) and C (`sim_verify.c`, `-Wall -Wextra`, `0` warnings, `0` timeouts) verification suites pass.

Most decisively, an independent exact-rational linear-system solve of the formalized 2D Markov kernel `Pd` at $d = 1$ with level-2 strategy $a = (1/2,\, 0.199257,\, 0)$ yields $\mathbb{E}[T_1] = 6.4670988308$, matching the published optimal value $R_1 \approx 6.4670988308$ of Georgiou, Gravel, Kapusin, and Mandic (`arXiv:2609.13632`) to **all 10 decimal digits**. This locks model equivalence (even separation $2d$, synchronous unit $\pm 1$ steps without waiting, unsigned self-distance probabilities $a_{|x|}$ away / $1-a_{|x|}$ toward, $a_0 = 1/2$, reflection/chirality invariance, and exact vertex meeting $x - y = 2d$ with zero edge-crossing) beyond reasonable doubt.

The audit issues **`CONDITIONAL SIGN-OFF`** (rather than unconditional `SIGN-OFF`) because of **one external primary-source check (P1-1)** that web search summaries alone could not expose verbatim (specifically, confirming the literal `1/512` constant in Theorem 4.1 and verbatim Section 5 Open Problem 1 text + printed author order directly against the `arXiv:2609.13632` PDF/TeX source), together with **three trust-boundary / scope disclosures (P1-2, P1-3, P1-4)** that must be stated transparently in the unified manuscript.

---

## 1. Kernel & Executable Verification Matrix

| Repository / Artifact | Command | Exit | Wall Time | LOC | Theorems | Defs | Forbidden Tokens (`sorry`, `admit`, `native_decide`, `axiom`, `unsafe`, `extern`) | Axioms |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `oblivious-rendezvous-line` / `ObliviousRendezvousLine.lean` | `elan run leanprover/lean4:v4.36.0 lean ObliviousRendezvousLine.lean` (+ `-DwarningAsError=true`) | `0` (`0`) | `2.40 s` | `2,793` | `221` | `40` | `0` (in code; 1 doc-comment mention on L5) | Strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ (15/15 printed) |
| `oblivious-rendezvous-line` / `verify.py` | `python3 verify.py` | `0` | `<1 s` | `286` | — | — | — | `6/6` exact-`Fraction` & MC checks PASS |
| `oblivious-rendezvous-line` / `sim_verify.c` | `gcc -O3 -Wall -Wextra` (built & run in `/tmp`) | `0` | `25 s` | `125` | — | — | `0` compiler warnings | 3 strategies (`Dyadic`, `Const 0.35`, `Paper Def 3`), `0` timeouts, all bounds satisfied |
| `oblivious-rendezvous-known-d` / `ObliviousRendezvousKnownD.lean` | `elan run leanprover/lean4:v4.36.0 lean ObliviousRendezvousKnownD.lean` (+ `-DwarningAsError=true`) | `0` (`0`) | `2.47 s` | `4,168` | `264` | `44` | `0` (`1` benign `private noncomputable def posPart` L1839) | Strictly $\subseteq \{\text{propext}, \text{Classical.choice}, \text{Quot.sound}\}$ (14/14 printed) |
| `oblivious-rendezvous-known-d` / `verify.py` | `python3 verify.py` | `0` | `<1 s` | `283` | — | — | — | `6/6` exact-`Fraction`, 60-digit `Decimal`, & MC checks PASS |

**Combined Lean 4.36.0 footprint:** `6,961` LOC, `485` proved theorems, `84` definitions, `0` Mathlib dependencies, concrete `RatQ` non-vacuity witnesses in both files.

### Verified Exported Theorem Inventory & Exact Axiom Footprints

**`ObliviousRendezvousLine.lean` (15 audited exports):**
- `[propext]`: `conductance_detailed_balance`
- `[propext, Quot.sound]`: `even_component_total_mass`, `dyadic_telescoping_conductance_bound`, `dyadic_telescoping_resistance_bound`, `general_summable_f_resistance_bound`
- `[propext, Classical.choice, Quot.sound]`: `finite_all_d_implies_open_unit_interval`, `invariant_mass_bound`, `distance_lower_bound`, `dyadic_kraft_cauchy_schwarz`, `general_divergent_obstruction`, `no_universal_quadratic_strategy`, `no_universal_d2_log_strategy`, `alternating_path_conductance`, `no_universal_quadratic_strategy_RatQ`, `no_universal_d2_log_strategy_RatQ`

**`ObliviousRendezvousKnownD.lean` (14 audited exports):**
- `[propext]`: `pure_int_sos_identity`
- `[propext, Quot.sound]`: `triA_mul_triB_ge`
- `[propext, Classical.choice, Quot.sound]`: `finite_d_implies_open_below_d`, `H_ge_sum_PsurvRefl_sq`, `discrete_L2_lower_bound`, `M1Fn_zero_eq`, `M1Fn_neg_d_eq`, `H2Refl_le_U2`, `four_M1_sq_le_nine_M1nd_E`, `sos_lb_4491_625`, `known_distance_sharp_lower_bound`, `known_distance_beats_408x_thm41`, `known_distance_sharp_lower_bound_RatQ`, `known_distance_beats_408x_thm41_RatQ`

---

## 2. Bibliographic & Literature Verification

### Target Paper (`arXiv:2609.13632`)
- **Title:** *Oblivious Self-Distance Symmetric Rendezvous on the Integer Line*
- **Authors:** Konstantinos Georgiou, Claude Gravel, Joey Kapusin, and Lazar Mandic (Toronto Metropolitan University). *(Note P2-4: arXiv/index listings vary between "Kapusin, Mandic" and "Mandic, Kapusin"; verify exact printed author order on the PDF before locking BibTeX.)*
- **Identifier & Venue:** `arXiv:2609.13632 [cs.DM]`, presented at the *37th International Symposium on Algorithms and Computation (ISAAC 2026)* (LIPIcs / Dagstuhl).
- **Verified Structure & Results from `search_web`:**
  - **Section 2 / 2.2 (Markovian Reformulation):** Two agents start at initial separation $2d$ ($d \ge 1$) on $\mathbb{Z}$ with no shared orientation, executing an identical oblivious self-distance strategy $(a_i)_{i \ge 0}$ where $a_k$ is the probability of stepping one unit farther away from one's own starting point and $1 - a_k$ toward it; at distance $0$, both moves increase distance to $1$ ($a_0 = 1/2$ by lack of chirality).
  - **Section 3 (Small $d$):** Truncated chains (finite-support upper bounds) and weak-peek chains (lower bounds); exact determination $R_1 \approx 6.4670988308$ via a level-2 truncated chain; rigorous upper bounds $< 7.83 d^2$ for $d = 2, \dots, 6$.
  - **Section 4 / 4.1 (Asymptotic Bounds & Electrical Representation):** Theorem 4.1 establishes $R_d = \Omega(d^2)$ (giving $R_d = \Theta(d^2)$ for known $d$). Lemma 9 proves the countable reversible Markov chain commute-time identity $\mathbb{E}[T_{a\to b}] + \mathbb{E}[T_{b\to a}] = 2 c_G R(a\leftrightarrow b)$ for finite total conductance $c_G$. Unknown-distance universal strategy achieves $O(d^{2+\eta})$ for every fixed $\eta > 0$.
  - **Section 5 (Conclusion & Future Directions):** Poses the immediate open question on the unknown-distance setting (*"Several natural questions remain open. The most immediate concerns the unknown-distance setting: does there exist a universal oblivious strategy, independent of..."*). *(See P1-1 below regarding exact PDF verification of the literal `1/512` constant and verbatim Section 5 clause.)*

### Foundational Rendezvous Literature Verified
- **Alpern (1995):** S. Alpern, *"The Rendezvous Search Problem"*, *SIAM J. Control Optim.* 33(3):673–683.
- **Alpern & Gal (2003):** S. Alpern and S. Gal, *The Theory of Search Games and Rendezvous*, Kluwer Academic Publishers (also Alpern & Gal 1995 on the line).
- **Dessmark, Fraigniaud, Kowalski, & Pelc (2006):** *"Deterministic Rendezvous in Graphs"*, *Algorithmica* 46(1):69–96 (preliminary ESA 2003).
- **Kranakis, Krizanc, & Rajsbaum (2006):** *"Mobile Agent Rendezvous: A Survey"*, SIROCCO 2006 (LNCS 4056).
- **Ta-Shma & Zwick (2014):** *"Deterministic Rendezvous, Treasure Hunts, and Strongly Universal Exploration Sequences"*, *ACM Trans. Algorithms* 10(3) (preliminary SODA 2007).

---

## 3. Adversarial 4-Shard Audit

### Shard A — Model Equivalence vs. `arXiv:2609.13632`
- **State coordinates & absorbing condition:** With Agent 1 starting at $-d$ and Agent 2 at $+d$ (separation $2d$), letting $x, y \in \mathbb{Z}$ be each agent's global displacement from its own start, vertex coincidence is $-d + x = d + y \iff x - y = 2d$. Both Lean files define `Pd` absorbing on `x - y ≥ 2 * d` from initial state `(0, 0)`.
- **No edge-crossing / parity exactness:** Because every step changes $x$ by $\pm 1$ and $y$ by $\pm 1$, $x - y$ changes by $\{-2, 0, +2\}$ and starts at $0$. Hence $x - y$ remains even forever and can never jump strictly from $\le 2d - 2$ to $> 2d$ without hitting $x - y = 2d$. Thus `x - y ≥ 2 * d` is strictly equivalent to vertex-only rendezvous `x - y = 2 * d`.
- **Chirality / orientation invariance:** Because `bProb S 0 = 1/2` and `bProb S (-x) = 1 - bProb S x` for all $x \ne 0$ (verified in `bProb_neg_symm`), reversing either agent's local left/right axis leaves its global transition law on $\mathbb{Z}$ **strictly identical**. Same-chirality and opposite-chirality deployments induce the exact same Markov kernel `Pd`.
- **No waiting / unsigned self-distance:** Verified verbatim against `arXiv:2609.13632` quotes ("$a_k$ denotes the probability that an agent at distance $k$ from her starting point moves one step farther away... Consequently, $1 - a_i$ is the probability that the agent moves toward her starting point").
- **10-digit numerical lock:** Solving $(I - P)h = 1$ in exact Python `Fraction` arithmetic on `Pd` for $d = 1$, $a_0 = 1/2, a_1 = 0.199257, a_2 = 0$ produces $\mathbb{E}[T_1] = 6.4670988308$, reproducing `arXiv:2609.13632`'s published $R_1 \approx 6.4670988308$ to all 10 digits.

### Shard B — Boundary & Degeneracy Cases
- **$d = 1$ and finite-support truncation ($a_d = 0$):**
  - At $d = 1$ with $a_1 = 0$, both agents meet at $t = 1$ with prob $1/4$ and deterministically return to $(0,0)$ at $t = 2$ with prob $3/4$, giving exact $\mathbb{E}[T_1] = 7 < \infty$.
  - Crucially, `ObliviousRendezvousKnownD.lean` does **not** falsely exclude $a_d = 0$: `finite_d_implies_open_below_d` proves $0 < a_i < 1$ strictly for $1 \le i < d$ (vacuous at $d = 1$), and the reflected 1D kernel `bRefl` reflects at $-d$ and absorbs at $+d$, never querying $a_i$ for $i \ge d$.
  - Conversely, for any $1 \le k < d$: $a_k = 0$ confines $|x|, |y| \le k \implies x - y \le 2k < 2d$ (`zero_action_trap`), and $a_k = 1$ creates an inescapable trap $\{x \le -k, y \ge k\}$ reached with positive probability (`one_action_trap_region`, `one_action_reach_prob_lt`) even if $a_{k+1} = 0$.
- **Universal unknown-$d$ boundary exclusion:** In `ObliviousRendezvousLine.lean`, requiring finiteness for all $d \ge 1$ unconditionally forces $0 < a_i < 1$ for every $i \ge 1$ (`finite_all_d_implies_open_unit_interval`), with zero hidden assumptions on $S$.
- **Small $d = 1, 2, 3, 4$ in SOS proof:** `sos_P_nonneg` explicitly handles $d = 1, 2, 3$ individually and $d \ge 4$ uniformly via $r = d - 4 \ge 0$ with $357500 P = L^2 + d^2 (5437376 r^2 + 19188859008 r + 9068438016) \ge 0$. Independent exact verification across $d \in \{1, 2, 3, 4, 5, 10, 50, 100, 1000\}$ confirms the finite-$d$ relaxation minimum decreases monotonically from $1.0$ ($d=1$), $8/9 \approx 0.888889$ ($d=2$), $0.856990$ ($d=3$), $0.841746$ ($d=4$) to $C_{\mathrm{LB}} \approx 0.798449 > 499/625 = 0.7984$.
- **Edge-case check ($d = 0$):** Both repos restrict to `1 ≤ d` (agents start separated by $2d \ge 2$). No hidden restriction on $d \ge 1$ or on the strategy space $[0,1]^\mathbb{N}$ (with $a_0 = 1/2$) exists.

### Shard C — Exact Bounds, Sharpness & `408.78×` Claim
Independent 80-digit `Decimal` and exact `Fraction` recomputation confirms every constant and algebra step:
1. **Known-$d$ algebraic lower bound (`ObliviousRendezvousKnownD.lean`):**
   - Exact moment formulas: $M_1(0) = 3d + 4A + 2B$, $M_1(-d) = 4(d + A + B)$, with $4AB \ge (d(d-1))^2$.
   - Discrete $L^2$ inequality $8 I_0^3 \le 9 I_2 J$ + second-moment bound $I_2 \le 2 M_1(-d) M_1(0)$ gives $(3d + 4A + 2B)^2 \le 9(d + A + B) E$, i.e., $E \ge \frac{(3d + 4A + 2B)^2}{9(d + A + B)}$.
   - Exact asymptotic infimum as $d \to \infty$ (minimizing $\frac{2(2s+1)^2}{9\sqrt{s}(s+1)}$ at $2s^2 + 3s - 1 = 0$):
     $$s^* = \frac{\sqrt{17} - 3}{4} \approx 0.28077640640441513746, \qquad C_{\mathrm{LB}} = \frac{2(2s^*+1)^2}{9\sqrt{s^*}(s^*+1)} \approx 0.79844906339117911244.$$
   - Lean rational certificate: $\frac{499}{625} = 0.7984$ (slack $C_{\mathrm{LB}} - 499/625 \approx 4.9063 \times 10^{-5}$).
   - Ratio vs. $\frac{1}{512} d^2$ (claimed baseline from `arXiv:2609.13632` Thm 4.1 — see **P1-1**):
     - Exact rational ratio of Lean bound: $\frac{499/625}{1/512} = \frac{255488}{625} = 408.7808\times$.
     - Exact analytic infimum ratio: $C_{\mathrm{LB}} / (1/512) \approx 408.805920\times$.
     - Lean theorem `known_distance_beats_408x_thm41` certifies the strict integer multiple $408 \cdot (d^2 / 512) < E$.
2. **Unknown-$d$ Kraft–Cauchy–Schwarz & Upper Bound (`ObliviousRendezvousLine.lean`):**
   - Lower-bound constants: $\sum_{k=1}^{N-2} \tilde{c}_k \le 2 E(1) - \frac{7}{2}$, $\frac{1}{2} + \sum_{k=1}^{d-1} \frac{1}{\tilde{c}_k} \le E(d)$, and $\sum_{m=1}^{M} \frac{(2^m)^2}{E(2^m)} \le 8 E(1) - 14$. All constants and signs checked; zero factor-of-2 errors.
   - Upper-bound conductance constants: $c_0 = 1/2$, $\pi_0 = 1$, $\pi_{k+1} = c_k + c_{k+1}$ gives exact 1D detailed balance. On the reachable even parity component $G_{\text{even}} = (\mathbb{Z}_{\text{even}}^2) \sqcup (\mathbb{Z}_{\text{odd}}^2)$, total stationary measure is $2 c_{G_{\text{even}}} = (2S)^2 + (2S)^2 = 8 S^2$ (`even_component_total_mass`). Along the $(2d-1)$-edge alternating path $(0,0)\to(1,-1)\to\dots\to(2d-1,-1)\in\mathcal{A}_d$, each edge has exact conductance $c_k / 2$ (`alternating_path_conductance`), giving $R(P) = 2 \sum_{k=0}^{2d-2} 1/c_k$ and $2 c_{G_{\text{even}}} R(P) = 16 S^2 \sum_{k=0}^{2d-2} 1/c_k$. For dyadic telescoping $S = 3/2$, $16 S^2 = 36$, yielding $36 \sum_{k=0}^{2d-2} 1/c_k \le 72 + 36 (2^M)^2 (M+1)(M+2)$ whenever $2d - 1 \le 2^M$ (`dyadic_telescoping_resistance_bound`). Every single factor of $2$ is exact.

### Shard D — Kernel, Axioms & Trust Boundary
- **Inside the Lean 4.36.0 kernel (100% machine-checked):**
  - All `ArchField` ordered-field algebra and concrete `RatQ` quotient-rational non-vacuity models.
  - The exact 2D absorbing Markov transition operator `Pd`, survival probabilities `Psurv`, and finite-horizon partial sums `H S d T 0 0`.
  - Complete end-to-end proofs of all **lower-bound theorems** in both repos (`finite_all_d_implies_open_unit_interval`, `invariant_mass_bound`, `distance_lower_bound`, `dyadic_kraft_cauchy_schwarz`, `general_divergent_obstruction`, `no_universal_quadratic_strategy`, `no_universal_d2_log_strategy`, `finite_d_implies_open_below_d`, `H_ge_sum_PsurvRefl_sq`, `discrete_L2_lower_bound`, `four_M1_sq_le_nine_M1nd_E`, `sos_lb_4491_625`, `known_distance_sharp_lower_bound`, `known_distance_beats_408x_thm41`).
  - All algebraic/combinatorial ingredients of the **unknown-$d$ upper bound** (`conductance_detailed_balance`, `alternating_path_conductance`, `even_component_total_mass`, `general_summable_f_resistance_bound`, `dyadic_telescoping_conductance_bound`, `dyadic_telescoping_resistance_bound`).
- **Outside the Lean kernel (explicit mathematical bridges):**
  1. **Monotone Convergence expectation bridge:** Identifying $\mathbb{E}[T_d] = \sup_T H(S, d, T, 0, 0)$ on a Kolmogorov product probability space (standard textbook identity $\mathbb{E}[T] = \sum_{t=0}^\infty \mathbb{P}(T > t)$ for $\mathbb{N}$-valued $T$).
  2. **Countable electrical-network hitting-time bridge (unknown-$d$ upper bound only):** Linking $2 c_{G_{\text{even}}} R(P)$ to $\mathbb{E}[T_d] \le 2 c_{G_{\text{even}}} R((0,0)\leftrightarrow v_{2d-1}) \le 2 c_{G_{\text{even}}} R(P)$ via Lemma 9 of `arXiv:2609.13632` and Rayleigh monotonicity (additionally cross-checked empirically in `verify.py` and `sim_verify.c`).

---

## 4. Actionable Caveats for the Unified Manuscript

### P0 (Blocking)
- **None.**

### P1 (Must Resolve / Document Before Submission)
1. **P1-1 — Direct Primary-Source Check on `arXiv:2609.13632` PDF:** Web search confirmed $R_d = \Omega(d^2)$ (Theorem 4.1), $R_1 \approx 6.4670988308$, Lemma 9, and the Section 5 open problem on universal unknown-distance strategies, but search summaries did not expose the verbatim constant `1/512` or the full verbatim closing clause of Section 5 Open Problem 1. Before submission, verify directly against the `arXiv:2609.13632` PDF/TeX: (a) that `1/512 * d^2` is the exact Theorem 4.1 constant (and note whether it is explicit in the theorem statement or extracted from its proof), and (b) the exact verbatim quote of Section 5 Open Problem 1. *(The theorem $R_d \ge \frac{499}{625} d^2$ itself is unconditional and unaffected.)*
2. **P1-2 — Explicit Trust-Boundary Statement:** State clearly in the manuscript's formalization section that (i) the monotone-convergence identification $\mathbb{E}[T_d] = \sup_T H_T$ bridges the Lean `ArchField` partial-sum theorems to Kolmogorov expectation, and (ii) the upper-bound electrical-network inequality $\mathbb{E}[T_d] \le 2 c_{G_{\text{even}}} R(P)$ invokes `arXiv:2609.13632` Lemma 9 on the single target vertex $v_{2d-1} = (2d-1, -1) \in \mathcal{A}_d$ (using single-vertex hitting $T_{(0,0)\to\mathcal{A}_d} \le T_{(0,0)\to v_{2d-1}}$ avoids any subtle infinite-set shorting argument).
3. **P1-3 — Explicit Model-Scope Boundaries:** State clearly in Section 2 that the formalized model matches `arXiv:2609.13632` verbatim: even initial separation $2d$ ($d \ge 1$), synchronous discrete $\pm 1$ steps without waiting, unsigned self-distance (chirality-invariant), and vertex meeting. Note explicitly that odd initial separation (parity lock without waiting/edge-crossing), lazy waiting steps, or signed local chirality are outside the proved theorem scope.
4. **P1-4 — Precision on `408×` vs. `408.78×` vs. `408.81×` and Small-$d$ Bounds:** Distinguish cleanly in prose and tables between the Lean-certified strict inequality `> 408×` (`known_distance_beats_408x_thm41`), the exact rational ratio `(499/625)/(1/512) = 408.7808×`, and the analytic infimum ratio `C_LB/(1/512) ≈ 408.81×`, and note that at $d = 1$ the intermediate bound `four_M1_sq_le_nine_M1nd_E` already gives $E \ge 1$ (while $R_1 \approx 6.4671$).

### P2 (Minor Refinements)
1. **P2-1:** Explain clearly that `bitLen d = ⌊log_2 d⌋ + 1` in `no_universal_d2_log_strategy` cleanly handles $d = 1$ (where $\log_2 1 = 0$) and is $\Theta(\log_2 d)$ for $d \ge 2$.
2. **P2-2:** Spell out the $2^M < 4d$ ($2^{M+1} < 8d$) argument connecting `general_summable_f_resistance_bound` to $O(d^2 f(8d))$ (and $O(d^2 f(4d))$ under doubling $f(2x)=O(f(x))$).
3. **P2-3:** Mention in the formalization appendix that the single `private noncomputable def posPart` in `ObliviousRendezvousKnownD.lean` (L1839) simply uses `Classical.propDecidable` on an abstract `ArchField R` and introduces no non-standard axioms.
4. **P2-4:** Verify the exact printed author ordering of `arXiv:2609.13632` (Kapusin/Mandic order) and ISAAC 2026 / LIPIcs publication metadata before finalizing `.bib`.

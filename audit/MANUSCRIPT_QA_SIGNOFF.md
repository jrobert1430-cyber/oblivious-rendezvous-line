# Manuscript QA & Dual-Critic Sign-Off — Oblivious Self-Distance Rendezvous on the Line

- **Manuscript:** `/home/jrob1/projects/oblivious-rendezvous-line/paper/main.tex` & `main.pdf`
- **Date:** 2026-12-11
- **Verdict:** **`PASS`**
- **Final Page Count:** `27` pages (`660,172` bytes)
- **Final LaTeX Build Status (`pdflatex` + `bibtex` + `pdflatex` + `pdflatex`):** `0` errors, `0` warnings, `0` overfull `\hbox`, `0` bad underfull `\hbox`, `0` undefined citations/references; temporary build artifacts (`main.{aux,bbl,blg,log,out}`) cleaned.

---

## 1. Layout & Visual PDF QA (`pdftoppm -png -r 150` Inspection)

All `5` initial overfull hboxes and `1` underfull hbox were resolved cleanly, and every page containing a figure or table (Page 1, Table 1 p. 5, Figure 1 p. 14, Figure 2 p. 17, Table 2 p. 22, Table 3 p. 25, Table 4 p. 26) was visually inspected via rendered PNGs:

| Target | Initial Defect Found | Fix Applied & Re-Verified Status |
| :--- | :--- | :--- |
| Lines 137–139 (`1.14pt` overfull) | Unbreakable inline math on doubling condition line | Tightened wording; `0` overfull |
| Lines 145–146 (`37.27pt` overfull) | Long inline `O(d^2 \log_2 d (\log_2 \log_2 d)^{1+\varepsilon})` | Split sentence cleanly with `\bigl/\bigr`; `0` overfull |
| Lines 307–308 (`8.04pt` overfull) | Indented `enumerate` item with `H_d(S,T;0,0) \le E_d` | Tightened phrasing (`If H_d(S,T;0,0) \le E_d < \infty`); `0` overfull |
| Line 585 (`21.22pt` overfull) | Single-line Eq. (4.3) (`eq:even_mass`) in `enumerate` | Converted to 2-line `aligned` inside `equation`; `0` overfull |
| Line 848 (`144.87pt` overfull) | Single-line reflecting-boundary display in Lemma 5.1 | Converted to 2-line `align*`; `0` overfull |
| Lines 1112–1117 (`badness 1824`→`6741`) | Long unbreakable `\code{...}` tokens & `Classical.propDecidable` | Set `\penalty0` after `\_` in `\code`, added `Classical.\allowbreak propDecidable`, tightened wording; `0` underfull |
| Figure 1 (`fig:lattice_path`, p. 14) | Text/line collisions on `y=0`, `v_0=(0,0)`, `c_1/2`, `c_3/2`, `\mathcal{A}_d (absorbing)` | Repositioned axes start (`x=15`) and all 5 labels into clean white space; re-verified `0` collisions |
| Figure 2 (`fig:known_d_pipeline`, p. 17) | Stage 2 text clipped right border; Stage 5 used undefined symbols `X, Z` | Widened top boxes (`42mm`), tightened Stage 2 label, replaced Stage 5 with explicit `625(3d+4A+2B)^2 \ge 4491 d^2(d+A+B)`; re-verified `0` clipping |
| Table 2 (`tab:finite_d_min`, p. 22) | Minor left indent on `\multicolumn{2}{l}` summary row | Changed to `\multicolumn{2}{@{}l}`; re-verified flush alignment |
| Table 3 (`tab:trust_matrix`, p. 25) | Tight vertical spacing between rows with inline sums | Added `\renewcommand{\arraystretch}{1.06}`; re-verified crisp row clearance and in-section float placement |

---

## 2. Dual-Critic Rigor & Comprehension QA

### P0 Mathematical Defects Caught & Fixed (2)
1. **P0 — Lemma 5.2 (`lem:discrete_L2`, Stage 2 boundary factorization):** The original identity $(w + \beta/2)^3 - 3\beta w^2 = (\beta/2 - w)(\beta^2/4 + \beta w - w^2)$ was algebraically false (off by $\frac{1}{2}\beta^2 w$). Replaced with the exact verified positive sum
   $$U_t^3 - 3\beta w^2 = \Bigl(w + \frac{\beta}{2}\Bigr)^3 - 3\beta w^2 = w^3 + \frac{3}{2}\beta w\Bigl(\frac{\beta}{2} - w\Bigr) + \frac{\beta^3}{8} > 0$$
   for $0 < w < \beta/2$ (verified exact in Python `Fraction` arithmetic).
2. **P0 — Lemma 5.3 (`lem:reflected_moments`, Stage 3 positive-side increment $\delta_{d+k}$):** The original closed form wrote $3 c_0/c_k$ instead of $4 c_0/c_k$ (missing $+c_0$ from $1/a_k = 1 + c_{k-1}/c_k$ in $c_k\delta_{d+k} = c_k + c_{k-1} + c_{k-1}\delta_{d+k-1}$), causing a fudged grouping argument for $M_1(0) = 3d + 4A + 2B$. Fixed to the exact formula
   $$\delta_{d+k} = 4\frac{c_0}{c_k} + 1 + 2\sum_{j=1}^{d-1}\frac{c_j}{c_k} + 2\sum_{j=1}^{k-1}\frac{c_j}{c_k}$$
   with an airtight term-by-term accounting of constants ($3 + (d-1) + 2(d-1) = 3d$) and $(j,k)$ pairs (verified exact across $d = 1, \dots, 7$ for arbitrary rational strategies in Python).

### P1 Precision & Consistency Defects Caught & Fixed (2)
1. **P1 — Table 4 (`tab:empirical`, p. 26):** Rows 1–3 (`UB = 72.00`, `576.00`, `6,192.00`) originally cited `(Eq. (1.4))` (`eq:dyadic_tele_intro`, which evaluates to $144, 6{,}984, 46{,}152$); corrected to `(Eq. (4.7))` (`eq:Td_elec_ub`), the exact path-resistance upper bound $36\sum_{k=0}^{2d-2} c_k^{-1}$.
2. **P1 — Section 6 Lean Definition Count:** Module K (`ObliviousRendezvousKnownD.lean`) contains `45` definitions (`38` public `def`, `6` `private def`, and `1` `private noncomputable def posPart`), making the combined total `85` definitions (updated from `44` / `84`).

### Independent Computational, Symbol, Bridge & Hygiene Verification
- **Exact constants (Python 60-digit `Decimal` & exact `Fraction`):**
  - $s^* = (\sqrt{17}-3)/4 = 0.280776406404415\ldots$, $C_{\mathrm{LB}} = 0.798449063391179\ldots$, $499/625 = 0.7984$, slack $= 4.9063\times 10^{-5}$.
  - Exact rational ratio $(499/625)/(1/512) = 255{,}488/625 = 408.7808\times$; analytic infimum ratio $C_{\mathrm{LB}}/(1/512) = 408.8059\times \approx 408.81\times$; strict integer check $408 \cdot 625 = 255{,}000 < 255{,}488 = 499 \cdot 512$.
  - Exact linear-system solve $(I - P_1)h = \mathbf{1}$ at $d=1$, $a = (1/2, 0.199257, 0)$ yields $\mathbb{E}[T_1] = 6.467098830779466$, matching $R_1 \approx 6.4670988308$ to all 10 digits.
  - Table 2 finite-$d$ relaxation minima (`d = 1, 2, 3, 4, 10, 100, 1000, \infty`) verified to all displayed digits.
  - Pure-integer SOS ring identity (`pure_int_sos_identity`), small-$d$ expansions ($d=1,2,3$), and $d\ge 4$ discriminant $5{,}437{,}376\,r^2 + 19{,}188{,}859{,}008\,r + 9{,}068{,}438{,}016$ verified with exact zero polynomial residual.
  - Electrical-network constants ($2c_{G_{\mathrm{even}}} = 8S_{\mathrm{tot}}^2$, $16S_{\mathrm{tot}}^2 = 36$) and lower-bound constants ($2E(1) - 7/2$, $8E(1) - 14$) verified; both `verify.py` suites pass `6/6` (`12/12` total).
- **Lean 4.36.0 inventory & identifiers:** `ObliviousRendezvousLine.lean` (`2,793` LOC, `221` thms, `40` defs) and `ObliviousRendezvousKnownD.lean` (`4,168` LOC, `264` thms, `45` defs) — **100% (`37/37`)** of Lean identifiers cited in `main.tex` verified as exact declarations.
- **Proof Bridges audited:** Bridge 1 (Proposition 2.2, Monotone Convergence) and Bridge 2 (Theorem 4.2, countable single-vertex Rayleigh hitting bound $T_{(0,0)\to\mathcal{A}_d} \le T_{(0,0)\to v_{2d-1}}$ via finite exhaustions) verified sound with zero missing hypotheses or index slips.
- **All 4 P1 Guardrails from `audit/BLIND_CRITIC_AUDIT.md` verified:**
  1. **P1-1 (`arXiv:2609.13632v2` primary source):** Checked directly against live `arXiv:2609.13632v2` HTML — confirmed exact author order (`Georgiou, Gravel, Kapusin, Mandic`), exact $R_d \ge \frac{1}{512}d^2$ constant in Theorem 2 / Section 4.2 (with Footnote 2 noting $T = \frac{1}{2}d^2$ yields $1/512$), and verbatim Section 5 Open Problem 1 text.
  2. **P1-2 (Trust Boundary):** Section 6.1 & Table 3 transparently separate Lean-checked kernel theorems from Bridges 1–2.
  3. **P1-3 (Model Scope):** Section 2.2 explicitly delineates even separation $2d$, synchronous unit $\pm 1$ steps without waiting, and unsigned self-distance chirality invariance.
  4. **P1-4 (Constant Distinction):** Abstract, Section 1.1, and Table 1 cleanly distinguish `> 408×` (Lean strict integer multiple), `408.7808×` (exact rational ratio `255,488/625`), and `408.81×` (analytic infimum ratio), plus the $d=1$ intermediate bound $\mathbb{E}[T_1] \ge 1$.
- **Rule 6 Voice & PDF Text Hygiene:** `0` stray `!` in prose, `0` hype words, `0` internal workflow jargon (`DOI-76`), `0` unresolved `??` or `[?]` in `pdftotext main.pdf`.

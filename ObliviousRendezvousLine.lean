/-
  Complete Characterization of Universal Oblivious Self-Distance
  Symmetric Rendezvous on Z (Resolving Open Problem 1 of arXiv:2609.13632)

  Standalone Lean 4.36.0 formalization (Init only, 0 Mathlib, 0 sorry, 0 native_decide).

  Main results proved end-to-end:
  1. Non-vacuous Archimedean ordered field interface `ArchField` with concrete model `RatQ`.
  2. Exact 2-agent synchronous oblivious self-distance Markov chain on Z x Z,
     exact finite-horizon expectation `Q`, truncated hitting time `H`, and survival `Psurv`.
  3. Complete boundary exclusion (`zero_action_trap`, `one_action_trap`,
     `finite_all_d_implies_open_unit_interval`): finite expected meeting time for all d >= 1
     forces 0 < a_i < 1 for every i >= 1.
  4. Exact finite-horizon Optional Stopping Theorem (`ost_lower_bound`) and Markov tail bound
     (`markov_psurv`).
  5. Theorem 1 (`invariant_mass_bound`): For any strategy with 0 < a_i < 1 and forall T, H_T(1) <= E1,
       sum_{k=1}^{N-2} tc(k) <= 2 * E1 - 7/2  for every N >= 2.
  6. Theorem 2 (`distance_lower_bound`): For any d >= 1 and forall T, H_T(d) <= Ed,
       1/2 + sum_{k=1}^{d-1} 1 / tc(k) <= Ed.
  7. Theorem 3 (`dyadic_kraft_cauchy_schwarz`, `no_universal_quadratic_strategy`,
     `no_universal_d2_log_strategy`, `general_divergent_obstruction`):
     - Exact dyadic Kraft-Cauchy-Schwarz obstruction (for ALL admissible strategies, no extra hypothesis):
         sum_{m=1}^{M} (2^m)^2 / E(2^m) <= 8 * E(1) - 14   for every M >= 1.
     - Negative resolution of Open Problem 1 (arXiv:2609.13632, Sec. 5):
         NO universal oblivious strategy achieves E[T_d] = O(d^2).
     - Sharp logarithmic obstruction:
         NO universal oblivious strategy achieves E[T_d] = O(d^2 * log_2(d)).
     - General Kraft obstruction: if sum_{m>=1} 1/f(2^m) diverges, no strategy achieves O(d^2 f(d)).
  8. Theorem 4 (`conductance_detailed_balance`, `alternating_path_conductance`,
     `even_component_total_mass`, `dyadic_telescoping_conductance_bound`,
     `dyadic_telescoping_resistance_bound`, `general_summable_f_resistance_bound`):
     - Conductance-parametrized reversible product chain on G_even with 2 c_G <= 8 S^2 and
       alternating path edge conductance c(e_k) = c_k / 2 reaching (2d-1, -1) in A_d.
     - Explicit rational dyadic telescoping strategy c_k = 1 / (2^{m-1} m (m+1)):
       exact S <= 3/2 and effective-resistance bound 16 S^2 sum_{k=0}^{2d-2} 1/c_k
       <= 72 + 36 * (2^M)^2 * (M + 1) * (M + 2) = O(d^2 (log_2 d)^2).
     - General summable-f matching resistance bound O(d^2 f(4d)) whenever sum_{m>=1} 1/f(2^m) < inf.
-/

set_option autoImplicit false

namespace ObliviousRendezvousLine

/-! ## Section 1: Archimedean Ordered Field Interface -/

class ArchField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  nat_archimedean : ∀ x : R, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section FieldBasics

variable {R : Type} [F : ArchField R]

instance : Zero R := ⟨F.zero⟩
instance : One R := ⟨F.one⟩
instance : Add R := ⟨F.add⟩
instance : Neg R := ⟨F.neg⟩
instance : Sub R := ⟨fun a b => F.add a (F.neg b)⟩
instance : Mul R := ⟨F.mul⟩
instance : Div R := ⟨fun a b => F.mul a (F.inv b)⟩
instance : LE R := ⟨F.le⟩
instance : LT R := ⟨F.lt⟩

def ofNatR : Nat → R
  | 0 => 0
  | n + 1 => ofNatR n + 1

@[simp] theorem ofNatR_zero : ofNatR (R := R) 0 = 0 := rfl
@[simp] theorem ofNatR_succ (n : Nat) : ofNatR (R := R) (n + 1) = ofNatR n + 1 := rfl

-- Syntactic aliases matching `+`, `*`, `0`, `1`, `≤`, `<`
theorem f_add_assoc (a b c : R) : (a + b) + c = a + (b + c) := F.add_assoc a b c
theorem f_add_comm (a b : R) : a + b = b + a := F.add_comm a b
theorem f_zero_add (a : R) : 0 + a = a := F.zero_add a
theorem f_add_left_neg (a : R) : -a + a = 0 := F.add_left_neg a
theorem f_mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := F.mul_assoc a b c
theorem f_mul_comm (a b : R) : a * b = b * a := F.mul_comm a b
theorem f_one_mul (a : R) : 1 * a = a := F.one_mul a
theorem f_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := F.left_distrib a b c
theorem f_zero_ne_one : (0 : R) ≠ 1 := F.zero_ne_one
theorem f_mul_inv_cancel {a : R} (h : a ≠ 0) : a * F.inv a = 1 := F.mul_inv_cancel a h
theorem f_le_refl (a : R) : a ≤ a := F.le_refl a
theorem f_le_trans {a b c : R} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := F.le_trans a b c h1 h2
theorem f_le_antisymm {a b : R} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := F.le_antisymm a b h1 h2
theorem f_le_total (a b : R) : a ≤ b ∨ b ≤ a := F.le_total a b
theorem f_lt_iff (a b : R) : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := F.lt_iff_le_not_le a b
theorem f_add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := F.add_le_add_left a b c h
theorem f_mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := F.mul_nonneg a b ha hb
theorem f_nat_archimedean (x : R) : ∃ n : Nat, x < ofNatR n := by
  obtain ⟨n, hn⟩ := F.nat_archimedean x
  have heq : ∀ k : Nat, (Nat.rec F.zero (fun _ acc => F.add acc F.one) k : R) = ofNatR k := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => exact congrArg (fun z => z + 1) ih
  rw [heq n] at hn
  exact ⟨n, hn⟩

theorem add_zero (a : R) : a + 0 = a := by rw [f_add_comm]; exact f_zero_add a
theorem add_right_neg (a : R) : a + (-a) = 0 := by rw [f_add_comm]; exact f_add_left_neg a
theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem div_eq_mul_inv (a b : R) : a / b = a * F.inv b := rfl
theorem mul_one (a : R) : a * 1 = a := by rw [f_mul_comm]; exact f_one_mul a
theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [f_mul_comm, f_left_distrib, f_mul_comm c a, f_mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 : (-c) + (c + a) = (-c) + (c + b) := congrArg (fun x => (-c) + x) h
  rw [← f_add_assoc, ← f_add_assoc, f_add_left_neg, f_zero_add, f_zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [f_add_comm a c, f_add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by rw [← f_left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by rw [f_mul_comm]; exact mul_zero a

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply add_left_cancel (c := a)
  rw [add_right_neg, h]

theorem neg_zero : -(0 : R) = 0 := neg_eq_of_add_eq_zero (add_zero 0)
theorem neg_neg (a : R) : -(-a) = a := neg_eq_of_add_eq_zero (f_add_left_neg a)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [f_add_assoc, ← f_add_assoc b (-a), f_add_comm b (-a), f_add_assoc (-a) b, ← f_add_assoc]
    _ = 0 + 0 := by rw [add_right_neg, add_right_neg]
    _ = 0 := add_zero 0

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← f_left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [f_mul_comm, mul_neg, f_mul_comm]

theorem sub_self (a : R) : a - a = 0 := add_right_neg a
theorem sub_zero (a : R) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : R) : 0 - a = -a := f_zero_add (-a)

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, f_left_distrib, mul_neg]; rfl

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul]; rfl

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, f_add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, f_add_assoc, f_add_left_neg, add_zero]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, f_add_comm]; rfl

theorem inv_mul_cancel {a : R} (h : a ≠ 0) : F.inv a * a = 1 := by
  rw [f_mul_comm]; exact f_mul_inv_cancel h

theorem div_mul_cancel {a b : R} (h : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, f_mul_assoc, inv_mul_cancel h, mul_one]

theorem mul_div_assoc (a b c : R) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, f_mul_assoc]

theorem mul_div_cancel_left {a b : R} (h : a ≠ 0) : a * (b / a) = b := by
  rw [f_mul_comm a (b / a), div_mul_cancel h]

theorem div_self {a : R} (h : a ≠ 0) : a / a = 1 := f_mul_inv_cancel h
theorem div_one (a : R) : a / 1 = a := by
  have h1 : (1 : R) ≠ 0 := f_zero_ne_one.symm
  have := div_mul_cancel (a := a) h1
  rw [mul_one] at this; exact this

theorem add_div (a b c : R) : (a + b) / c = a / c + b / c := right_distrib a b (F.inv c)
theorem sub_div (a b c : R) : (a - b) / c = a / c - b / c := sub_mul a b (F.inv c)
theorem zero_div (a : R) : (0 : R) / a = 0 := zero_mul (F.inv a)

theorem mul_right_cancel {a b c : R} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a * c) * F.inv c = (b * c) * F.inv c := congrArg (· * F.inv c) h
  rw [f_mul_assoc, f_mul_assoc, f_mul_inv_cancel hc, mul_one, mul_one] at h1
  exact h1

theorem mul_ne_zero {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro hab
  have h1 : (a * b) * F.inv b = 0 * F.inv b := congrArg (· * F.inv b) hab
  rw [f_mul_assoc, f_mul_inv_cancel hb, mul_one, zero_mul] at h1
  exact ha h1

theorem div_mul_div (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  apply mul_right_cancel (mul_ne_zero hb hd)
  rw [div_mul_cancel (mul_ne_zero hb hd)]
  calc ((a / b) * (c / d)) * (b * d)
      = ((a / b) * b) * ((c / d) * d) := by
          rw [f_mul_assoc, ← f_mul_assoc (c / d) b d, f_mul_comm (c / d) b,
              f_mul_assoc b (c / d) d, ← f_mul_assoc]
    _ = a * c := by rw [div_mul_cancel hb, div_mul_cancel hd]

theorem mul_div_mul_left (a b c : R) (ha : a ≠ 0) (hc : c ≠ 0) :
    (a * b) / (a * c) = b / c := by
  apply mul_right_cancel (mul_ne_zero ha hc)
  rw [div_mul_cancel (mul_ne_zero ha hc)]
  rw [f_mul_comm a c, ← f_mul_assoc, div_mul_cancel hc, f_mul_comm]

theorem div_div (a b c : R) (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c) := by
  apply mul_right_cancel (mul_ne_zero hb hc)
  rw [div_mul_cancel (mul_ne_zero hb hc), f_mul_comm b c, ← f_mul_assoc,
      div_mul_cancel hc, div_mul_cancel hb]

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := ((f_lt_iff a b).mp h).1
theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) := ((f_lt_iff a b).mp h).2
theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro heq; subst heq; exact not_le_of_lt h (f_le_refl a)
theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b := (ne_of_lt h).symm

theorem lt_of_le_of_ne {a b : R} (hle : a ≤ b) (hne : a ≠ b) : a < b := by
  rw [f_lt_iff]; exact ⟨hle, fun hba => hne (f_le_antisymm hle hba)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [f_lt_iff]
  exact ⟨f_le_trans (le_of_lt h1) h2, fun hca => not_le_of_lt h1 (f_le_trans h2 hca)⟩

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [f_lt_iff]
  exact ⟨f_le_trans h1 (le_of_lt h2), fun hca => not_le_of_lt h2 (f_le_trans hca h1)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [f_add_comm a c, f_add_comm b c]; exact f_add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  f_le_trans (add_le_add_right h1 c) (f_add_le_add_left h2 b)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  apply lt_of_le_of_ne (f_add_le_add_left (le_of_lt h) c)
  intro heq; exact ne_of_lt h (add_left_cancel heq)

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [f_add_comm a c, f_add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb; rw [add_zero] at h; exact h

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h := lt_of_lt_of_le (add_lt_add_right ha 0) (f_add_le_add_left hb a)
  rw [f_zero_add] at h; exact h

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [f_add_comm]; exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem sub_nonneg {a b : R} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h; have h1 := add_le_add_right h b; rw [f_zero_add, sub_add_cancel] at h1; exact h1
  · intro h; have h1 := add_le_add_right h (-b); rw [add_right_neg] at h1; exact h1

theorem sub_pos {a b : R} : 0 < a - b ↔ b < a := by
  constructor
  · intro h; have h1 := add_lt_add_right h b; rw [f_zero_add, sub_add_cancel] at h1; exact h1
  · intro h; have h1 := add_lt_add_right h (-b); rw [add_right_neg] at h1; exact h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (f_add_le_add_left h (-a)) (-b)
  rw [f_add_left_neg, f_zero_add, f_add_assoc, add_right_neg, add_zero] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  have h1 := neg_le_neg h; rw [neg_zero] at h1; exact h1

theorem neg_nonpos_of_nonneg {a : R} (h : 0 ≤ a) : -a ≤ 0 := by
  have h1 := neg_le_neg h; rw [neg_zero] at h1; exact h1

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases f_le_total 0 a with h | h
  · exact f_mul_nonneg h h
  · have h' := neg_nonneg_of_nonpos h
    have h2 := f_mul_nonneg h' h'
    rw [neg_mul, mul_neg, neg_neg] at h2; exact h2

theorem zero_lt_one : (0 : R) < 1 := by
  have hle : (0 : R) ≤ 1 := by have h := sq_nonneg (1 : R); rw [mul_one] at h; exact h
  exact lt_of_le_of_ne hle f_zero_ne_one

theorem zero_le_one : (0 : R) ≤ 1 := le_of_lt zero_lt_one

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp; rw [← mul_sub]; exact f_mul_nonneg hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  f_le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  lt_of_le_of_ne (f_mul_nonneg (le_of_lt ha) (le_of_lt hb))
    (mul_ne_zero (ne_of_gt ha) (ne_of_gt hb)).symm

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp; rw [← mul_sub]; exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [f_mul_comm a c, f_mul_comm b c]; exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : R} (ha : 0 < a) : 0 < F.inv a := by
  rcases f_le_total (F.inv a) 0 with h | h
  · exfalso
    have h1 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    rw [f_mul_inv_cancel (ne_of_gt ha), mul_zero] at h1
    exact not_le_of_lt zero_lt_one h1
  · apply lt_of_le_of_ne h
    intro h0
    have h1 := f_mul_inv_cancel (ne_of_gt ha)
    rw [← h0, mul_zero] at h1
    exact f_zero_ne_one h1

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)
theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b :=
  f_mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem le_div_iff {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h; have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h; have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [f_mul_assoc, f_mul_inv_cancel (ne_of_gt hc), mul_one] at h1; exact h1

theorem div_le_iff {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h; have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h; have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [f_mul_assoc, f_mul_inv_cancel (ne_of_gt hc), mul_one] at h1; exact h1

theorem div_lt_iff {a b c : R} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h; have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (ne_of_gt hc)] at h1; exact h1
  · intro h; have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [f_mul_assoc, f_mul_inv_cancel (ne_of_gt hc), mul_one] at h1; exact h1

theorem div_le_div_of_nonneg_left {a b c : R} (ha : 0 ≤ a) (hb : 0 < b) (hbc : b ≤ c) :
    a / c ≤ a / b := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  rw [div_le_iff hc]
  have h1 : a ≤ a * (c / b) := by
    have hcb : 1 ≤ c / b := (le_div_iff hb).mpr (by rw [f_one_mul]; exact hbc)
    have := mul_le_mul_of_nonneg_left hcb ha
    rw [mul_one] at this; exact this
  have h2 : a * (c / b) = a / b * c := by
    rw [mul_div_assoc, f_mul_comm a c, ← mul_div_assoc, f_mul_comm c (a / b)]
  rw [← h2]; exact h1

theorem ofNatR_nonneg (n : Nat) : (0 : R) ≤ ofNatR n := by
  induction n with
  | zero => exact f_le_refl 0
  | succ k ih => exact add_nonneg ih zero_le_one

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatR n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => exact add_pos_of_nonneg_of_pos (ofNatR_nonneg k) zero_lt_one

theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m + ofNatR n := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih => rw [Nat.add_succ, ofNatR_succ, ih, ofNatR_succ, f_add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m * ofNatR n := by
  induction n with
  | zero => simp [mul_zero]
  | succ k ih => rw [Nat.mul_succ, ofNatR_add, ih, ofNatR_succ, f_left_distrib, mul_one]

theorem ofNatR_le_ofNatR {m n : Nat} (h : m ≤ n) : ofNatR (R := R) m ≤ ofNatR n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNatR_add]
  have h1 := f_add_le_add_left (ofNatR_nonneg (R := R) k) (ofNatR m)
  rw [add_zero] at h1; exact h1

theorem archimedean_eps {A B : R} (_hB : 0 ≤ B)
    (h : ∀ n : Nat, 0 < n → A ≤ B / ofNatR n) : A ≤ 0 := by
  rcases f_le_total A 0 with hle | hge
  · exact hle
  · by_cases h0 : A = 0
    · rw [h0]; exact f_le_refl 0
    · exfalso
      have hA : 0 < A := lt_of_le_of_ne hge (Ne.symm h0)
      obtain ⟨n, hn⟩ := f_nat_archimedean (B / A)
      have hn1 : B / A < ofNatR (n + 1) := by
        apply lt_trans hn
        have h1 := add_lt_add_left zero_lt_one (ofNatR (R := R) n)
        rw [add_zero] at h1; exact h1
      have hnpos : (0 : R) < ofNatR (n + 1) := ofNatR_pos (Nat.succ_pos n)
      have hAB := h (n + 1) (Nat.succ_pos n)
      have hmul := (le_div_iff hnpos).mp hAB
      have hlt := (div_lt_iff hA).mp hn1
      rw [f_mul_comm (ofNatR (n + 1)) A] at hlt
      exact not_le_of_lt hlt hmul

theorem two_pos : (0 : R) < ofNatR 2 := ofNatR_pos (by decide)
theorem two_ne_zero : (ofNatR 2 : R) ≠ 0 := ne_of_gt two_pos
theorem two_eq_one_add_one : (ofNatR 2 : R) = 1 + 1 := by simp [f_zero_add]
theorem half_pos : (0 : R) < 1 / ofNatR 2 := div_pos zero_lt_one two_pos
theorem one_sub_half : (1 : R) - 1 / ofNatR 2 = 1 / ofNatR 2 := by
  apply mul_right_cancel two_ne_zero
  rw [sub_mul, f_one_mul, div_mul_cancel two_ne_zero, two_eq_one_add_one, add_sub_cancel]

/-! ### Finite Sums `sumR` -/

def sumR (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => sumR f n + f n

@[simp] theorem sumR_zero (f : Nat → R) : sumR f 0 = 0 := rfl
@[simp] theorem sumR_succ (f : Nat → R) (n : Nat) : sumR f (n + 1) = sumR f n + f n := rfl

theorem sumR_add (f g : Nat → R) (n : Nat) :
    sumR (fun i => f i + g i) n = sumR f n + sumR g n := by
  induction n with
  | zero => simp [add_zero]
  | succ k ih =>
    simp only [sumR_succ, ih]
    rw [f_add_assoc, ← f_add_assoc (sumR g k) (f k), f_add_comm (sumR g k) (f k),
        f_add_assoc (f k) (sumR g k), ← f_add_assoc]

theorem sumR_mul_left (c : R) (f : Nat → R) (n : Nat) :
    sumR (fun i => c * f i) n = c * sumR f n := by
  induction n with
  | zero => simp [mul_zero]
  | succ k ih => simp only [sumR_succ, ih, f_left_distrib]

theorem sumR_mul_right (f : Nat → R) (c : R) (n : Nat) :
    sumR (fun i => f i * c) n = sumR f n * c := by
  induction n with
  | zero => simp [zero_mul]
  | succ k ih => simp only [sumR_succ, ih, right_distrib]

theorem sumR_const (c : R) (n : Nat) : sumR (fun _ => c) n = ofNatR n * c := by
  induction n with
  | zero => simp [zero_mul]
  | succ k ih => simp only [sumR_succ, ih, ofNatR_succ, right_distrib, f_one_mul]

theorem sumR_le_sumR {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i ≤ g i) :
    sumR f n ≤ sumR g n := by
  induction n with
  | zero => exact f_le_refl 0
  | succ k ih =>
    exact add_le_add (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h k (Nat.lt_succ_self k))

theorem sumR_nonneg {f : Nat → R} {n : Nat} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumR f n := by
  have h0 : sumR (fun _ => (0 : R)) n = 0 := by rw [sumR_const, mul_zero]
  rw [← h0]; exact sumR_le_sumR h

theorem sumR_split (f : Nat → R) (a b : Nat) :
    sumR f (a + b) = sumR f a + sumR (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [add_zero]
  | succ k ih => rw [Nat.add_succ, sumR_succ, ih, sumR_succ, f_add_assoc]

theorem sumR_mono {f : Nat → R} {a b : Nat} (hab : a ≤ b) (hf : ∀ i, 0 ≤ f i) :
    sumR f a ≤ sumR f b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [sumR_split]
  have h1 := f_add_le_add_left (sumR_nonneg (f := fun i => f (a + i)) (n := k) (fun i _ => hf _)) (sumR f a)
  rw [add_zero] at h1; exact h1

theorem sumR_ge_tail {f : Nat → R} {a b : Nat} (hab : a ≤ b) (hf : ∀ i, 0 ≤ f i) :
    sumR (fun i => f (a + i)) (b - a) ≤ sumR f b := by
  have heq : a + (b - a) = b := Nat.add_sub_of_le hab
  conv => rhs; rw [← heq, sumR_split]
  have h1 := add_le_add_right (sumR_nonneg (f := f) (n := a) (fun i _ => hf i))
    (sumR (fun i => f (a + i)) (b - a))
  rw [f_zero_add] at h1; exact h1

theorem sumR_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sumR f n = sumR g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sumR_succ, sumR_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

/-! ### Cauchy-Schwarz for Reciprocal Sums & Harmonic Divergence -/

theorem am_gm_reciprocal {x y : R} (hx : 0 < x) (hy : 0 < y) :
    (1 + 1 : R) ≤ x / y + y / x := by
  have hsq : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hxy : 0 < x * y := mul_pos hx hy
  have h1 : 0 ≤ ((x - y) * (x - y)) / (x * y) := div_nonneg hsq hxy
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hy0 : y ≠ 0 := ne_of_gt hy
  have hxy0 : x * y ≠ 0 := ne_of_gt hxy
  have hident : ((x - y) * (x - y)) / (x * y) = (x / y + y / x) - (1 + 1) := by
    apply mul_right_cancel hxy0
    rw [div_mul_cancel hxy0]
    have hrhs : (x / y + y / x - (1 + 1)) * (x * y) = x * x + y * y - (x * y + x * y) := by
      rw [sub_mul, right_distrib, right_distrib, f_one_mul]
      have t1 : x / y * (x * y) = x * x := by
        rw [f_mul_comm x y, ← f_mul_assoc, div_mul_cancel hy0]
      have t2 : y / x * (x * y) = y * y := by
        rw [← f_mul_assoc, div_mul_cancel hx0]
      rw [t1, t2]
    rw [hrhs, sub_mul, mul_sub, mul_sub, f_mul_comm y x]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    rw [f_add_assoc, ← f_add_assoc (-(x * y)) (-(x * y)) (y * y),
        f_add_comm (-(x * y) + -(x * y)) (y * y), ← f_add_assoc, f_add_assoc (x * x)]
  rw [hident] at h1
  exact sub_nonneg.mp h1

theorem cauchy_schwarz_reciprocal {f : Nat → R} {n : Nat} (hf : ∀ i, i < n → 0 < f i) :
    ofNatR n * ofNatR n ≤ sumR f n * sumR (fun i => 1 / f i) n := by
  induction n with
  | zero => simp [zero_mul]; exact f_le_refl 0
  | succ k ih =>
    have hfk : ∀ i, i < k → 0 < f i := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have ha : 0 < f k := hf k (Nat.lt_succ_self k)
    have ha0 : f k ≠ 0 := ne_of_gt ha
    have hih := ih hfk
    rw [ofNatR_succ, sumR_succ, sumR_succ]
    have hexp : (sumR f k + f k) * (sumR (fun i => 1 / f i) k + 1 / f k)
        = sumR f k * sumR (fun i => 1 / f i) k + (sumR f k * (1 / f k) + f k * sumR (fun i => 1 / f i) k) + 1 := by
      rw [right_distrib, f_left_distrib, f_left_distrib, mul_div_cancel_left ha0]
      rw [f_add_assoc (sumR f k * sumR (fun i => 1 / f i) k),
          ← f_add_assoc (sumR f k * (1 / f k)) (f k * sumR (fun i => 1 / f i) k) 1,
          ← f_add_assoc]
    have hcross : ofNatR k * (1 + 1) ≤ sumR f k * (1 / f k) + f k * sumR (fun i => 1 / f i) k := by
      have h1 : sumR f k * (1 / f k) = sumR (fun i => f i / f k) k := by
        rw [← sumR_mul_right]; apply sumR_congr; intro i _
        rw [mul_div_assoc, mul_one]
      have h2 : f k * sumR (fun i => 1 / f i) k = sumR (fun i => f k / f i) k := by
        rw [← sumR_mul_left]; apply sumR_congr; intro i _
        rw [mul_div_assoc, mul_one]
      rw [h1, h2, ← sumR_add, ← sumR_const]
      exact sumR_le_sumR (fun i hi => am_gm_reciprocal (hfk i hi) ha)
    have hlhs : (ofNatR (R := R) k + 1) * (ofNatR (R := R) k + 1)
        = ofNatR (R := R) k * ofNatR (R := R) k + ofNatR (R := R) k * (1 + 1) + 1 := by
      rw [right_distrib, f_left_distrib, f_left_distrib, f_left_distrib (ofNatR (R := R) k) 1 1]
      simp only [mul_one, f_one_mul]
      rw [f_add_assoc (ofNatR (R := R) k * ofNatR (R := R) k),
          ← f_add_assoc (ofNatR (R := R) k) (ofNatR (R := R) k) 1,
          ← f_add_assoc]
    rw [hexp, hlhs]
    exact add_le_add (add_le_add hih hcross) (f_le_refl 1)

theorem harmonic_dyadic_lower_bound (K : Nat) :
    (1 : R) + ofNatR (R := R) K / ofNatR 2 ≤ sumR (fun m => (1 : R) / ofNatR (m + 1)) (2 ^ K) := by
  induction K with
  | zero =>
    simp [Nat.pow_zero, zero_div, add_zero, f_zero_add, div_one]
    exact f_le_refl 1
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
    rw [hpow, sumR_split]
    have htail : (1 : R) / ofNatR 2 ≤ sumR (fun i => (1 : R) / ofNatR (2 ^ k + i + 1)) (2 ^ k) := by
      have hconst : sumR (fun _ => (1 : R) / ofNatR (2 ^ (k + 1))) (2 ^ k) = 1 / ofNatR 2 := by
        rw [sumR_const, mul_div_assoc, mul_one]
        have h2k : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have h2k0 : (ofNatR (2 ^ k) : R) ≠ 0 := ne_of_gt (ofNatR_pos h2k)
        have hpow2 : ofNatR (R := R) (2 ^ (k + 1)) = ofNatR (2 ^ k) * ofNatR 2 := by
          rw [← ofNatR_mul, Nat.pow_succ]
        rw [hpow2, show (ofNatR (R := R) (2 ^ k)) / (ofNatR (2 ^ k) * ofNatR 2) =
            (ofNatR (2 ^ k) * 1) / (ofNatR (2 ^ k) * ofNatR 2) by rw [mul_one]]
        exact mul_div_mul_left (ofNatR (2 ^ k)) 1 (ofNatR 2) h2k0 two_ne_zero
      rw [← hconst]
      apply sumR_le_sumR
      intro i hi
      apply div_le_div_of_nonneg_left zero_le_one (ofNatR_pos (by omega))
      exact ofNatR_le_ofNatR (by omega)
    have hrhs : (1 : R) + ofNatR (R := R) (k + 1) / ofNatR 2 = (1 + ofNatR (R := R) k / ofNatR 2) + 1 / ofNatR 2 := by
      rw [ofNatR_succ, add_div, f_add_assoc]
    rw [hrhs]
    exact add_le_add ih htail

/-! ## Section 2: Exact 2-Agent Synchronous Oblivious Markov Chain -/

structure Strategy (R : Type) [ArchField R] where
  a : Nat → R
  a0 : a 0 = 1 / ofNatR 2
  a_nonneg : ∀ i, 0 ≤ a i
  a_le_one : ∀ i, a i ≤ 1

def bProb (S : Strategy R) (x : Int) : R :=
  if 0 ≤ x then S.a x.natAbs else 1 - S.a x.natAbs

theorem bProb_nonneg (S : Strategy R) (x : Int) : 0 ≤ bProb S x := by
  unfold bProb; split
  · exact S.a_nonneg _
  · exact sub_nonneg.mpr (S.a_le_one _)

theorem bProb_le_one (S : Strategy R) (x : Int) : bProb S x ≤ 1 := by
  unfold bProb; split
  · exact S.a_le_one _
  · have h := f_add_le_add_left (neg_nonpos_of_nonneg (S.a_nonneg x.natAbs)) (1 : R)
    rw [add_zero] at h; exact h

theorem bProb_zero (S : Strategy R) : bProb S 0 = 1 / ofNatR 2 := by
  simp [bProb, S.a0]

theorem bProb_pos_int (S : Strategy R) (k : Nat) : bProb S (k : Int) = S.a k := by
  simp [bProb]

theorem bProb_neg_int (S : Strategy R) {k : Nat} (hk : 0 < k) :
    bProb S (-(k : Int)) = 1 - S.a k := by
  have hneg : ¬ (0 ≤ -(k : Int)) := by omega
  have habs : (-(k : Int)).natAbs = k := by omega
  unfold bProb; simp only [hneg, ↓reduceIte, habs]

theorem bProb_neg_symm (S : Strategy R) {x : Int} (hx : x ≠ 0) :
    bProb S (-x) = 1 - bProb S x := by
  unfold bProb
  by_cases h : 0 ≤ x
  · have h' : ¬ (0 ≤ -x) := by omega
    have ha : (-x).natAbs = x.natAbs := Int.natAbs_neg x
    simp only [h, h', ↓reduceIte, ha]
  · have h' : 0 ≤ -x := by omega
    have ha : (-x).natAbs = x.natAbs := Int.natAbs_neg x
    simp only [h, h', ↓reduceIte, ha]
    rw [sub_eq_add_neg, neg_sub, f_add_comm, sub_add_cancel]

def P1 (S : Strategy R) (f : Int → R) (x : Int) : R :=
  bProb S x * f (x + 1) + (1 - bProb S x) * f (x - 1)

def L1 (S : Strategy R) (f : Int → R) (x : Int) : R :=
  P1 S f x - f x

theorem L1_eq (S : Strategy R) (f : Int → R) (x : Int) :
    L1 S f x = bProb S x * (f (x + 1) - f x) + (1 - bProb S x) * (f (x - 1) - f x) := by
  unfold L1 P1
  rw [mul_sub, mul_sub]
  simp only [sub_eq_add_neg]
  have h1 : -(bProb S x * f x) + -((1 - bProb S x) * f x) = -f x := by
    rw [← neg_add, ← right_distrib, f_add_comm (bProb S x), sub_add_cancel, f_one_mul]
  calc bProb S x * f (x + 1) + (1 - bProb S x) * f (x - 1) + -f x
      = bProb S x * f (x + 1) + (1 - bProb S x) * f (x - 1)
        + (-(bProb S x * f x) + -((1 - bProb S x) * f x)) := by rw [h1]
    _ = (bProb S x * f (x + 1) + -(bProb S x * f x))
        + ((1 - bProb S x) * f (x - 1) + -((1 - bProb S x) * f x)) := by
          rw [f_add_assoc, ← f_add_assoc ((1 - bProb S x) * f (x - 1)),
              f_add_comm ((1 - bProb S x) * f (x - 1)) (-(bProb S x * f x)),
              f_add_assoc (-(bProb S x * f x)), ← f_add_assoc]

def Pd (S : Strategy R) (d : Nat) (F : Int → Int → R) (x y : Int) : R :=
  if x - y ≥ (2 * d : Int) then F x y
  else
    bProb S x * bProb S y * F (x + 1) (y + 1) +
    bProb S x * (1 - bProb S y) * F (x + 1) (y - 1) +
    (1 - bProb S x) * bProb S y * F (x - 1) (y + 1) +
    (1 - bProb S x) * (1 - bProb S y) * F (x - 1) (y - 1)

theorem weights_sum_one (p q : R) :
    p * q + p * (1 - q) + (1 - p) * q + (1 - p) * (1 - q) = 1 := by
  rw [← f_left_distrib p q (1 - q), f_add_comm q (1 - q), sub_add_cancel, mul_one]
  rw [f_add_assoc, ← f_left_distrib (1 - p) q (1 - q), f_add_comm q (1 - q), sub_add_cancel, mul_one]
  rw [f_add_comm, sub_add_cancel]

theorem Pd_const (S : Strategy R) (d : Nat) (c : R) (x y : Int) :
    Pd S d (fun _ _ => c) x y = c := by
  unfold Pd; split
  · rfl
  · rw [← right_distrib, ← right_distrib, ← right_distrib, weights_sum_one, f_one_mul]

theorem Pd_add (S : Strategy R) (d : Nat) (F G : Int → Int → R) (x y : Int) :
    Pd S d (fun u v => F u v + G u v) x y = Pd S d F x y + Pd S d G x y := by
  unfold Pd; split
  · rfl
  · simp only [f_left_distrib]
    have r4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : R,
        ((a1 + b1) + (a2 + b2)) + (a3 + b3) + (a4 + b4)
        = ((a1 + a2) + a3 + a4) + ((b1 + b2) + b3 + b4) := by
      intro a1 a2 a3 a4 b1 b2 b3 b4
      have r2 : ∀ u v w z : R, (u + v) + (w + z) = (u + w) + (v + z) := by
        intro u v w z
        rw [f_add_assoc, ← f_add_assoc v w z, f_add_comm v w, f_add_assoc w v z, ← f_add_assoc]
      rw [r2 a1 b1 a2 b2, r2 (a1 + a2) (b1 + b2) a3 b3, r2 ((a1 + a2) + a3) ((b1 + b2) + b3) a4 b4]
    exact r4 _ _ _ _ _ _ _ _

theorem Pd_scale (S : Strategy R) (d : Nat) (c : R) (F : Int → Int → R) (x y : Int) :
    Pd S d (fun u v => c * F u v) x y = c * Pd S d F x y := by
  unfold Pd; split
  · rfl
  · simp only [f_left_distrib]
    have s : ∀ w z : R, w * (c * z) = c * (w * z) := by
      intro w z; rw [← f_mul_assoc, f_mul_comm w c, f_mul_assoc]
    rw [s, s, s, s]

theorem Pd_mono (S : Strategy R) (d : Nat) {F G : Int → Int → R}
    (h : ∀ u v, F u v ≤ G u v) (x y : Int) : Pd S d F x y ≤ Pd S d G x y := by
  unfold Pd; split
  · exact h x y
  · have hpx : 0 ≤ bProb S x := bProb_nonneg S x
    have hqx : 0 ≤ 1 - bProb S x := sub_nonneg.mpr (bProb_le_one S x)
    have hpy : 0 ≤ bProb S y := bProb_nonneg S y
    have hqy : 0 ≤ 1 - bProb S y := sub_nonneg.mpr (bProb_le_one S y)
    exact add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (h _ _) (f_mul_nonneg hpx hpy))
      (mul_le_mul_of_nonneg_left (h _ _) (f_mul_nonneg hpx hqy)))
      (mul_le_mul_of_nonneg_left (h _ _) (f_mul_nonneg hqx hpy)))
      (mul_le_mul_of_nonneg_left (h _ _) (f_mul_nonneg hqx hqy))

theorem Pd_fst (S : Strategy R) (d : Nat) (f : Int → R) {x y : Int}
    (h : ¬ (x - y ≥ (2 * d : Int))) :
    Pd S d (fun u _ => f u) x y = P1 S f x := by
  unfold Pd P1; simp only [h, ↓reduceIte]
  have h1 : bProb S x * bProb S y * f (x + 1) + bProb S x * (1 - bProb S y) * f (x + 1)
      = bProb S x * f (x + 1) := by
    rw [← right_distrib, ← f_left_distrib, f_add_comm (bProb S y), sub_add_cancel, mul_one]
  have h2 : (1 - bProb S x) * bProb S y * f (x - 1) + (1 - bProb S x) * (1 - bProb S y) * f (x - 1)
      = (1 - bProb S x) * f (x - 1) := by
    rw [← right_distrib, ← f_left_distrib, f_add_comm (bProb S y), sub_add_cancel, mul_one]
  rw [h1, f_add_assoc, h2]

theorem Pd_snd (S : Strategy R) (d : Nat) (g : Int → R) {x y : Int}
    (h : ¬ (x - y ≥ (2 * d : Int))) :
    Pd S d (fun _ v => g v) x y = P1 S g y := by
  unfold Pd P1; simp only [h, ↓reduceIte]
  have h1 : bProb S x * bProb S y * g (y + 1) + (1 - bProb S x) * bProb S y * g (y + 1)
      = bProb S y * g (y + 1) := by
    rw [← right_distrib, ← right_distrib, f_add_comm (bProb S x), sub_add_cancel, f_one_mul]
  have h2 : bProb S x * (1 - bProb S y) * g (y - 1) + (1 - bProb S x) * (1 - bProb S y) * g (y - 1)
      = (1 - bProb S y) * g (y - 1) := by
    rw [← right_distrib, ← right_distrib, f_add_comm (bProb S x), sub_add_cancel, f_one_mul]
  calc bProb S x * bProb S y * g (y + 1) + bProb S x * (1 - bProb S y) * g (y - 1)
       + (1 - bProb S x) * bProb S y * g (y + 1) + (1 - bProb S x) * (1 - bProb S y) * g (y - 1)
      = (bProb S x * bProb S y * g (y + 1) + (1 - bProb S x) * bProb S y * g (y + 1))
        + (bProb S x * (1 - bProb S y) * g (y - 1) + (1 - bProb S x) * (1 - bProb S y) * g (y - 1)) := by
          rw [f_add_assoc (bProb S x * bProb S y * g (y + 1) + bProb S x * (1 - bProb S y) * g (y - 1)),
              f_add_assoc (bProb S x * bProb S y * g (y + 1)),
              ← f_add_assoc (bProb S x * (1 - bProb S y) * g (y - 1)),
              f_add_comm (bProb S x * (1 - bProb S y) * g (y - 1)),
              f_add_assoc ((1 - bProb S x) * bProb S y * g (y + 1)),
              ← f_add_assoc]
    _ = bProb S y * g (y + 1) + (1 - bProb S y) * g (y - 1) := by rw [h1, h2]

theorem Pd_sep_drift (S : Strategy R) (d : Nat) (f g : Int → R) (c : R) {x y : Int}
    (h : ¬ (x - y ≥ (2 * d : Int))) :
    Pd S d (fun u v => f u + g v + c) x y - (f x + g y + c) = L1 S f x + L1 S g y := by
  rw [Pd_add, Pd_add, Pd_fst S d f h, Pd_snd S d g h, Pd_const]
  unfold L1
  simp only [sub_eq_add_neg, neg_add]
  have rearr : ∀ a b e p q : R,
      ((p + q) + c) + ((-a + -b) + -c) = (p + -a) + (q + -b) := by
    intro a b e p q
    rw [f_add_assoc (p + q) c, f_add_comm c ((-a + -b) + -c), f_add_assoc (-a + -b) (-c) c,
        f_add_left_neg, add_zero]
    rw [f_add_assoc, ← f_add_assoc q (-a) (-b), f_add_comm q (-a), f_add_assoc (-a) q (-b),
        ← f_add_assoc]
  exact rearr (f x) (g y) c (P1 S f x) (P1 S g y)

def Q (S : Strategy R) (d : Nat) : Nat → (Int → Int → R) → Int → Int → R
  | 0, F, x, y => F x y
  | T + 1, F, x, y => Pd S d (Q S d T F) x y

theorem Q_mono (S : Strategy R) (d T : Nat) {F G : Int → Int → R}
    (h : ∀ u v, F u v ≤ G u v) (x y : Int) : Q S d T F x y ≤ Q S d T G x y := by
  induction T generalizing x y with
  | zero => exact h x y
  | succ k ih => exact Pd_mono S d ih x y

theorem Q_add (S : Strategy R) (d T : Nat) (F G : Int → Int → R) (x y : Int) :
    Q S d T (fun u v => F u v + G u v) x y = Q S d T F x y + Q S d T G x y := by
  induction T generalizing x y with
  | zero => rfl
  | succ k ih =>
    have hfun : Q S d k (fun u v => F u v + G u v) = fun u v => Q S d k F u v + Q S d k G u v := by
      funext u v; exact ih u v
    show Pd S d (Q S d k (fun u v => F u v + G u v)) x y = _
    rw [hfun, Pd_add]; rfl

theorem Q_scale (S : Strategy R) (d T : Nat) (c : R) (F : Int → Int → R) (x y : Int) :
    Q S d T (fun u v => c * F u v) x y = c * Q S d T F x y := by
  induction T generalizing x y with
  | zero => rfl
  | succ k ih =>
    have hfun : Q S d k (fun u v => c * F u v) = fun u v => c * Q S d k F u v := by
      funext u v; exact ih u v
    show Pd S d (Q S d k (fun u v => c * F u v)) x y = _
    rw [hfun, Pd_scale]; rfl

theorem Q_const (S : Strategy R) (d T : Nat) (c : R) (x y : Int) :
    Q S d T (fun _ _ => c) x y = c := by
  induction T generalizing x y with
  | zero => rfl
  | succ k ih =>
    have hfun : Q S d k (fun _ _ => c) = fun _ _ => c := by funext u v; exact ih u v
    show Pd S d (Q S d k (fun _ _ => c)) x y = c
    rw [hfun, Pd_const]

theorem Q_succ_right (S : Strategy R) (d T : Nat) (F : Int → Int → R) (x y : Int) :
    Q S d (T + 1) F x y = Q S d T (Pd S d F) x y := by
  induction T generalizing x y with
  | zero => rfl
  | succ k ih =>
    have hfun : Q S d (k + 1) F = Q S d k (Pd S d F) := by funext u v; exact ih u v
    show Pd S d (Q S d (k + 1) F) x y = Pd S d (Q S d k (Pd S d F)) x y
    rw [hfun]

def survInd (d : Nat) (x y : Int) : R :=
  if x - y ≥ (2 * d : Int) then 0 else 1

def Psurv (S : Strategy R) (d T : Nat) (x y : Int) : R :=
  Q S d T (survInd d) x y

def H (S : Strategy R) (d T : Nat) (x y : Int) : R :=
  sumR (fun t => Psurv S d t x y) T

theorem survInd_nonneg (d : Nat) (x y : Int) : (0 : R) ≤ survInd d x y := by
  unfold survInd; split
  · exact f_le_refl 0
  · exact zero_le_one

theorem survInd_le_one (d : Nat) (x y : Int) : survInd (R := R) d x y ≤ 1 := by
  unfold survInd; split
  · exact zero_le_one
  · exact f_le_refl 1

theorem Psurv_nonneg (S : Strategy R) (d T : Nat) (x y : Int) : 0 ≤ Psurv S d T x y := by
  rw [← Q_const S d T 0 x y]
  exact Q_mono S d T (survInd_nonneg d) x y

theorem Psurv_le_one (S : Strategy R) (d T : Nat) (x y : Int) : Psurv S d T x y ≤ 1 := by
  rw [← Q_const S d T 1 x y]
  exact Q_mono S d T (survInd_le_one d) x y

theorem Pd_survInd_le (S : Strategy R) (d : Nat) (x y : Int) :
    Pd S d (survInd d) x y ≤ survInd d x y := by
  by_cases h : x - y ≥ (2 * d : Int)
  · unfold Pd; simp only [h, ↓reduceIte]; exact f_le_refl _
  · have h1 : survInd (R := R) d x y = 1 := by unfold survInd; simp only [h, ↓reduceIte]
    calc Pd S d (survInd d) x y ≤ Pd S d (fun _ _ => 1) x y := Pd_mono S d (survInd_le_one d) x y
      _ = 1 := Pd_const S d 1 x y
      _ = survInd d x y := h1.symm

theorem Psurv_antitone_step (S : Strategy R) (d t : Nat) (x y : Int) :
    Psurv S d (t + 1) x y ≤ Psurv S d t x y := by
  unfold Psurv
  rw [Q_succ_right]
  exact Q_mono S d t (Pd_survInd_le S d) x y

theorem Psurv_antitone (S : Strategy R) (d : Nat) {t1 t2 : Nat} (h : t1 ≤ t2) (x y : Int) :
    Psurv S d t2 x y ≤ Psurv S d t1 x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact f_le_refl _
  | succ m ih => exact f_le_trans (Psurv_antitone_step S d (t1 + m) x y) ih

theorem markov_psurv (S : Strategy R) (d T : Nat) (x y : Int) :
    ofNatR T * Psurv S d T x y ≤ H S d T x y := by
  unfold H
  rw [← sumR_const]
  exact sumR_le_sumR (fun t ht => Psurv_antitone S d (Nat.le_of_lt ht) x y)

theorem H_nonneg (S : Strategy R) (d T : Nat) (x y : Int) : 0 ≤ H S d T x y :=
  sumR_nonneg (fun t _ => Psurv_nonneg S d t x y)

theorem H_succ_eq (S : Strategy R) (d T : Nat) (x y : Int) :
    H S d (T + 1) x y = survInd d x y + Pd S d (H S d T) x y := by
  induction T generalizing x y with
  | zero =>
    unfold H; simp [Psurv, Q, Pd_const, add_zero, f_zero_add]
  | succ k ih =>
    have h1 : H S d (k + 2) x y = H S d (k + 1) x y + Psurv S d (k + 1) x y := rfl
    rw [h1, ih]
    have hfun : H S d (k + 1) = fun u v => H S d k u v + Psurv S d k u v := by
      funext u v; rfl
    rw [hfun, Pd_add, f_add_assoc]; rfl

theorem ost_lower_bound (S : Strategy R) (d : Nat) (F : Int → Int → R) (c B : R)
    (hc : 0 ≤ c) (hB : 0 ≤ B)
    (hdrift : ∀ x y, ¬ (x - y ≥ (2 * d : Int)) → F x y ≤ c + Pd S d F x y)
    (habs : ∀ x y, x - y ≥ (2 * d : Int) → F x y ≤ 0)
    (hbdd : ∀ x y, F x y ≤ B) :
    ∀ T x y, F x y ≤ c * H S d T x y + B * Psurv S d T x y := by
  intro T
  induction T with
  | zero =>
    intro x y
    unfold H Psurv Q; simp only [sumR_zero, mul_zero, f_zero_add]
    unfold survInd; split
    · next h => rw [mul_zero]; exact habs x y h
    · rw [mul_one]; exact hbdd x y
  | succ k ih =>
    intro x y
    by_cases hab : x - y ≥ (2 * d : Int)
    · have h1 := habs x y hab
      have h2 := add_nonneg (f_mul_nonneg hc (H_nonneg S d (k + 1) x y))
        (f_mul_nonneg hB (Psurv_nonneg S d (k + 1) x y))
      exact f_le_trans h1 h2
    · have hstep := hdrift x y hab
      have hmono := Pd_mono S d ih x y
      rw [Pd_add, Pd_scale, Pd_scale] at hmono
      have hcomb := f_le_trans hstep (f_add_le_add_left hmono c)
      rw [H_succ_eq]
      have hs1 : survInd (R := R) d x y = 1 := by unfold survInd; simp [hab]
      rw [hs1, f_left_distrib, mul_one, f_add_assoc]
      exact hcomb

/-! ## Section 3: Complete Boundary Exclusion (`0 < a_i < 1`) -/

theorem zero_action_trap (S : Strategy R) {k d : Nat} (hk : 1 ≤ k) (hz : S.a k = 0) (hdk : k < d) :
    ∀ T x y, -(k : Int) ≤ x → x ≤ (k : Int) → -(k : Int) ≤ y → y ≤ (k : Int) →
      Psurv S d T x y = 1 := by
  intro T
  induction T with
  | zero =>
    intro x y hx1 hx2 hy1 hy2
    unfold Psurv Q survInd
    have hlt : ¬ (x - y ≥ (2 * d : Int)) := by omega
    simp [hlt]
  | succ t ih =>
    intro x y hx1 hx2 hy1 hy2
    show Pd S d (Psurv S d t) x y = 1
    unfold Pd
    have hlt : ¬ (x - y ≥ (2 * d : Int)) := by omega
    simp only [hlt, ↓reduceIte]
    have hstep : ∀ u, -(k : Int) ≤ u → u ≤ (k : Int) →
        ∀ v, -(k : Int) ≤ v → v ≤ (k : Int) →
        (bProb S u * (if u = (k : Int) then 0 else 1) = bProb S u) := by
      intro u _ _ _ _ _; split
      · next heq => subst heq; rw [bProb_pos_int, hz, zero_mul]
      · exact mul_one _
    -- Handle each of the 4 terms cleanly by cases on whether x = ±k, y = ±k
    have hxp : bProb S x * (if x = (k : Int) then 0 else 1) = bProb S x := hstep x hx1 hx2 y hy1 hy2
    have hbxk : x = (k : Int) → bProb S x = 0 := by intro h; subst h; rw [bProb_pos_int, hz]
    have hbxnk : x = -(k : Int) → 1 - bProb S x = 0 := by
      intro h; subst h; rw [bProb_neg_int S (by omega), hz, sub_zero, sub_self]
    have hbyk : y = (k : Int) → bProb S y = 0 := by intro h; subst h; rw [bProb_pos_int, hz]
    have hbynk : y = -(k : Int) → 1 - bProb S y = 0 := by
      intro h; subst h; rw [bProb_neg_int S (by omega), hz, sub_zero, sub_self]
    have ht1 : bProb S x * bProb S y * Psurv S d t (x + 1) (y + 1) = bProb S x * bProb S y := by
      by_cases h1 : x = (k : Int)
      · rw [hbxk h1, zero_mul, zero_mul]
      · by_cases h2 : y = (k : Int)
        · rw [hbyk h2, mul_zero, zero_mul]
        · rw [ih (x + 1) (y + 1) (by omega) (by omega) (by omega) (by omega), mul_one]
    have ht2 : bProb S x * (1 - bProb S y) * Psurv S d t (x + 1) (y - 1) = bProb S x * (1 - bProb S y) := by
      by_cases h1 : x = (k : Int)
      · rw [hbxk h1, zero_mul, zero_mul]
      · by_cases h2 : y = -(k : Int)
        · rw [hbynk h2, mul_zero, zero_mul]
        · rw [ih (x + 1) (y - 1) (by omega) (by omega) (by omega) (by omega), mul_one]
    have ht3 : (1 - bProb S x) * bProb S y * Psurv S d t (x - 1) (y + 1) = (1 - bProb S x) * bProb S y := by
      by_cases h1 : x = -(k : Int)
      · rw [hbxnk h1, zero_mul, zero_mul]
      · by_cases h2 : y = (k : Int)
        · rw [hbyk h2, mul_zero, zero_mul]
        · rw [ih (x - 1) (y + 1) (by omega) (by omega) (by omega) (by omega), mul_one]
    have ht4 : (1 - bProb S x) * (1 - bProb S y) * Psurv S d t (x - 1) (y - 1) = (1 - bProb S x) * (1 - bProb S y) := by
      by_cases h1 : x = -(k : Int)
      · rw [hbxnk h1, zero_mul, zero_mul]
      · by_cases h2 : y = -(k : Int)
        · rw [hbynk h2, mul_zero, zero_mul]
        · rw [ih (x - 1) (y - 1) (by omega) (by omega) (by omega) (by omega), mul_one]
    rw [ht1, ht2, ht3, ht4, weights_sum_one]

theorem one_action_trap_region (S : Strategy R) {k d : Nat} (hk : 1 ≤ k) (h1 : S.a k = 1) (hd : 1 ≤ d) :
    ∀ T x y, x ≤ -(k : Int) → (k : Int) ≤ y → Psurv S d T x y = 1 := by
  intro T
  induction T with
  | zero =>
    intro x y hx hy
    unfold Psurv Q survInd
    have hlt : ¬ (x - y ≥ (2 * d : Int)) := by omega
    simp [hlt]
  | succ t ih =>
    intro x y hx hy
    show Pd S d (Psurv S d t) x y = 1
    unfold Pd
    have hlt : ¬ (x - y ≥ (2 * d : Int)) := by omega
    simp only [hlt, ↓reduceIte]
    have hbxnk : x = -(k : Int) → bProb S x = 0 := by
      intro h; subst h; rw [bProb_neg_int S (by omega), h1, sub_self]
    have hbyk : y = (k : Int) → 1 - bProb S y = 0 := by
      intro h; subst h; rw [bProb_pos_int, h1, sub_self]
    have ht1 : bProb S x * bProb S y * Psurv S d t (x + 1) (y + 1) = bProb S x * bProb S y := by
      by_cases hx0 : x = -(k : Int)
      · rw [hbxnk hx0, zero_mul, zero_mul]
      · rw [ih (x + 1) (y + 1) (by omega) (by omega), mul_one]
    have ht2 : bProb S x * (1 - bProb S y) * Psurv S d t (x + 1) (y - 1) = bProb S x * (1 - bProb S y) := by
      by_cases hx0 : x = -(k : Int)
      · rw [hbxnk hx0, zero_mul, zero_mul]
      · by_cases hy0 : y = (k : Int)
        · rw [hbyk hy0, mul_zero, zero_mul]
        · rw [ih (x + 1) (y - 1) (by omega) (by omega), mul_one]
    have ht3 : (1 - bProb S x) * bProb S y * Psurv S d t (x - 1) (y + 1) = (1 - bProb S x) * bProb S y := by
      rw [ih (x - 1) (y + 1) (by omega) (by omega), mul_one]
    have ht4 : (1 - bProb S x) * (1 - bProb S y) * Psurv S d t (x - 1) (y - 1) = (1 - bProb S x) * (1 - bProb S y) := by
      by_cases hy0 : y = (k : Int)
      · rw [hbyk hy0, mul_zero, zero_mul]
      · rw [ih (x - 1) (y - 1) (by omega) (by omega), mul_one]
    rw [ht1, ht2, ht3, ht4, weights_sum_one]

theorem reach_neg_pos_step (S : Strategy R) {d : Nat} (hd : 1 ≤ d) (j T : Nat) :
    (1 - bProb S (-(j : Int))) * bProb S (j : Int) * Psurv S d T (-((j + 1 : Nat) : Int)) ((j + 1 : Nat) : Int)
      ≤ Psurv S d (T + 1) (-(j : Int)) (j : Int) := by
  show _ ≤ Pd S d (Psurv S d T) (-(j : Int)) (j : Int)
  unfold Pd
  have hlt : ¬ (-(j : Int) - (j : Int) ≥ (2 * d : Int)) := by omega
  simp only [hlt, ↓reduceIte]
  have hpx : 0 ≤ bProb S (-(j : Int)) := bProb_nonneg S _
  have hqx : 0 ≤ 1 - bProb S (-(j : Int)) := sub_nonneg.mpr (bProb_le_one S _)
  have hpy : 0 ≤ bProb S (j : Int) := bProb_nonneg S _
  have hqy : 0 ≤ 1 - bProb S (j : Int) := sub_nonneg.mpr (bProb_le_one S _)
  have ht1 : 0 ≤ bProb S (-(j : Int)) * bProb S (j : Int) * Psurv S d T (-(j : Int) + 1) ((j : Int) + 1) :=
    f_mul_nonneg (f_mul_nonneg hpx hpy) (Psurv_nonneg S d T _ _)
  have ht2 : 0 ≤ bProb S (-(j : Int)) * (1 - bProb S (j : Int)) * Psurv S d T (-(j : Int) + 1) ((j : Int) - 1) :=
    f_mul_nonneg (f_mul_nonneg hpx hqy) (Psurv_nonneg S d T _ _)
  have ht4 : 0 ≤ (1 - bProb S (-(j : Int))) * (1 - bProb S (j : Int)) * Psurv S d T (-(j : Int) - 1) ((j : Int) - 1) :=
    f_mul_nonneg (f_mul_nonneg hqx hqy) (Psurv_nonneg S d T _ _)
  have heqx : -(j : Int) - 1 = -((j + 1 : Nat) : Int) := by omega
  have heqy : (j : Int) + 1 = ((j + 1 : Nat) : Int) := by omega
  rw [heqx, heqy]
  rw [heqx] at ht4
  have h12 : 0 ≤ bProb S (-(j : Int)) * bProb S (j : Int) * Psurv S d T (-(j : Int) + 1) ((j + 1 : Nat) : Int) +
      bProb S (-(j : Int)) * (1 - bProb S (j : Int)) * Psurv S d T (-(j : Int) + 1) ((j : Int) - 1) := by
    rw [← heqy]; exact add_nonneg ht1 ht2
  have hle1 := add_le_add_right h12 ((1 - bProb S (-(j : Int))) * bProb S (j : Int) * Psurv S d T (-((j + 1 : Nat) : Int)) ((j + 1 : Nat) : Int))
  rw [f_zero_add] at hle1
  have hle2 := add_le_add hle1 ht4
  rw [add_zero] at hle2
  exact hle2

theorem one_action_reach_prob (S : Strategy R) {d : Nat} (hd : 1 ≤ d)
    (hpos : ∀ i, 1 ≤ i → 0 < S.a i) (k : Nat) :
    ∀ m, m ≤ k → ∃ p : R, 0 < p ∧ ∀ T, p * Psurv S d T (-(k : Int)) (k : Int)
      ≤ Psurv S d (T + m) (-((k - m : Nat) : Int)) ((k - m : Nat) : Int) := by
  intro m
  induction m with
  | zero =>
    intro _; refine ⟨1, zero_lt_one, fun T => ?_⟩
    simp [f_one_mul]; exact f_le_refl _
  | succ r ih =>
    intro hr
    obtain ⟨p, hp, hbound⟩ := ih (by omega)
    let j := k - (r + 1)
    have hj1 : j + 1 = k - r := by omega
    have hstep_pos : 0 < (1 - bProb S (-(j : Int))) * bProb S (j : Int) := by
      cases j with
      | zero =>
        simp only [Int.natCast_zero, Int.neg_zero, bProb_zero, one_sub_half]
        exact mul_pos half_pos half_pos
      | succ j' =>
        rw [bProb_neg_int S (Nat.succ_pos j'), bProb_pos_int]
        have hsub : 1 - (1 - S.a (j' + 1)) = S.a (j' + 1) := by
          rw [sub_eq_add_neg, neg_sub, f_add_comm, sub_add_cancel]
        rw [hsub]
        exact mul_pos (hpos (j' + 1) (Nat.succ_le_succ (Nat.zero_le _)))
                      (hpos (j' + 1) (Nat.succ_le_succ (Nat.zero_le _)))
    refine ⟨(1 - bProb S (-(j : Int))) * bProb S (j : Int) * p, mul_pos hstep_pos hp, fun T => ?_⟩
    have h1 := reach_neg_pos_step S hd j (T + r)
    rw [hj1] at h1
    have h2 := mul_le_mul_of_nonneg_left (hbound T) (le_of_lt hstep_pos)
    rw [← f_mul_assoc] at h2
    exact f_le_trans h2 h1

theorem finite_all_d_implies_open_unit_interval (S : Strategy R)
    (hfin : ∀ d, 1 ≤ d → ∃ Ed : R, ∀ T, H S d T 0 0 ≤ Ed) :
    ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1 := by
  have hgt0 : ∀ i, 1 ≤ i → 0 < S.a i := by
    intro i hi
    apply lt_of_le_of_ne (S.a_nonneg i)
    intro h0
    obtain ⟨Ed, hEd⟩ := hfin (i + 1) (by omega)
    obtain ⟨T, hT⟩ := f_nat_archimedean Ed
    have hH : H S (i + 1) T 0 0 = ofNatR T := by
      unfold H
      have h1 : sumR (fun t => Psurv S (i + 1) t 0 0) T = sumR (fun _ => (1 : R)) T :=
        sumR_congr (fun t _ => zero_action_trap S hi h0.symm (by omega) t 0 0 (by omega) (by omega) (by omega) (by omega))
      rw [h1, sumR_const, mul_one]
    have hle := hEd T
    rw [hH] at hle
    exact not_le_of_lt hT hle
  intro i hi
  refine ⟨hgt0 i hi, lt_of_le_of_ne (S.a_le_one i) ?_⟩
  intro h1
  obtain ⟨E1, hE1⟩ := hfin 1 (by omega)
  obtain ⟨p, hp, hreach⟩ := one_action_reach_prob S (d := 1) (by omega) hgt0 i i (Nat.le_refl i)
  have hsurv : ∀ t, p ≤ Psurv S 1 (t + i) 0 0 := by
    intro t
    have h := hreach t
    rw [Nat.sub_self] at h
    have htrap := one_action_trap_region S (d := 1) hi h1 (by omega) t (-(i : Int)) (i : Int) (by omega) (by omega)
    rw [htrap, mul_one] at h
    exact h
  obtain ⟨T, hT⟩ := f_nat_archimedean (E1 / p)
  have htail : ofNatR T * p ≤ H S 1 (i + T) 0 0 := by
    unfold H
    rw [sumR_split]
    have hnonneg : 0 ≤ sumR (fun t => Psurv S 1 t 0 0) i :=
      sumR_nonneg (fun t _ => Psurv_nonneg S 1 t 0 0)
    have hge : ofNatR T * p ≤ sumR (fun t => Psurv S 1 (i + t) 0 0) T := by
      rw [← sumR_const]
      exact sumR_le_sumR (fun t _ => by rw [Nat.add_comm]; exact hsurv t)
    have hsum := add_le_add hnonneg hge
    rw [f_zero_add] at hsum; exact hsum
  have hle := f_le_trans htail (hE1 (i + T))
  have hlt := (div_lt_iff hp).mp hT
  exact not_le_of_lt hlt hle

/-! ## Section 4: Theorem 1 — Invariant Mass Bound -/

def tc (S : Strategy R) : Nat → R
  | 0 => 1
  | i + 1 => (tc S i / (1 - S.a (i + 1))) * S.a (i + 1)

def tpi (S : Strategy R) : Nat → R
  | 0 => 1
  | i + 1 => tc S i / (1 - S.a (i + 1))

theorem tc_zero (S : Strategy R) : tc S 0 = 1 := rfl
theorem tpi_zero (S : Strategy R) : tpi S 0 = 1 := rfl

theorem tc_succ (S : Strategy R) (i : Nat) : tc S (i + 1) = tpi S (i + 1) * S.a (i + 1) := rfl

theorem tc_pos (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) :
    ∀ i, 0 < tc S i := by
  intro i; induction i with
  | zero => exact zero_lt_one
  | succ k ih =>
    have ⟨ha0, ha1⟩ := hopen (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
    exact mul_pos (div_pos ih (sub_pos.mpr ha1)) ha0

theorem tpi_pos (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) :
    ∀ i, 0 < tpi S i := by
  intro i; cases i with
  | zero => exact zero_lt_one
  | succ k =>
    have ⟨_, ha1⟩ := hopen (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
    exact div_pos (tc_pos S hopen k) (sub_pos.mpr ha1)

theorem tpi_mul_one_sub (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (i : Nat) :
    tpi S (i + 1) * (1 - S.a (i + 1)) = tc S i := by
  have ⟨_, ha1⟩ := hopen (i + 1) (Nat.succ_le_succ (Nat.zero_le _))
  exact div_mul_cancel (ne_of_gt (sub_pos.mpr ha1))

theorem tpi_eq_tc_add (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (i : Nat) :
    tpi S (i + 1) = tc S i + tc S (i + 1) := by
  have h1 := tpi_mul_one_sub S hopen i
  rw [mul_sub, mul_one] at h1
  rw [← h1, tc_succ, sub_add_cancel]

def deltaPsi (S : Strategy R) (M k : Nat) : R :=
  if k + 1 < M then sumR (fun j => tpi S (k + 1 + j)) (M - 1 - k) / tc S k else 0

def psiPos (S : Strategy R) (M : Nat) (x : Nat) : R :=
  sumR (deltaPsi S M) (min x (M - 1))

def psi (S : Strategy R) (M : Nat) (x : Int) : R :=
  if 0 ≤ x then psiPos S M x.natAbs else -psiPos S M x.natAbs

theorem deltaPsi_nonneg (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M k : Nat) :
    0 ≤ deltaPsi S M k := by
  unfold deltaPsi; split
  · exact div_nonneg (sumR_nonneg (fun j _ => le_of_lt (tpi_pos S hopen _))) (tc_pos S hopen k)
  · exact f_le_refl 0

theorem psiPos_zero (S : Strategy R) (M : Nat) : psiPos S M 0 = 0 := by
  unfold psiPos; simp

theorem psiPos_mono (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M : Nat)
    {a b : Nat} (hab : a ≤ b) : psiPos S M a ≤ psiPos S M b :=
  sumR_mono (by omega : min a (M - 1) ≤ min b (M - 1)) (deltaPsi_nonneg S hopen M)

theorem psiPos_nonneg (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M n : Nat) :
    0 ≤ psiPos S M n := by
  rw [← psiPos_zero S M]; exact psiPos_mono S hopen M (Nat.zero_le n)

theorem psiPos_le_bound (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M n : Nat) :
    psiPos S M n ≤ psiPos S M (M - 1) := by
  unfold psiPos
  have hle : min n (M - 1) ≤ min (M - 1) (M - 1) := by omega
  exact sumR_mono hle (deltaPsi_nonneg S hopen M)

theorem psi_zero (S : Strategy R) (M : Nat) : psi S M 0 = 0 := by
  simp [psi, psiPos_zero]

theorem psi_odd (S : Strategy R) (M : Nat) (x : Int) : psi S M (-x) = -psi S M x := by
  unfold psi
  by_cases hx0 : x = 0
  · subst hx0; simp [psiPos_zero, neg_zero]
  · by_cases h : 0 ≤ x
    · have h' : ¬ (0 ≤ -x) := by omega
      have ha : (-x).natAbs = x.natAbs := Int.natAbs_neg x
      simp only [h', h, ↓reduceIte, ha]
    · have h' : 0 ≤ -x := by omega
      have ha : (-x).natAbs = x.natAbs := Int.natAbs_neg x
      simp only [h', h, ↓reduceIte, ha, neg_neg]

theorem psi_mono (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M : Nat)
    {x y : Int} (hxy : x ≤ y) : psi S M x ≤ psi S M y := by
  unfold psi
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [hx, hy, ↓reduceIte]; exact psiPos_mono S hopen M (by omega)
  · omega
  · simp only [hx, hy, ↓reduceIte]
    exact f_le_trans (neg_nonpos_of_nonneg (psiPos_nonneg S hopen M _)) (psiPos_nonneg S hopen M _)
  · simp only [hx, hy, ↓reduceIte]
    exact neg_le_neg (psiPos_mono S hopen M (by omega))

theorem psi_le_bound (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M : Nat) (x : Int) :
    psi S M x ≤ psiPos S M (M - 1) := by
  unfold psi; split
  · exact psiPos_le_bound S hopen M _
  · exact f_le_trans (neg_nonpos_of_nonneg (psiPos_nonneg S hopen M _)) (psiPos_nonneg S hopen M _)

theorem psi_ge_neg_bound (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (M : Nat) (x : Int) :
    -psiPos S M (M - 1) ≤ psi S M x := by
  have h := neg_le_neg (psi_le_bound S hopen M (-x))
  rw [psi_odd, neg_neg] at h; exact h

theorem psiPos_diff (S : Strategy R) (M k : Nat) :
    psiPos S M (k + 1) - psiPos S M k = deltaPsi S M k := by
  unfold psiPos
  by_cases hk : k + 1 < M
  · have h1 : min (k + 1) (M - 1) = k + 1 := by omega
    have h2 : min k (M - 1) = k := by omega
    rw [h1, h2, sumR_succ, f_add_comm, add_sub_cancel]
  · have h1 : min (k + 1) (M - 1) = M - 1 := by omega
    have h2 : min k (M - 1) = M - 1 := by omega
    rw [h1, h2, sub_self]; unfold deltaPsi; simp only [hk, ↓reduceIte]

theorem L1_psi_pos_int (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {M : Nat} (_hM : 2 ≤ M) {k : Nat} (hk : 1 ≤ k) :
    L1 S (psi S M) (k : Int) = if k < M then -1 else 0 := by
  rw [L1_eq, bProb_pos_int]
  have h1 : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
  have h2 : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
  have hpsi : ∀ n : Nat, psi S M (n : Int) = psiPos S M n := by intro n; simp [psi]
  rw [h1, h2, hpsi, hpsi, hpsi, psiPos_diff]
  have hprev : psiPos S M (k - 1) - psiPos S M k = -deltaPsi S M (k - 1) := by
    calc psiPos S M (k - 1) - psiPos S M k
        = -(psiPos S M ((k - 1) + 1) - psiPos S M (k - 1)) := by
            rw [neg_sub, show (k - 1) + 1 = k by omega]
      _ = -deltaPsi S M (k - 1) := by rw [psiPos_diff]
  rw [hprev, mul_neg]
  by_cases hkm : k < M
  · simp only [hkm, ↓reduceIte]
    have htp0 : tpi S k ≠ 0 := ne_of_gt (tpi_pos S hopen k)
    apply mul_right_cancel htp0
    rw [neg_mul, f_one_mul, right_distrib, neg_mul]
    have hk1 : k = (k - 1) + 1 := by omega
    have ha_tpi : S.a k * tpi S k = tc S k := by
      rw [hk1, f_mul_comm]; exact (tc_succ S (k - 1)).symm
    have h1a_tpi : (1 - S.a k) * tpi S k = tc S (k - 1) := by
      rw [hk1, f_mul_comm]; exact tpi_mul_one_sub S hopen (k - 1)
    rw [f_mul_comm (S.a k) (deltaPsi S M k), f_mul_assoc, ha_tpi]
    rw [f_mul_comm (1 - S.a k) (deltaPsi S M (k - 1)), f_mul_assoc, h1a_tpi]
    have hdm1 : deltaPsi S M (k - 1) * tc S (k - 1) = sumR (fun j => tpi S (k + j)) (M - k) := by
      unfold deltaPsi
      have hlt : (k - 1) + 1 < M := by omega
      simp only [hlt, ↓reduceIte]
      rw [div_mul_cancel (ne_of_gt (tc_pos S hopen (k - 1)))]
      have he1 : M - 1 - (k - 1) = M - k := by omega
      rw [he1]; apply sumR_congr; intro j _; congr 1; omega
    have hdk : deltaPsi S M k * tc S k = sumR (fun j => tpi S (k + 1 + j)) (M - 1 - k) := by
      unfold deltaPsi
      by_cases hlt : k + 1 < M
      · simp only [hlt, ↓reduceIte]
        rw [div_mul_cancel (ne_of_gt (tc_pos S hopen k))]
      · simp only [hlt, ↓reduceIte, zero_mul]
        have h0 : M - 1 - k = 0 := by omega
        rw [h0, sumR_zero]
    rw [hdm1, hdk]
    have hsplit : sumR (fun j => tpi S (k + j)) (M - k) =
        tpi S k + sumR (fun j => tpi S (k + 1 + j)) (M - 1 - k) := by
      have heq : M - k = 1 + (M - 1 - k) := by omega
      rw [heq, sumR_split, sumR_succ, sumR_zero, f_zero_add, Nat.add_zero]
      congr 1; apply sumR_congr; intro j _; congr 1; omega
    rw [hsplit, neg_add, ← f_add_assoc, f_add_comm (sumR _ _) (-tpi S k),
        f_add_assoc, add_right_neg, add_zero]
  · simp only [hkm, ↓reduceIte]
    have h1' : deltaPsi S M k = 0 := by unfold deltaPsi; simp [show ¬ (k + 1 < M) by omega]
    have h2' : deltaPsi S M (k - 1) = 0 := by unfold deltaPsi; simp [show ¬ ((k - 1) + 1 < M) by omega]
    rw [h1', h2', mul_zero, mul_zero, neg_zero, add_zero]

theorem L1_psi_bounds (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {M : Nat} (hM : 2 ≤ M) (x : Int) :
    -(1 : R) ≤ L1 S (psi S M) x ∧ L1 S (psi S M) x ≤ 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    have h0 : L1 S (psi S M) 0 = 0 := by
      rw [L1_eq, bProb_zero, one_sub_half, psi_zero, sub_zero, sub_zero,
          show (0 : Int) + 1 = 1 from rfl, show (0 : Int) - 1 = -1 from rfl,
          psi_odd, mul_neg, add_right_neg]
    rw [h0]; exact ⟨neg_nonpos_of_nonneg zero_le_one, zero_le_one⟩
  · by_cases hpos : 0 < x
    · have hx : x = (x.natAbs : Int) := by omega
      rw [hx, L1_psi_pos_int S hopen hM (by omega)]
      split
      · exact ⟨f_le_refl _, f_le_trans (neg_nonpos_of_nonneg zero_le_one) zero_le_one⟩
      · exact ⟨neg_nonpos_of_nonneg zero_le_one, zero_le_one⟩
    · have hx : x = -((x.natAbs : Int)) := by omega
      have hneg : L1 S (psi S M) (-((x.natAbs : Int))) = -L1 S (psi S M) (x.natAbs : Int) := by
        rw [L1_eq, L1_eq, bProb_neg_symm S (by omega)]
        have hs : 1 - (1 - bProb S (x.natAbs : Int)) = bProb S (x.natAbs : Int) := by
          rw [sub_eq_add_neg, neg_sub, f_add_comm, sub_add_cancel]
        rw [hs]
        have h1 : -(x.natAbs : Int) + 1 = -((x.natAbs : Int) - 1) := by omega
        have h2 : -(x.natAbs : Int) - 1 = -((x.natAbs : Int) + 1) := by omega
        rw [h1, h2, psi_odd, psi_odd, psi_odd]
        have hsub : ∀ u v : R, -u - (-v) = -(u - v) := by
          intro u v; rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add, neg_neg, f_add_comm]
        rw [hsub, hsub, mul_neg, mul_neg, ← neg_add, f_add_comm]
      rw [hx, hneg, L1_psi_pos_int S hopen hM (by omega)]
      split
      · rw [neg_neg]; exact ⟨f_le_trans (neg_nonpos_of_nonneg zero_le_one) zero_le_one, f_le_refl _⟩
      · rw [neg_zero]; exact ⟨neg_nonpos_of_nonneg zero_le_one, zero_le_one⟩

theorem H1_from_origin (S : Strategy R) (T : Nat) (hT : 1 ≤ T) :
    (ofNatR 3 / ofNatR 2) + (1 / ofNatR 4) * H S 1 T (-1) 1 ≤ H S 1 (T + 1) 0 0 := by
  rw [H_succ_eq]
  have hs0 : survInd (R := R) 1 0 0 = 1 := by unfold survInd; simp
  rw [hs0]
  unfold Pd
  split
  · omega
  simp only [bProb_zero, one_sub_half]
  have hq : (1 / ofNatR 2 : R) * (1 / ofNatR 2) = 1 / ofNatR 4 := by
    rw [div_mul_div 1 (ofNatR 2) 1 (ofNatR 2) two_ne_zero two_ne_zero, mul_one, ← ofNatR_mul]
  rw [hq]
  have h11 : 1 ≤ H S 1 T 1 1 := by
    cases T with
    | zero => omega
    | succ k =>
      rw [H_succ_eq]
      have hs : survInd (R := R) 1 1 1 = 1 := by unfold survInd; simp
      rw [hs]
      have hnn : 0 ≤ Pd S 1 (H S 1 k) 1 1 := by
        rw [← Pd_const S 1 0 1 1]; exact Pd_mono S 1 (fun u v => H_nonneg S 1 k u v) 1 1
      have h := f_add_le_add_left hnn (1 : R); rw [add_zero] at h; exact h
  have hm1 : 1 ≤ H S 1 T (-1) (-1) := by
    cases T with
    | zero => omega
    | succ k =>
      rw [H_succ_eq]
      have hs : survInd (R := R) 1 (-1) (-1) = 1 := by unfold survInd; simp
      rw [hs]
      have hnn : 0 ≤ Pd S 1 (H S 1 k) (-1) (-1) := by
        rw [← Pd_const S 1 0 (-1) (-1)]; exact Pd_mono S 1 (fun u v => H_nonneg S 1 k u v) (-1) (-1)
      have h := f_add_le_add_left hnn (1 : R); rw [add_zero] at h; exact h
  have h1m1 : 0 ≤ H S 1 T 1 (-1) := H_nonneg S 1 T 1 (-1)
  have hqpos : 0 ≤ (1 / ofNatR 4 : R) := le_of_lt (div_pos zero_lt_one (ofNatR_pos (by decide)))
  have hsum : (1 / ofNatR 4) * 1 + (1 / ofNatR 4) * 0 + (1 / ofNatR 4) * H S 1 T (-1) 1 + (1 / ofNatR 4) * 1
      ≤ (1 / ofNatR 4) * H S 1 T (0 + 1) (0 + 1) + (1 / ofNatR 4) * H S 1 T (0 + 1) (0 - 1)
        + (1 / ofNatR 4) * H S 1 T (0 - 1) (0 + 1) + (1 / ofNatR 4) * H S 1 T (0 - 1) (0 - 1) :=
    add_le_add (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left h11 hqpos)
      (mul_le_mul_of_nonneg_left h1m1 hqpos))
      (f_le_refl _))
      (mul_le_mul_of_nonneg_left hm1 hqpos)
  have hlhs : 1 + ((1 / ofNatR 4) * 1 + (1 / ofNatR 4) * 0 + (1 / ofNatR 4) * H S 1 T (-1) 1 + (1 / ofNatR 4) * 1)
      = (ofNatR 3 / ofNatR 2) + (1 / ofNatR 4) * H S 1 T (-1) 1 := by
    rw [mul_one, mul_zero, add_zero]
    have h24 : (1 / ofNatR 4 : R) + 1 / ofNatR 4 = 1 / ofNatR 2 := by
      rw [← add_div, ← two_eq_one_add_one]
      have h4 : (ofNatR 4 : R) = ofNatR 2 * ofNatR 2 := by rw [← ofNatR_mul]
      rw [h4, show (ofNatR (R := R) 2) / (ofNatR 2 * ofNatR 2) = (ofNatR 2 * 1) / (ofNatR 2 * ofNatR 2) by rw [mul_one]]
      exact mul_div_mul_left (ofNatR 2) 1 (ofNatR 2) two_ne_zero two_ne_zero
    have h32 : (1 : R) + 1 / ofNatR 2 = ofNatR 3 / ofNatR 2 := by
      apply mul_right_cancel two_ne_zero
      rw [right_distrib, f_one_mul, div_mul_cancel two_ne_zero, div_mul_cancel two_ne_zero]
      simp [ofNatR_succ]
    calc 1 + (1 / ofNatR 4 + (1 / ofNatR 4) * H S 1 T (-1) 1 + 1 / ofNatR 4)
        = (1 + (1 / ofNatR 4 + 1 / ofNatR 4)) + (1 / ofNatR 4) * H S 1 T (-1) 1 := by
          rw [f_add_comm (1 / ofNatR 4) ((1 / ofNatR 4) * H S 1 T (-1) 1),
              f_add_assoc ((1 / ofNatR 4) * H S 1 T (-1) 1),
              f_add_comm ((1 / ofNatR 4) * H S 1 T (-1) 1), ← f_add_assoc]
      _ = (ofNatR 3 / ofNatR 2) + (1 / ofNatR 4) * H S 1 T (-1) 1 := by rw [h24, h32]
  rw [← hlhs]
  exact f_add_le_add_left hsum 1

theorem Psurv1_from_origin (S : Strategy R) (T : Nat) :
    (1 / ofNatR 4) * Psurv S 1 T (-1) 1 ≤ Psurv S 1 (T + 1) 0 0 := by
  have h := reach_neg_pos_step S (d := 1) (by omega) 0 T
  simp only [Int.natCast_zero, Int.neg_zero, Nat.zero_add, Int.natCast_one, bProb_zero, one_sub_half] at h
  have hq : (1 / ofNatR 2 : R) * (1 / ofNatR 2) = 1 / ofNatR 4 := by
    rw [div_mul_div 1 (ofNatR 2) 1 (ofNatR 2) two_ne_zero two_ne_zero, mul_one, ← ofNatR_mul]
  rw [hq] at h; exact h

/-- Theorem 1 (Invariant Mass Bound):
    For any open-unit-interval strategy with E[T_1] <= E1,
      sum_{k=1}^{N-2} tc(k) <= 2 * E1 - 7/2  for every N >= 2. -/
theorem invariant_mass_bound (S : Strategy R)
    (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {E1 : R} (hE1 : ∀ T, H S 1 T 0 0 ≤ E1) {N : Nat} (hN : 2 ≤ N) :
    sumR (fun k => tc S (k + 1)) (N - 2) ≤ ofNatR 2 * E1 - ofNatR 7 / ofNatR 2 := by
  let B := psiPos S N (N - 1)
  have hB : 0 ≤ B := psiPos_nonneg S hopen N (N - 1)
  have h2B : 0 ≤ ofNatR 2 * B := f_mul_nonneg (le_of_lt two_pos) hB
  let F : Int → Int → R := fun x y => psi S N y - psi S N x
  have host : ∀ T, F (-1) 1 ≤ ofNatR 2 * H S 1 T (-1) 1 + (ofNatR 2 * B) * Psurv S 1 T (-1) 1 := by
    intro T
    apply ost_lower_bound S 1 F (ofNatR 2) (ofNatR 2 * B) (le_of_lt two_pos) h2B
    · intro x y hlt
      have hsep := Pd_sep_drift S 1 (fun u => -psi S N u) (fun v => psi S N v) 0 hlt
      have hfun : (fun u v => -psi S N u + psi S N v + 0) = F := by
        funext u v; dsimp only [F]; rw [add_zero, f_add_comm]; rfl
      have hFxy : -psi S N x + psi S N y + 0 = F x y := by
        dsimp only [F]; rw [add_zero, f_add_comm]; rfl
      rw [hfun, hFxy] at hsep
      have hL1neg : L1 S (fun u => -psi S N u) x = -L1 S (psi S N) x := by
        rw [L1_eq, L1_eq]
        have hs : ∀ u v : R, -u - (-v) = -(u - v) := by
          intro u v; rw [sub_eq_add_neg, neg_neg, sub_eq_add_neg, neg_add, neg_neg, f_add_comm]
        rw [hs, hs, mul_neg, mul_neg, ← neg_add]
      rw [hL1neg] at hsep
      have hbx := (L1_psi_bounds S hopen hN x).2
      have hby := (L1_psi_bounds S hopen hN y).1
      have hge : -(ofNatR 2) ≤ Pd S 1 F x y - F x y := by
        rw [hsep, two_eq_one_add_one, neg_add]
        exact add_le_add (neg_le_neg hbx) hby
      have h2 := add_le_add_right hge (F x y)
      rw [sub_add_cancel] at h2
      have h3 := f_add_le_add_left h2 (ofNatR 2)
      rw [← f_add_assoc, add_right_neg, f_zero_add] at h3
      exact h3
    · intro x y hab
      dsimp only [F]
      have hle : psi S N y ≤ psi S N x := psi_mono S hopen N (by omega)
      have h := add_le_add_right hle (-psi S N x)
      rw [add_right_neg] at h; exact h
    · intro x y
      dsimp only [F]
      have h1 := psi_le_bound S hopen N y
      have h2 := neg_le_neg (psi_ge_neg_bound S hopen N x)
      rw [neg_neg] at h2
      have hsum := add_le_add h1 h2
      rw [two_eq_one_add_one, right_distrib, f_one_mul]
      exact hsum
  have hFval : F (-1) 1 = ofNatR 2 * sumR (fun j => tpi S (j + 1)) (N - 1) := by
    dsimp only [F]
    rw [psi_odd, sub_eq_add_neg, neg_neg]
    have h1 : psi S N 1 = sumR (fun j => tpi S (j + 1)) (N - 1) := by
      have hp : psi S N (1 : Int) = psiPos S N 1 := by simp [psi]
      rw [hp]; unfold psiPos
      have hm : min 1 (N - 1) = 1 := by omega
      rw [hm, sumR_succ, sumR_zero, f_zero_add]
      unfold deltaPsi
      have hlt : 0 + 1 < N := by omega
      simp only [hlt, ↓reduceIte, tc_zero, div_one, Nat.sub_zero]
      apply sumR_congr; intro j _; congr 1; omega
    rw [h1, two_eq_one_add_one, right_distrib, f_one_mul]
  have hE1_nn : 0 ≤ E1 := f_le_trans (H_nonneg S 1 0 0 0) (hE1 0)
  have hpi_bound : sumR (fun j => tpi S (j + 1)) (N - 1) ≤ ofNatR 4 * E1 - ofNatR 6 := by
    apply sub_nonneg.mp
    rw [← neg_sub]
    apply neg_nonneg_of_nonpos
    apply archimedean_eps (B := ofNatR 4 * B * E1)
      (f_mul_nonneg (f_mul_nonneg (le_of_lt (ofNatR_pos (by decide))) hB) hE1_nn)
    intro T hT
    have h4pos : (0 : R) < ofNatR 4 := ofNatR_pos (by decide)
    have h4ne : (ofNatR 4 : R) ≠ 0 := ne_of_gt h4pos
    have hH_le : H S 1 T (-1) 1 ≤ ofNatR 4 * E1 - ofNatR 6 := by
      have h1 := f_le_trans (H1_from_origin S T hT) (hE1 (T + 1))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt h4pos)
      rw [f_left_distrib, ← f_mul_assoc, mul_div_cancel_left h4ne, f_one_mul] at h2
      have h432 : (ofNatR 4 : R) * (ofNatR 3 / ofNatR 2) = ofNatR 6 := by
        apply mul_right_cancel two_ne_zero
        rw [f_mul_assoc, div_mul_cancel two_ne_zero, ← ofNatR_mul, ← ofNatR_mul]
      rw [h432] at h2
      have h3 := add_le_add_right h2 (-(ofNatR 6))
      rw [f_add_comm (ofNatR 6), f_add_assoc, add_right_neg, add_zero] at h3
      exact h3
    have hP_le : Psurv S 1 T (-1) 1 ≤ (ofNatR 4 * E1) / ofNatR T := by
      have h1 := Psurv1_from_origin S T
      have h2 : Psurv S 1 (T + 1) 0 0 ≤ E1 / ofNatR (T + 1) := by
        rw [le_div_iff (ofNatR_pos (Nat.succ_pos T)), f_mul_comm]
        exact f_le_trans (markov_psurv S 1 (T + 1) 0 0) (hE1 (T + 1))
      have h3 : E1 / ofNatR (T + 1) ≤ E1 / ofNatR T :=
        div_le_div_of_nonneg_left hE1_nn (ofNatR_pos hT) (ofNatR_le_ofNatR (Nat.le_succ T))
      have h4 := mul_le_mul_of_nonneg_left (f_le_trans h1 (f_le_trans h2 h3)) (le_of_lt h4pos)
      rw [← f_mul_assoc, mul_div_cancel_left h4ne, f_one_mul, mul_div_assoc] at h4
      exact h4
    have ho := host T
    rw [hFval] at ho
    have ho2 := f_le_trans ho (add_le_add
      (mul_le_mul_of_nonneg_left hH_le (le_of_lt two_pos))
      (mul_le_mul_of_nonneg_left hP_le h2B))
    have hdiv : sumR (fun j => tpi S (j + 1)) (N - 1) ≤ (ofNatR 4 * E1 - ofNatR 6) + (ofNatR 4 * B * E1) / ofNatR T := by
      have hmul := mul_le_mul_of_nonneg_left ho2 (le_of_lt half_pos)
      have hhalf2 : (1 / ofNatR 2 : R) * ofNatR 2 = 1 := by
        rw [f_mul_comm]; exact mul_div_cancel_left two_ne_zero
      rw [← f_mul_assoc, hhalf2, f_one_mul] at hmul
      rw [f_left_distrib, ← f_mul_assoc, hhalf2, f_one_mul] at hmul
      have hterm : (1 / ofNatR 2) * (ofNatR 2 * B * ((ofNatR 4 * E1) / ofNatR T))
          = (ofNatR 4 * B * E1) / ofNatR T := by
        rw [← f_mul_assoc, ← f_mul_assoc, hhalf2, f_one_mul, mul_div_assoc]
        congr 1
        rw [f_mul_comm B (ofNatR 4 * E1), f_mul_assoc, f_mul_comm E1 B, ← f_mul_assoc]
      rw [hterm] at hmul; exact hmul
    have hsub := add_le_add_right hdiv (-(ofNatR 4 * E1 - ofNatR 6))
    rw [f_add_comm (ofNatR 4 * E1 - ofNatR 6), f_add_assoc, add_right_neg, add_zero] at hsub
    exact hsub
  -- Expand sum_{j=0}^{N-2} tpi(j+1) = sum (tc j + tc (j+1)) >= 1 + 2 * sum_{k=0}^{N-3} tc(k+1)
  have hexpand : 1 + ofNatR 2 * sumR (fun k => tc S (k + 1)) (N - 2)
      ≤ sumR (fun j => tpi S (j + 1)) (N - 1) := by
    have h1 : sumR (fun j => tpi S (j + 1)) (N - 1)
        = sumR (fun j => tc S j) (N - 1) + sumR (fun j => tc S (j + 1)) (N - 1) := by
      rw [← sumR_add]; exact sumR_congr (fun j _ => tpi_eq_tc_add S hopen j)
    rw [h1]
    have hleft : sumR (fun j => tc S j) (N - 1) = 1 + sumR (fun k => tc S (k + 1)) (N - 2) := by
      have heq : N - 1 = 1 + (N - 2) := by omega
      rw [heq, sumR_split, sumR_succ, sumR_zero, f_zero_add, tc_zero]
      congr 1; apply sumR_congr; intro k _; congr 1; omega
    have hright : sumR (fun k => tc S (k + 1)) (N - 2) ≤ sumR (fun j => tc S (j + 1)) (N - 1) :=
      sumR_mono (by omega) (fun k => le_of_lt (tc_pos S hopen (k + 1)))
    rw [hleft, two_eq_one_add_one, right_distrib, f_one_mul, f_add_assoc]
    exact f_add_le_add_left (f_add_le_add_left hright _) 1
  have hcomb := f_le_trans hexpand hpi_bound
  have hstep1 := add_le_add_right hcomb (-(1 : R))
  rw [f_add_comm 1, f_add_assoc, add_right_neg, add_zero] at hstep1
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt half_pos)
  have hhalf2 : (1 / ofNatR 2 : R) * ofNatR 2 = 1 := by
    rw [f_mul_comm]; exact mul_div_cancel_left two_ne_zero
  rw [← f_mul_assoc, hhalf2, f_one_mul] at hstep2
  have hrhs_eq : (1 / ofNatR 2) * (ofNatR 4 * E1 - ofNatR 6 + -(1 : R)) = ofNatR 2 * E1 - ofNatR 7 / ofNatR 2 := by
    apply mul_right_cancel two_ne_zero
    rw [f_mul_comm (1 / ofNatR 2), f_mul_assoc, div_mul_cancel two_ne_zero, mul_one]
    rw [sub_mul, div_mul_cancel two_ne_zero, f_mul_assoc, f_mul_comm E1, ← f_mul_assoc, ← ofNatR_mul]
    rw [sub_eq_add_neg, sub_eq_add_neg, f_add_assoc, ← neg_add]
    rfl
  rw [hrhs_eq] at hstep2; exact hstep2

/-! ## Section 5: Theorem 2 — Distance Lower Bound -/

def gammaH (S : Strategy R) (k : Nat) : R :=
  sumR (tpi S) (k + 1) / tc S k

def hPot (S : Strategy R) (d : Nat) (x : Int) : R :=
  if d ≤ x.natAbs then 0 else sumR (fun j => gammaH S (x.natAbs + j)) (d - x.natAbs)

theorem gammaH_pos (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (k : Nat) :
    0 < gammaH S k := by
  unfold gammaH
  apply div_pos _ (tc_pos S hopen k)
  have h0 : 0 < tpi S 0 := tpi_pos S hopen 0
  have hge : tpi S 0 ≤ sumR (tpi S) (k + 1) := by
    have h := sumR_mono (f := tpi S) (a := 1) (b := k + 1) (by omega) (fun i => le_of_lt (tpi_pos S hopen i))
    simp [f_zero_add] at h; exact h
  exact lt_of_lt_of_le h0 hge

theorem gammaH_zero (S : Strategy R) : gammaH S 0 = 1 := by
  unfold gammaH; simp [tpi_zero, tc_zero, f_zero_add, div_one]

theorem gammaH_ge_two_div_tc (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {k : Nat} (hk : 1 ≤ k) :
    ofNatR 2 / tc S k ≤ gammaH S k := by
  unfold gammaH
  apply div_le_div_of_nonneg_right _ (tc_pos S hopen k)
  have h2 : ofNatR 2 ≤ sumR (tpi S) 2 := by
    simp only [sumR_succ, sumR_zero, f_zero_add, tpi_zero, tpi_eq_tc_add S hopen 0, tc_zero]
    rw [two_eq_one_add_one, ← f_add_assoc]
    have h := f_add_le_add_left (le_of_lt (tc_pos S hopen 1)) (1 + 1 : R)
    rw [add_zero] at h; exact h
  exact f_le_trans h2 (sumR_mono (by omega) (fun i => le_of_lt (tpi_pos S hopen i)))

theorem hPot_even (S : Strategy R) (d : Nat) (x : Int) : hPot S d (-x) = hPot S d x := by
  unfold hPot; rw [Int.natAbs_neg]

theorem hPot_zero_ge (S : Strategy R) (d : Nat) {x : Int} (hx : d ≤ x.natAbs) : hPot S d x = 0 := by
  unfold hPot; simp [hx]

theorem hPot_nonneg (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (d : Nat) (x : Int) :
    0 ≤ hPot S d x := by
  unfold hPot; split
  · exact f_le_refl 0
  · exact sumR_nonneg (fun j _ => le_of_lt (gammaH_pos S hopen _))

theorem hPot_le_h0 (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1) (d : Nat) (x : Int) :
    hPot S d x ≤ hPot S d 0 := by
  unfold hPot
  by_cases hd0 : d ≤ 0
  · have hx : d ≤ x.natAbs := by omega
    simp [hd0, hx]; exact f_le_refl 0
  · simp only [hd0, ↓reduceIte, Int.natAbs_zero, Nat.zero_add, Nat.sub_zero]
    by_cases hx : d ≤ x.natAbs
    · simp only [hx, ↓reduceIte]; exact sumR_nonneg (fun j _ => le_of_lt (gammaH_pos S hopen j))
    · simp only [hx, ↓reduceIte]
      exact sumR_ge_tail (by omega) (fun j => le_of_lt (gammaH_pos S hopen j))

theorem hPot_step_diff (S : Strategy R) (d k : Nat) (hk : k < d) :
    hPot S d ((k + 1 : Nat) : Int) - hPot S d (k : Int) = -gammaH S k := by
  unfold hPot
  have h1 : ¬ (d ≤ k) := by omega
  simp only [Int.natAbs_natCast, h1, ↓reduceIte]
  by_cases hk1 : d ≤ k + 1
  · simp only [hk1, ↓reduceIte, zero_sub]
    have heq : d - k = 1 := by omega
    rw [heq, sumR_succ, sumR_zero, f_zero_add, Nat.add_zero]
  · simp only [hk1, ↓reduceIte]
    have heq : d - k = 1 + (d - (k + 1)) := by omega
    rw [heq, sumR_split, sumR_succ, sumR_zero, f_zero_add]
    simp only [Nat.add_zero]
    have hcongr : sumR (fun j => gammaH S (k + (1 + j))) (d - (k + 1))
        = sumR (fun j => gammaH S (k + 1 + j)) (d - (k + 1)) :=
      sumR_congr (fun j _ => by congr 1; omega)
    rw [hcongr, sub_eq_add_neg, neg_add, f_add_comm (-gammaH S k),
        ← f_add_assoc, add_right_neg, f_zero_add]

theorem L1_hPot_ge_neg_one (S : Strategy R) (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {d : Nat} (hd : 1 ≤ d) (x : Int) :
    -(1 : R) ≤ L1 S (hPot S d) x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [L1_eq, bProb_zero, one_sub_half]
    have h0 : (0 : Int) = ((0 : Nat) : Int) := rfl
    have h1 : (0 : Int) + 1 = ((0 + 1 : Nat) : Int) := rfl
    have h2 : (0 : Int) - 1 = -((0 + 1 : Nat) : Int) := rfl
    rw [h1, h2, hPot_even, h0, hPot_step_diff S d 0 (by omega), gammaH_zero]
    rw [mul_neg, mul_one, ← neg_add, ← add_div, ← two_eq_one_add_one, div_self two_ne_zero]
    exact f_le_refl _
  · -- Reduce negative x to positive |x| by evenness
    have hred : L1 S (hPot S d) x = L1 S (hPot S d) (x.natAbs : Int) := by
      by_cases hp : 0 < x
      · have hx : x = (x.natAbs : Int) := by omega
        conv => lhs; rw [hx]
      · have hx : x = -((x.natAbs : Int)) := by omega
        conv => lhs; rw [hx]
        rw [L1_eq, L1_eq, bProb_neg_symm S (by omega)]
        have hs : 1 - (1 - bProb S (x.natAbs : Int)) = bProb S (x.natAbs : Int) := by
          rw [sub_eq_add_neg, neg_sub, f_add_comm, sub_add_cancel]
        rw [hs]
        have ha : -(x.natAbs : Int) + 1 = -((x.natAbs : Int) - 1) := by omega
        have hb : -(x.natAbs : Int) - 1 = -((x.natAbs : Int) + 1) := by omega
        rw [ha, hb, hPot_even, hPot_even, hPot_even, f_add_comm]
    rw [hred]
    let k := x.natAbs
    have hk1 : 1 ≤ k := by omega
    by_cases hkd : k < d
    · -- Interior: exact L1 hPot k = -1
      have heq : L1 S (hPot S d) (k : Int) = -1 := by
        rw [L1_eq, bProb_pos_int]
        have hp1 : (k : Int) + 1 = ((k + 1 : Nat) : Int) := by omega
        have hm1 : (k : Int) - 1 = ((k - 1 : Nat) : Int) := by omega
        rw [hp1, hm1, hPot_step_diff S d k hkd]
        have hprev : hPot S d ((k - 1 : Nat) : Int) - hPot S d (k : Int) = gammaH S (k - 1) := by
          calc hPot S d ((k - 1 : Nat) : Int) - hPot S d (k : Int)
              = -(hPot S d (((k - 1) + 1 : Nat) : Int) - hPot S d ((k - 1 : Nat) : Int)) := by
                  rw [neg_sub, show (k - 1) + 1 = k by omega]
            _ = gammaH S (k - 1) := by rw [hPot_step_diff S d (k - 1) (by omega), neg_neg]
        rw [hprev, mul_neg]
        have htp0 : tpi S k ≠ 0 := ne_of_gt (tpi_pos S hopen k)
        apply mul_right_cancel htp0
        rw [neg_mul, f_one_mul, right_distrib, neg_mul]
        have hk' : k = (k - 1) + 1 := by omega
        have ha_tpi : S.a k * tpi S k = tc S k := by
          rw [hk', f_mul_comm]; exact (tc_succ S (k - 1)).symm
        have h1a_tpi : (1 - S.a k) * tpi S k = tc S (k - 1) := by
          rw [hk', f_mul_comm]; exact tpi_mul_one_sub S hopen (k - 1)
        rw [f_mul_comm (S.a k) (gammaH S k), f_mul_assoc, ha_tpi]
        rw [f_mul_comm (1 - S.a k) (gammaH S (k - 1)), f_mul_assoc, h1a_tpi]
        unfold gammaH
        rw [div_mul_cancel (ne_of_gt (tc_pos S hopen k)),
            div_mul_cancel (ne_of_gt (tc_pos S hopen (k - 1)))]
        have heq2 : (k - 1) + 1 = k := by omega
        rw [heq2, sumR_succ, neg_add, f_add_comm (-sumR (tpi S) k), f_add_assoc,
            f_add_left_neg, add_zero]
      rw [heq]; exact f_le_refl _
    · -- Exterior k >= d: hPot(k) = 0, hPot >= 0 everywhere, so L1 hPot k >= 0 >= -1
      rw [L1_eq, hPot_zero_ge S d (x := (k : Int)) (by simp [k]; omega), sub_zero, sub_zero]
      have hnn : 0 ≤ bProb S (k : Int) * hPot S d ((k : Int) + 1) +
          (1 - bProb S (k : Int)) * hPot S d ((k : Int) - 1) :=
        add_nonneg
          (f_mul_nonneg (bProb_nonneg S _) (hPot_nonneg S hopen d _))
          (f_mul_nonneg (sub_nonneg.mpr (bProb_le_one S _)) (hPot_nonneg S hopen d _))
      exact f_le_trans (neg_nonpos_of_nonneg zero_le_one) hnn

/-- Theorem 2 (Distance Lower Bound):
    For any open-unit-interval strategy, any d >= 1, and forall T, H_T(d)(0,0) <= Ed:
      1/2 + sum_{k=1}^{d-1} 1 / tc(k) <= Ed. -/
theorem distance_lower_bound (S : Strategy R)
    (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {d : Nat} (hd : 1 ≤ d) {Ed : R} (hEd : ∀ T, H S d T 0 0 ≤ Ed) :
    1 / ofNatR 2 + sumR (fun k => 1 / tc S (k + 1)) (d - 1) ≤ Ed := by
  let h0 := hPot S d 0
  have hh0 : 0 ≤ h0 := hPot_nonneg S hopen d 0
  let F : Int → Int → R := fun x y => hPot S d x + hPot S d y - h0
  have host : ∀ T, h0 ≤ ofNatR 2 * H S d T 0 0 + h0 * Psurv S d T 0 0 := by
    intro T
    have h := ost_lower_bound S d F (ofNatR 2) h0 (le_of_lt two_pos) hh0
      (by
        intro x y hlt
        have hsep := Pd_sep_drift S d (hPot S d) (hPot S d) (-h0) hlt
        have hfun : (fun u v => hPot S d u + hPot S d v + (-h0)) = F := rfl
        have hFxy : hPot S d x + hPot S d y + (-h0) = F x y := rfl
        rw [hfun, hFxy] at hsep
        have hge : -(ofNatR 2) ≤ Pd S d F x y - F x y := by
          rw [hsep, two_eq_one_add_one, neg_add]
          exact add_le_add (L1_hPot_ge_neg_one S hopen hd x) (L1_hPot_ge_neg_one S hopen hd y)
        have h2 := add_le_add_right hge (F x y); rw [sub_add_cancel] at h2
        have h3 := f_add_le_add_left h2 (ofNatR 2)
        rw [← f_add_assoc, add_right_neg, f_zero_add] at h3; exact h3)
      (by
        intro x y hab
        dsimp only [F]
        by_cases hx : d ≤ x.natAbs
        · rw [hPot_zero_ge S d hx, f_zero_add]
          have hle := hPot_le_h0 S hopen d y
          have := add_le_add_right hle (-h0); rw [add_right_neg] at this; exact this
        · have hy : d ≤ y.natAbs := by omega
          rw [hPot_zero_ge S d hy, add_zero]
          have hle := hPot_le_h0 S hopen d x
          have := add_le_add_right hle (-h0); rw [add_right_neg] at this; exact this)
      (by
        intro x y
        dsimp only [F]
        have h1 := add_le_add (hPot_le_h0 S hopen d x) (hPot_le_h0 S hopen d y)
        have h2 := add_le_add_right h1 (-h0)
        have hr : h0 + h0 + -h0 = h0 := by rw [f_add_assoc, add_right_neg, add_zero]
        rw [hr] at h2; exact h2)
      T 0 0
    dsimp only [F] at h
    rw [add_sub_cancel] at h; exact h
  have hEd_nn : 0 ≤ Ed := f_le_trans (H_nonneg S d 0 0 0) (hEd 0)
  have hh0_le : h0 ≤ ofNatR 2 * Ed := by
    apply sub_nonneg.mp
    rw [← neg_sub]
    apply neg_nonneg_of_nonpos
    apply archimedean_eps (B := h0 * Ed) (f_mul_nonneg hh0 hEd_nn)
    intro T hT
    have hP : Psurv S d T 0 0 ≤ Ed / ofNatR T := by
      rw [le_div_iff (ofNatR_pos hT), f_mul_comm]
      exact f_le_trans (markov_psurv S d T 0 0) (hEd T)
    have h1 := f_le_trans (host T) (add_le_add
      (mul_le_mul_of_nonneg_left (hEd T) (le_of_lt two_pos))
      (mul_le_mul_of_nonneg_left hP hh0))
    rw [mul_div_assoc] at h1
    have h2 := add_le_add_right h1 (-(ofNatR 2 * Ed))
    rw [f_add_comm (ofNatR 2 * Ed), f_add_assoc, add_right_neg, add_zero] at h2
    exact h2
  -- Lower bound h0 = 1 + sum_{k=1}^{d-1} gammaH k >= 1 + 2 * sum_{k=1}^{d-1} 1 / tc k
  have hh0_ge : 1 + ofNatR 2 * sumR (fun k => 1 / tc S (k + 1)) (d - 1) ≤ h0 := by
    dsimp only [h0]; unfold hPot
    have hd0 : ¬ (d ≤ 0) := by omega
    simp only [hd0, ↓reduceIte, Int.natAbs_zero, Nat.zero_add, Nat.sub_zero]
    have hsplit : d = 1 + (d - 1) := by omega
    conv => rhs; rw [hsplit, sumR_split, sumR_succ, sumR_zero, f_zero_add, gammaH_zero]
    apply f_add_le_add_left
    rw [← sumR_mul_left]
    apply sumR_le_sumR
    intro k _
    rw [mul_div_assoc, mul_one, Nat.add_comm 1 k]
    exact gammaH_ge_two_div_tc S hopen (Nat.succ_le_succ (Nat.zero_le _))
  have hcomb := f_le_trans hh0_ge hh0_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (le_of_lt half_pos)
  have hhalf2 : (1 / ofNatR 2 : R) * ofNatR 2 = 1 := by
    rw [f_mul_comm]; exact mul_div_cancel_left two_ne_zero
  rw [f_left_distrib, mul_one, ← f_mul_assoc, hhalf2, f_one_mul, ← f_mul_assoc, hhalf2, f_one_mul] at hmul
  exact hmul

/-! ## Section 6: Theorem 3 — Exact Dyadic Kraft-Cauchy-Schwarz Obstruction & Impossibility -/

theorem dyadic_block_cauchy (S : Strategy R)
    (hopen : ∀ i, 1 ≤ i → 0 < S.a i ∧ S.a i < 1)
    {E : Nat → R} (hE : ∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ E d) (m : Nat) :
    let d := 2 ^ (m + 1)
    (ofNatR d * ofNatR d) / E d ≤ ofNatR 4 * sumR (fun i => tc S (2 ^ m + i)) (2 ^ m) := by
  intro d
  have hd1 : 1 ≤ d := Nat.pow_pos (by decide)
  have h2m_pos : 0 < 2 ^ m := Nat.pow_pos (by decide)
  have hEd_lb := distance_lower_bound S hopen hd1 (hE d hd1)
  have htail_le : sumR (fun i => 1 / tc S (2 ^ m + i)) (2 ^ m) ≤ sumR (fun k => 1 / tc S (k + 1)) (d - 1) := by
    have hsplit : d - 1 = (2 ^ m - 1) + 2 ^ m := by
      have : d = 2 ^ m + 2 ^ m := by dsimp only [d]; omega
      omega
    have hge := sumR_ge_tail (f := fun k => 1 / tc S (k + 1)) (a := 2 ^ m - 1) (b := d - 1)
      (by omega) (fun k => le_of_lt (div_pos zero_lt_one (tc_pos S hopen (k + 1))))
    have hsub : (d - 1) - (2 ^ m - 1) = 2 ^ m := by omega
    rw [hsub] at hge
    have hcongr : sumR (fun i => 1 / tc S ((2 ^ m - 1) + i + 1)) (2 ^ m)
        = sumR (fun i => 1 / tc S (2 ^ m + i)) (2 ^ m) :=
      sumR_congr (fun i _ => by congr 2; omega)
    rw [← hcongr]; exact hge
  have hEd_pos : 0 < E d :=
    lt_of_lt_of_le half_pos (f_le_trans
      (by have := f_add_le_add_left (sumR_nonneg (f := fun k => 1 / tc S (k + 1)) (n := d - 1)
            (fun k _ => le_of_lt (div_pos zero_lt_one (tc_pos S hopen _)))) (1 / ofNatR 2 : R)
          rw [add_zero] at this; exact this)
      hEd_lb)
  have htail_lt_Ed : sumR (fun i => 1 / tc S (2 ^ m + i)) (2 ^ m) ≤ E d := by
    have hnn : (0 : R) ≤ 1 / ofNatR 2 := le_of_lt half_pos
    have h := add_le_add hnn htail_le
    rw [f_zero_add] at h
    exact f_le_trans h hEd_lb
  have hcs := cauchy_schwarz_reciprocal (f := fun i => tc S (2 ^ m + i)) (n := 2 ^ m)
    (fun i _ => tc_pos S hopen (2 ^ m + i))
  have hsum_nn : 0 ≤ sumR (fun i => tc S (2 ^ m + i)) (2 ^ m) :=
    sumR_nonneg (fun i _ => le_of_lt (tc_pos S hopen _))
  have hcs2 := f_le_trans hcs (mul_le_mul_of_nonneg_left htail_lt_Ed hsum_nn)
  rw [div_le_iff hEd_pos]
  have hd_sq : ofNatR (R := R) d * ofNatR d = ofNatR 4 * (ofNatR (2 ^ m) * ofNatR (2 ^ m)) := by
    rw [← ofNatR_mul, ← ofNatR_mul, ← ofNatR_mul]
    congr 1; dsimp only [d]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (2 ^ m) 2 (2 ^ m), Nat.mul_comm (2 ^ m) 2,
        Nat.mul_assoc 2 (2 ^ m) (2 ^ m), ← Nat.mul_assoc]
  rw [hd_sq, f_mul_assoc]
  exact mul_le_mul_of_nonneg_left hcs2 (le_of_lt (ofNatR_pos (by decide)))

/-- Theorem 3 (Exact Dyadic Kraft-Cauchy-Schwarz Obstruction):
    For ANY admissible oblivious strategy S with finite expected meeting time E(d) for all d >= 1,
      sum_{m=1}^{M} (2^m)^2 / E(2^m) <= 8 * E(1) - 14   for every M >= 1. -/
theorem dyadic_kraft_cauchy_schwarz (S : Strategy R)
    {E : Nat → R} (hE : ∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ E d) (M : Nat) :
    sumR (fun m => (ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) / E (2 ^ (m + 1))) M
      ≤ ofNatR 8 * E 1 - ofNatR 14 := by
  have hopen := finite_all_d_implies_open_unit_interval S (fun d hd => ⟨E d, hE d hd⟩)
  have hblocks : sumR (fun m => sumR (fun i => tc S (2 ^ m + i)) (2 ^ m)) M
      = sumR (fun k => tc S (k + 1)) (2 ^ M - 1) := by
    induction M with
    | zero => simp
    | succ r ih =>
      rw [sumR_succ, ih]
      have hsplit : 2 ^ (r + 1) - 1 = (2 ^ r - 1) + 2 ^ r := by
        have hp : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by omega
        have hpos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
        omega
      rw [hsplit, sumR_split]
      congr 1
      apply sumR_congr; intro i _; congr 1
      have hpos : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
      omega
  have h1 := sumR_le_sumR (n := M) (fun m _ => dyadic_block_cauchy S hopen hE m)
  rw [sumR_mul_left, hblocks] at h1
  have hN : 2 ≤ 2 ^ M + 1 := by
    have : 1 ≤ 2 ^ M := Nat.pow_pos (by decide)
    omega
  have hmass := invariant_mass_bound S hopen (hE 1 (by omega)) hN
  have hsub : (2 ^ M + 1) - 2 = 2 ^ M - 1 := by omega
  rw [hsub] at hmass
  have h2 := mul_le_mul_of_nonneg_left hmass (le_of_lt (ofNatR_pos (n := 4) (by decide)))
  have hrhs : ofNatR 4 * (ofNatR 2 * E 1 - ofNatR 7 / ofNatR 2) = ofNatR 8 * E 1 - ofNatR 14 := by
    rw [mul_sub, ← f_mul_assoc, ← ofNatR_mul]
    congr 1
    apply mul_right_cancel two_ne_zero
    rw [f_mul_assoc, div_mul_cancel two_ne_zero, ← ofNatR_mul, ← ofNatR_mul]
  rw [hrhs] at h2
  exact f_le_trans h1 h2

/-- General Kraft Obstruction:
    For ANY positive growth multiplier f with unbounded dyadic reciprocal sum,
    no universal oblivious strategy achieves E[T_d] <= C * d^2 * f(d) for all d >= 1. -/
theorem general_divergent_obstruction (f : Nat → R)
    (hf_pos : ∀ m, 0 < f (2 ^ (m + 1)))
    (hdiv : ∀ B : R, ∃ M : Nat, B < sumR (fun m => 1 / f (2 ^ (m + 1))) M) :
    ¬ ∃ (S : Strategy R) (C E1 : R),
        (∀ T, H S 1 T 0 0 ≤ E1) ∧
        (∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ C * (ofNatR d * ofNatR d) * f d) := by
  rintro ⟨S, C, E1, hE1, hbound⟩
  let E : Nat → R := fun d => if d = 1 then E1 else C * (ofNatR d * ofNatR d) * f d
  have hE : ∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ E d := by
    intro d hd T; dsimp only [E]; split
    · next h1 => subst h1; exact hE1 T
    · exact hbound d hd T
  -- Deduce 0 < C from d = 2
  have hC_pos : 0 < C := by
    have hH2 : 1 ≤ H S 2 1 0 0 := by
      unfold H; simp [Psurv, Q, survInd, f_zero_add]; exact f_le_refl 1
    have hle := f_le_trans hH2 (hbound 2 (by omega) 1)
    have h2sq : (0 : R) < ofNatR 2 * ofNatR 2 := mul_pos two_pos two_pos
    have hf2 : 0 < f 2 := hf_pos 0
    rcases f_le_total C 0 with hle0 | hge0
    · exfalso
      have hprod : C * (ofNatR 2 * ofNatR 2) * f 2 ≤ 0 := by
        have h1 := mul_le_mul_of_nonneg_right hle0 (le_of_lt h2sq); rw [zero_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hf2); rw [zero_mul] at h2; exact h2
      exact not_le_of_lt zero_lt_one (f_le_trans hle hprod)
    · apply lt_of_le_of_ne hge0
      intro hc0; rw [← hc0, zero_mul, zero_mul] at hle
      exact not_le_of_lt zero_lt_one hle
  obtain ⟨M, hM⟩ := hdiv (C * (ofNatR 8 * E1 - ofNatR 14))
  have hkraft := dyadic_kraft_cauchy_schwarz S hE M
  have hE1_eq : E 1 = E1 := rfl
  rw [hE1_eq] at hkraft
  have hlhs : sumR (fun m => 1 / (C * f (2 ^ (m + 1)))) M
      = sumR (fun m => (ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) / E (2 ^ (m + 1))) M := by
    apply sumR_congr; intro m _
    have hne1 : 2 ^ (m + 1) ≠ 1 := by
      have : 2 ≤ 2 ^ (m + 1) := by
        have : 1 ≤ 2 ^ m := Nat.pow_pos (by decide)
        omega
      omega
    dsimp only [E]; simp only [hne1, ↓reduceIte]
    have hdsq_ne : (ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1)) : R) ≠ 0 :=
      ne_of_gt (mul_pos (ofNatR_pos (Nat.pow_pos (by decide))) (ofNatR_pos (Nat.pow_pos (by decide))))
    have hCf_ne : C * f (2 ^ (m + 1)) ≠ 0 := ne_of_gt (mul_pos hC_pos (hf_pos m))
    have hrearr : C * (ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) * f (2 ^ (m + 1))
        = (ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) * (C * f (2 ^ (m + 1))) := by
      rw [f_mul_comm C, f_mul_assoc]
    rw [hrearr]
    have hmul1 : (ofNatR (R := R) (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) /
        ((ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) * (C * f (2 ^ (m + 1))))
        = ((ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) * 1) /
        ((ofNatR (2 ^ (m + 1)) * ofNatR (2 ^ (m + 1))) * (C * f (2 ^ (m + 1)))) := by rw [mul_one]
    rw [hmul1, mul_div_mul_left _ 1 (C * f (2 ^ (m + 1))) hdsq_ne hCf_ne]
  rw [← hlhs] at hkraft
  have hmulC := mul_le_mul_of_nonneg_left hkraft (le_of_lt hC_pos)
  rw [← sumR_mul_left] at hmulC
  have hsimp : sumR (fun m => C * (1 / (C * f (2 ^ (m + 1))))) M
      = sumR (fun m => 1 / f (2 ^ (m + 1))) M := by
    apply sumR_congr; intro m _
    rw [mul_div_assoc]
    exact mul_div_mul_left C 1 (f (2 ^ (m + 1))) (ne_of_gt hC_pos) (ne_of_gt (hf_pos m))
  rw [hsimp] at hmulC
  exact not_le_of_lt hM hmulC

/-- Negative Resolution of Open Problem 1 (arXiv:2609.13632, Sec. 5):
    NO universal oblivious self-distance strategy achieves E[T_d] = O(d^2). -/
theorem no_universal_quadratic_strategy :
    ¬ ∃ (S : Strategy R) (C : R),
        ∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ C * (ofNatR d * ofNatR d) := by
  rintro ⟨S, C, hbound⟩
  apply general_divergent_obstruction (R := R) (fun _ => 1)
    (fun _ => zero_lt_one)
    (fun B => by
      obtain ⟨M, hM⟩ := f_nat_archimedean B
      refine ⟨M, ?_⟩
      rw [show sumR (fun _ => (1 : R) / 1) M = ofNatR M by
            simp [div_one, sumR_const, mul_one]]
      exact hM)
  exact ⟨S, C, C * (ofNatR 1 * ofNatR 1), hbound 1 (by omega),
    fun d hd T => by rw [mul_one]; exact hbound d hd T⟩

def bitLen : Nat → Nat
  | 0 => 0
  | n + 1 => bitLen ((n + 1) / 2) + 1

theorem bitLen_pow2 (m : Nat) : bitLen (2 ^ m) = m + 1 := by
  induction m with
  | zero => simp [bitLen]
  | succ k ih =>
    have hpos : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide); omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    rw [hpos, bitLen, ← hpos, hdiv, ih]

/-- Sharp Logarithmic Obstruction:
    NO universal oblivious self-distance strategy achieves E[T_d] = O(d^2 * log_2(d)). -/
theorem no_universal_d2_log_strategy :
    ¬ ∃ (S : Strategy R) (C E1 : R),
        (∀ T, H S 1 T 0 0 ≤ E1) ∧
        (∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ C * (ofNatR d * ofNatR d) * ofNatR (bitLen d)) := by
  apply general_divergent_obstruction (R := R) (fun d => ofNatR (bitLen d))
  · intro m; rw [bitLen_pow2]; exact ofNatR_pos (by omega)
  · intro B
    obtain ⟨K, hK⟩ := f_nat_archimedean (ofNatR 2 * B)
    refine ⟨2 ^ K, ?_⟩
    have h1 := harmonic_dyadic_lower_bound (R := R) K
    -- sum_{m=0}^{2^K-1} 1/(m+2) = sum_{m=0}^{2^K} 1/(m+1) - 1 >= sum_{m=0}^{2^K-1} 1/(m+1) - 1 >= K/2
    have hshift : sumR (fun m => (1 : R) / ofNatR (m + 1)) (2 ^ K) - 1
        ≤ sumR (fun m => (1 : R) / ofNatR (bitLen (2 ^ (m + 1)))) (2 ^ K) := by
      have hcongr : sumR (fun m => (1 : R) / ofNatR (bitLen (2 ^ (m + 1)))) (2 ^ K)
          = sumR (fun m => (1 : R) / ofNatR (m + 2)) (2 ^ K) :=
        sumR_congr (fun m _ => by rw [bitLen_pow2])
      rw [hcongr]
      have hsplit1 : sumR (fun m => (1 : R) / ofNatR (m + 1)) (2 ^ K + 1)
          = 1 + sumR (fun m => (1 : R) / ofNatR (m + 2)) (2 ^ K) := by
        have h := sumR_split (fun m => (1 : R) / ofNatR (m + 1)) 1 (2 ^ K)
        rw [Nat.add_comm 1 (2 ^ K)] at h
        rw [h, sumR_succ, sumR_zero, f_zero_add]
        have h11 : (1 : R) / ofNatR 1 = 1 := by simp [f_zero_add, div_one]
        rw [h11]; congr 1; apply sumR_congr; intro m _; congr 2; omega
      have hle : sumR (fun m => (1 : R) / ofNatR (m + 1)) (2 ^ K)
          ≤ sumR (fun m => (1 : R) / ofNatR (m + 1)) (2 ^ K + 1) :=
        sumR_mono (Nat.le_succ _) (fun m => le_of_lt (div_pos zero_lt_one (ofNatR_pos (n := m + 1) (by omega))))
      rw [hsplit1] at hle
      have hsub := add_le_add_right hle (-(1 : R))
      rw [f_add_comm 1, f_add_assoc, add_right_neg, add_zero] at hsub; exact hsub
    have hK2 : ofNatR (R := R) K / ofNatR 2 ≤ sumR (fun m => (1 : R) / ofNatR (bitLen (2 ^ (m + 1)))) (2 ^ K) := by
      have hsub := add_le_add_right h1 (-(1 : R))
      rw [f_add_comm 1, f_add_assoc, add_right_neg, add_zero] at hsub
      exact f_le_trans hsub hshift
    have hBlt : B < ofNatR K / ofNatR 2 := by
      rw [f_mul_comm] at hK
      have h := mul_lt_mul_of_pos_right hK (inv_pos two_pos)
      rw [f_mul_assoc, f_mul_inv_cancel two_ne_zero, mul_one] at h
      exact h
    exact lt_of_lt_of_le hBlt hK2

/-! ## Section 7: Theorem 4 — Conductance-Parametrized Upper Bound & Sharp Dichotomy -/

structure CondSeq (R : Type) [ArchField R] where
  c : Nat → R
  c0 : c 0 = 1 / ofNatR 2
  c_pos : ∀ k, 0 < c k

def piCond (C : CondSeq R) : Nat → R
  | 0 => 1
  | k + 1 => C.c k + C.c (k + 1)

def condStrategy (C : CondSeq R) : Strategy R where
  a := fun
    | 0 => 1 / ofNatR 2
    | k + 1 => C.c (k + 1) / (C.c k + C.c (k + 1))
  a0 := rfl
  a_nonneg := fun i => by
    cases i with
    | zero => exact le_of_lt half_pos
    | succ k => exact le_of_lt (div_pos (C.c_pos (k + 1)) (add_pos (C.c_pos k) (C.c_pos (k + 1))))
  a_le_one := fun i => by
    cases i with
    | zero =>
      rw [div_le_iff two_pos, f_one_mul, two_eq_one_add_one]
      have h := f_add_le_add_left zero_le_one (1 : R); rw [add_zero] at h; exact h
    | succ k =>
      rw [div_le_iff (add_pos (C.c_pos k) (C.c_pos (k + 1))), f_one_mul]
      have h := add_le_add_right (le_of_lt (C.c_pos k)) (C.c (k + 1))
      rw [f_zero_add] at h; exact h

theorem conductance_detailed_balance (C : CondSeq R) (k : Nat) :
    piCond C k * (condStrategy C).a k = C.c k ∧
    piCond C (k + 1) * (1 - (condStrategy C).a (k + 1)) = C.c k := by
  constructor
  · cases k with
    | zero => simp [piCond, condStrategy, f_one_mul, C.c0]
    | succ j =>
      simp only [piCond, condStrategy]
      exact mul_div_cancel_left (ne_of_gt (add_pos (C.c_pos j) (C.c_pos (j + 1))))
  · simp only [piCond, condStrategy]
    have hpos := add_pos (C.c_pos k) (C.c_pos (k + 1))
    rw [mul_sub, mul_one, mul_div_cancel_left (ne_of_gt hpos), add_sub_cancel]

/-- Exact alternating-path edge conductance:
    Along P = ((0,0), (1,-1), (2,0), ..., (2d-1,-1)), every edge e_k has
    exact reversible product-chain conductance c_edge(k) = c_k / 2. -/
def altPathEdgeCond (C : CondSeq R) (k : Nat) : R :=
  if k % 2 = 0 then
    (piCond C k * (condStrategy C).a k) * (piCond C 0 * (1 - bProb (condStrategy C) 0))
  else
    (piCond C k * (condStrategy C).a k) * (piCond C 1 * bProb (condStrategy C) (-1))

theorem alternating_path_conductance (C : CondSeq R) (k : Nat) :
    altPathEdgeCond C k = C.c k / ofNatR 2 := by
  unfold altPathEdgeCond
  have hdb := (conductance_detailed_balance C k).1
  split
  · rw [hdb, piCond, f_one_mul, bProb_zero, one_sub_half, mul_div_assoc, mul_one]
  · rw [hdb, show (-1 : Int) = -((1 : Nat) : Int) from rfl,
        bProb_neg_int (condStrategy C) (k := 1) (by omega),
        (conductance_detailed_balance C 0).2, C.c0, mul_div_assoc, mul_one]

/-- Exact even/odd parity mass bound on G_even:
    For any truncation radius 2N, if sum_{k=0}^{2N} c_k <= S, then
    (pi_0 + 2 * sum_{j=1}^N pi_{2j})^2 + (2 * sum_{j=0}^{N-1} pi_{2j+1})^2 <= 8 * S^2. -/
theorem even_component_total_mass (C : CondSeq R) {S : R}
    (hS : ∀ n, sumR C.c n ≤ S) (N : Nat) :
    let evenMass := piCond C 0 + ofNatR 2 * sumR (fun j => piCond C (2 * j + 2)) N
    let oddMass := ofNatR 2 * sumR (fun j => piCond C (2 * j + 1)) N
    evenMass * evenMass + oddMass * oddMass ≤ ofNatR 8 * (S * S) := by
  intro evenMass oddMass
  have hS_nn : 0 ≤ S := f_le_trans (f_le_refl 0) (hS 0)
  have heven_all : ∀ n, piCond C 0 + ofNatR 2 * sumR (fun j => piCond C (2 * j + 2)) n
      = ofNatR 2 * sumR C.c (2 * n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [sumR_zero, mul_zero, add_zero, Nat.mul_zero, Nat.zero_add,
                 sumR_succ, f_zero_add, piCond, C.c0]
      exact (mul_div_cancel_left two_ne_zero).symm
    | succ r ih =>
      rw [sumR_succ, f_left_distrib, ← f_add_assoc, ih]
      have hidx : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
      have hp1 : piCond C (2 * r + 2) = C.c (2 * r + 1) + C.c (2 * r + 2) := rfl
      rw [hp1, f_left_distrib, ← f_add_assoc]
      conv => rhs; rw [hidx, sumR_succ, sumR_succ, f_left_distrib, f_left_distrib]
  have hodd_all : ∀ n, ofNatR 2 * sumR (fun j => piCond C (2 * j + 1)) n
      = ofNatR 2 * sumR C.c (2 * n) := by
    intro n
    induction n with
    | zero => simp [mul_zero]
    | succ r ih =>
      rw [sumR_succ, f_left_distrib, ih]
      have hidx : 2 * (r + 1) = 2 * r + 2 := by omega
      rw [hidx, sumR_succ, sumR_succ, f_left_distrib, f_left_distrib]
      have hp1 : piCond C (2 * r + 1) = C.c (2 * r) + C.c (2 * r + 1) := rfl
      rw [hp1, f_left_distrib, f_add_assoc]
  have heven_eq : evenMass = ofNatR 2 * sumR C.c (2 * N + 1) := heven_all N
  have hodd_eq : oddMass = ofNatR 2 * sumR C.c (2 * N) := hodd_all N
  have heven_le : evenMass ≤ ofNatR 2 * S := by
    rw [heven_eq]; exact mul_le_mul_of_nonneg_left (hS _) (le_of_lt two_pos)
  have hodd_le : oddMass ≤ ofNatR 2 * S := by
    rw [hodd_eq]; exact mul_le_mul_of_nonneg_left (hS _) (le_of_lt two_pos)
  have heven_nn : 0 ≤ evenMass := by
    rw [heven_eq]; exact f_mul_nonneg (le_of_lt two_pos) (sumR_nonneg (fun k _ => le_of_lt (C.c_pos k)))
  have hodd_nn : 0 ≤ oddMass := by
    rw [hodd_eq]; exact f_mul_nonneg (le_of_lt two_pos) (sumR_nonneg (fun k _ => le_of_lt (C.c_pos k)))
  have hsq_e : evenMass * evenMass ≤ ofNatR 4 * (S * S) := by
    have h := mul_le_mul heven_le heven_le heven_nn (f_mul_nonneg (le_of_lt two_pos) hS_nn)
    have hr : (ofNatR 2 * S) * (ofNatR 2 * S) = ofNatR 4 * (S * S) := by
      rw [f_mul_assoc, ← f_mul_assoc S (ofNatR 2) S, f_mul_comm S (ofNatR 2),
          f_mul_assoc (ofNatR 2) S S, ← f_mul_assoc, ← ofNatR_mul]
    rw [hr] at h; exact h
  have hsq_o : oddMass * oddMass ≤ ofNatR 4 * (S * S) := by
    have h := mul_le_mul hodd_le hodd_le hodd_nn (f_mul_nonneg (le_of_lt two_pos) hS_nn)
    have hr : (ofNatR 2 * S) * (ofNatR 2 * S) = ofNatR 4 * (S * S) := by
      rw [f_mul_assoc, ← f_mul_assoc S (ofNatR 2) S, f_mul_comm S (ofNatR 2),
          f_mul_assoc (ofNatR 2) S S, ← f_mul_assoc, ← ofNatR_mul]
    rw [hr] at h; exact h
  have hsum := add_le_add hsq_e hsq_o
  have h8 : ofNatR 4 * (S * S) + ofNatR 4 * (S * S) = ofNatR 8 * (S * S) := by
    rw [← right_distrib, ← ofNatR_add]
  rw [h8] at hsum; exact hsum

/-! ### Explicit General Summable-f & Dyadic Telescoping Strategies -/

theorem bitLen_block {m i : Nat} (hi : i < 2 ^ m) : bitLen (2 ^ m + i) = m + 1 := by
  induction m generalizing i with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; simp [bitLen]
  | succ k ih =>
    have hpos : 2 ^ (k + 1) + i = (2 ^ (k + 1) + i - 1) + 1 := by
      have : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by decide); omega
    have hdiv : (2 ^ (k + 1) + i) / 2 = 2 ^ k + i / 2 := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hi2 : i / 2 < 2 ^ k := by
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [hpos, bitLen, ← hpos, hdiv, ih hi2]

theorem bitLen_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ bitLen k := by
  cases k with
  | zero => omega
  | succ n => simp [bitLen]

def genCond (f : Nat → R) (hf_pos : ∀ m, 0 < f (2 ^ (m + 1))) : CondSeq R where
  c := fun
    | 0 => 1 / ofNatR 2
    | k + 1 =>
      let m := bitLen (k + 1)
      1 / (ofNatR (2 ^ (m - 1)) * f (2 ^ m))
  c0 := rfl
  c_pos := fun k => by
    cases k with
    | zero => exact half_pos
    | succ j =>
      dsimp only
      have hm : 1 ≤ bitLen (j + 1) := bitLen_pos (Nat.succ_pos j)
      have hm1 : bitLen (j + 1) = (bitLen (j + 1) - 1) + 1 := by omega
      apply div_pos zero_lt_one (mul_pos (ofNatR_pos (Nat.pow_pos (by decide))) _)
      rw [hm1]; exact hf_pos (bitLen (j + 1) - 1)

theorem genCond_block_sum (f : Nat → R) (hf_pos : ∀ m, 0 < f (2 ^ (m + 1))) (M : Nat) :
    sumR (genCond f hf_pos).c (2 ^ M) = 1 / ofNatR 2 + sumR (fun m => 1 / f (2 ^ (m + 1))) M := by
  induction M with
  | zero =>
    simp [Nat.pow_zero, f_zero_add, add_zero, genCond]
  | succ r ih =>
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by omega
    rw [hpow, sumR_split, ih, sumR_succ, f_add_assoc]
    congr 1; congr 1
    have hcongr : sumR (fun i => (genCond f hf_pos).c (2 ^ r + i)) (2 ^ r)
        = sumR (fun _ => 1 / (ofNatR (2 ^ r) * f (2 ^ (r + 1)))) (2 ^ r) := by
      apply sumR_congr; intro i hi
      have hpos : 2 ^ r + i = (2 ^ r + i - 1) + 1 := by
        have : 1 ≤ 2 ^ r := Nat.pow_pos (by decide); omega
      conv => lhs; rw [hpos]
      dsimp only [genCond]
      rw [← hpos, bitLen_block hi]
      simp
    rw [hcongr, sumR_const, mul_div_assoc]
    exact mul_div_mul_left (ofNatR (2 ^ r)) 1 (f (2 ^ (r + 1)))
      (ne_of_gt (ofNatR_pos (Nat.pow_pos (by decide))))
      (ne_of_gt (hf_pos r))

theorem genCond_total_conductance_bound (f : Nat → R) (hf_pos : ∀ m, 0 < f (2 ^ (m + 1)))
    {B : R} (hB : ∀ M, sumR (fun m => 1 / f (2 ^ (m + 1))) M ≤ B) (n : Nat) :
    sumR (genCond f hf_pos).c n ≤ 1 / ofNatR 2 + B := by
  have hle : n ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by omega
      have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
      omega
  have h1 := sumR_mono hle (fun k => le_of_lt ((genCond f hf_pos).c_pos k))
  rw [genCond_block_sum] at h1
  exact f_le_trans h1 (f_add_le_add_left (hB n) (1 / ofNatR 2))

theorem inv_div_one {a : R} (ha : 0 < a) : (1 : R) / (1 / a) = a := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have h1a0 : (1 / a : R) ≠ 0 := ne_of_gt (div_pos zero_lt_one ha)
  apply mul_right_cancel h1a0
  rw [div_mul_cancel h1a0, mul_div_cancel_left ha0]

/-- General Summable-f Path Resistance Bound:
    If f is positive, non-decreasing on powers of 2, and sum_{m>=1} 1/f(2^m) <= B,
    then for S = 1/2 + B and any d >= 1 with 2*d - 1 <= 2^M:
      sum_{k=0}^{2d-2} 1 / c_k <= 2 + (1/3) * (2^M)^2 * f(2^M) <= 2 + (2^M)^2 * f(2^M),
    so the alternating-path effective resistance bound 16 S^2 sum_{k=0}^{2d-2} 1/c_k
    satisfies 16 S^2 sum_{k=0}^{2d-2} 1/c_k <= 32 S^2 + 16 S^2 (2^M)^2 f(2^M) = O(d^2 f(4d)). -/
theorem general_summable_f_resistance_bound (f : Nat → R)
    (hf_pos : ∀ m, 0 < f (2 ^ (m + 1)))
    (hf_mono : ∀ m1 m2, m1 ≤ m2 → f (2 ^ (m1 + 1)) ≤ f (2 ^ (m2 + 1)))
    {d M : Nat} (_hd : 1 ≤ d) (hM : 2 * d - 1 ≤ 2 ^ M) :
    sumR (fun k => 1 / (genCond f hf_pos).c k) (2 * d - 1)
      ≤ ofNatR 2 + (ofNatR (2 ^ M) * ofNatR (2 ^ M)) * f (2 ^ (M + 1)) := by
  have hmono := sumR_mono hM (fun k => le_of_lt (div_pos zero_lt_one ((genCond f hf_pos).c_pos k)))
  have hblock : ∀ K, sumR (fun k => 1 / (genCond f hf_pos).c k) (2 ^ K)
      ≤ ofNatR 2 + (ofNatR (2 ^ K) * ofNatR (2 ^ K)) * f (2 ^ (K + 1)) := by
    intro K
    induction K with
    | zero =>
      simp only [Nat.pow_zero, sumR_succ, sumR_zero, f_zero_add, genCond]
      rw [inv_div_one two_pos]
      have hnn : 0 ≤ (ofNatR 1 * ofNatR 1) * f (2 ^ 1) :=
        f_mul_nonneg (f_mul_nonneg (ofNatR_nonneg 1) (ofNatR_nonneg 1)) (le_of_lt (hf_pos 0))
      have h := f_add_le_add_left hnn (ofNatR 2)
      rw [add_zero] at h; exact h
    | succ r ih =>
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by omega
      rw [hpow, sumR_split]
      have htail : sumR (fun i => 1 / (genCond f hf_pos).c (2 ^ r + i)) (2 ^ r)
          = (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1)) := by
        have hcongr : sumR (fun i => 1 / (genCond f hf_pos).c (2 ^ r + i)) (2 ^ r)
            = sumR (fun _ => ofNatR (2 ^ r) * f (2 ^ (r + 1))) (2 ^ r) := by
          apply sumR_congr; intro i hi
          have hpos : 2 ^ r + i = (2 ^ r + i - 1) + 1 := by
            have : 1 ≤ 2 ^ r := Nat.pow_pos (by decide); omega
          conv => lhs; rw [hpos]
          dsimp only [genCond]
          rw [← hpos, bitLen_block hi]
          simp only [Nat.add_sub_cancel]
          exact inv_div_one (mul_pos (ofNatR_pos (Nat.pow_pos (by decide))) (hf_pos r))
        rw [hcongr, sumR_const, f_mul_assoc]
      rw [htail]
      have hcomb : sumR (fun k => 1 / (genCond f hf_pos).c k) (2 ^ r) +
          (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1))
          ≤ ofNatR 2 + ((ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1)) +
              (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1))) := by
        have h := add_le_add ih (f_le_refl ((ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1))))
        rw [f_add_assoc] at h; exact h
      have h2sq : (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1)) +
          (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1))
          ≤ (ofNatR (2 ^ (r + 1)) * ofNatR (2 ^ (r + 1))) * f (2 ^ (r + 2)) := by
        have hf_le : f (2 ^ (r + 1)) ≤ f (2 ^ (r + 2)) := hf_mono r (r + 1) (Nat.le_succ r)
        have hsq_nn : 0 ≤ ofNatR (R := R) (2 ^ r) * ofNatR (2 ^ r) :=
          f_mul_nonneg (ofNatR_nonneg _) (ofNatR_nonneg _)
        have h2f : (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1)) +
            (ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 1))
            ≤ (ofNatR (2 ^ r) * ofNatR (2 ^ r) + ofNatR (2 ^ r) * ofNatR (2 ^ r)) * f (2 ^ (r + 2)) := by
          rw [right_distrib]
          exact add_le_add (mul_le_mul_of_nonneg_left hf_le hsq_nn)
                           (mul_le_mul_of_nonneg_left hf_le hsq_nn)
        have hcoef : ofNatR (R := R) (2 ^ r) * ofNatR (2 ^ r) + ofNatR (2 ^ r) * ofNatR (2 ^ r)
            ≤ ofNatR (2 ^ (r + 1)) * ofNatR (2 ^ (r + 1)) := by
          rw [← ofNatR_mul, ← ofNatR_add, ← ofNatR_mul]
          apply ofNatR_le_ofNatR
          have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hp]
          have hsq : (2 * 2 ^ r) * (2 * 2 ^ r) = 4 * (2 ^ r * 2 ^ r) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (2 ^ r) 2 (2 ^ r), Nat.mul_comm (2 ^ r) 2,
                Nat.mul_assoc 2 (2 ^ r) (2 ^ r), ← Nat.mul_assoc]
          omega
        exact f_le_trans h2f (mul_le_mul_of_nonneg_right hcoef (le_of_lt (hf_pos (r + 1))))
      rw [← hpow]
      exact f_le_trans hcomb (f_add_le_add_left h2sq (ofNatR 2))
  exact f_le_trans hmono (hblock M)

/-- Explicit Rational Dyadic Telescoping Strategy:
    f(d) = bitLen(d) * (bitLen(d) + 1) so on block 2^m, f(2^(m+1)) = (m+2)(m+3) — or even cleaner,
    f(d) = (bitLen(d) - 1) * bitLen(d) on 2^(m+1) giving (m+1)(m+2),
    so sum_{m=0}^{M-1} 1/((m+1)(m+2)) = 1 - 1/(M+1) <= 1, giving exact S <= 3/2! -/
def dyadF (d : Nat) : R :=
  ofNatR (bitLen d - 1) * ofNatR (bitLen d)

theorem dyadF_pow2 (m : Nat) :
    dyadF (R := R) (2 ^ (m + 1)) = ofNatR (m + 1) * ofNatR (m + 2) := by
  unfold dyadF; rw [bitLen_pow2]; simp

theorem dyadF_pos (m : Nat) : (0 : R) < dyadF (2 ^ (m + 1)) := by
  rw [dyadF_pow2]; exact mul_pos (ofNatR_pos (by omega)) (ofNatR_pos (by omega))

theorem dyadF_mono (m1 m2 : Nat) (h : m1 ≤ m2) :
    dyadF (R := R) (2 ^ (m1 + 1)) ≤ dyadF (2 ^ (m2 + 1)) := by
  rw [dyadF_pow2, dyadF_pow2]
  exact mul_le_mul (ofNatR_le_ofNatR (by omega)) (ofNatR_le_ofNatR (by omega))
    (ofNatR_nonneg _) (ofNatR_nonneg _)

theorem telescoping_sum (M : Nat) :
    sumR (fun m => 1 / (ofNatR (m + 1) * ofNatR (m + 2))) M = (1 : R) - 1 / ofNatR (M + 1) := by
  induction M with
  | zero => simp [f_zero_add, div_one, sub_self]
  | succ k ih =>
    rw [sumR_succ, ih]
    have h1 : (ofNatR (k + 1) : R) ≠ 0 := ne_of_gt (ofNatR_pos (by omega))
    have h2 : (ofNatR (k + 2) : R) ≠ 0 := ne_of_gt (ofNatR_pos (by omega))
    have hterm : (1 : R) / (ofNatR (k + 1) * ofNatR (k + 2))
        = 1 / ofNatR (k + 1) - 1 / ofNatR (k + 2) := by
      apply mul_right_cancel (mul_ne_zero h1 h2)
      rw [div_mul_cancel (mul_ne_zero h1 h2), sub_mul]
      rw [f_mul_comm (ofNatR (k + 1)) (ofNatR (k + 2)),
          ← f_mul_assoc (1 / ofNatR (k + 2)) (ofNatR (k + 2)) (ofNatR (k + 1)),
          div_mul_cancel h2, f_one_mul]
      rw [f_mul_comm (ofNatR (k + 2)) (ofNatR (k + 1)),
          ← f_mul_assoc (1 / ofNatR (k + 1)) (ofNatR (k + 1)) (ofNatR (k + 2)),
          div_mul_cancel h1, f_one_mul]
      rw [ofNatR_succ (k + 1), f_add_comm (ofNatR (k + 1)) 1, add_sub_cancel]
    rw [hterm]
    simp only [sub_eq_add_neg]
    rw [f_add_assoc, ← f_add_assoc (-(1 / ofNatR (k + 1))) (1 / ofNatR (k + 1)),
        f_add_left_neg, f_zero_add]

theorem dyadic_telescoping_conductance_bound (n : Nat) :
    sumR (genCond (dyadF (R := R)) dyadF_pos).c n ≤ ofNatR 3 / ofNatR 2 := by
  have hB : ∀ M, sumR (fun m => 1 / dyadF (R := R) (2 ^ (m + 1))) M ≤ 1 := by
    intro M
    have hcongr : sumR (fun m => 1 / dyadF (R := R) (2 ^ (m + 1))) M
        = sumR (fun m => 1 / (ofNatR (m + 1) * ofNatR (m + 2))) M :=
      sumR_congr (fun m _ => by rw [dyadF_pow2])
    rw [hcongr, telescoping_sum]
    have h := f_add_le_add_left (neg_nonpos_of_nonneg (le_of_lt (div_pos zero_lt_one (ofNatR_pos (n := M + 1) (by omega))))) (1 : R)
    rw [add_zero] at h; exact h
  have h := genCond_total_conductance_bound (dyadF (R := R)) dyadF_pos hB n
  have h32 : (1 / ofNatR 2 : R) + 1 = ofNatR 3 / ofNatR 2 := by
    apply mul_right_cancel two_ne_zero
    rw [right_distrib, div_mul_cancel two_ne_zero, div_mul_cancel two_ne_zero, f_one_mul]
    simp [ofNatR_succ, f_add_comm]
  rw [h32] at h; exact h

theorem dyadic_telescoping_resistance_bound {d M : Nat} (hd : 1 ≤ d) (hM : 2 * d - 1 ≤ 2 ^ M) :
    ofNatR 16 * ((ofNatR 3 / ofNatR 2) * (ofNatR 3 / ofNatR 2)) *
      sumR (fun k => 1 / (genCond (dyadF (R := R)) dyadF_pos).c k) (2 * d - 1)
    ≤ ofNatR 72 + ofNatR 36 * (ofNatR (2 ^ M) * ofNatR (2 ^ M)) * (ofNatR (M + 1) * ofNatR (M + 2)) := by
  have hcoef : ofNatR (R := R) 16 * ((ofNatR 3 / ofNatR 2) * (ofNatR 3 / ofNatR 2)) = ofNatR 36 := by
    rw [div_mul_div (ofNatR 3) (ofNatR 2) (ofNatR 3) (ofNatR 2) two_ne_zero two_ne_zero]
    rw [← ofNatR_mul, ← ofNatR_mul]
    apply mul_right_cancel (ne_of_gt (ofNatR_pos (n := 4) (by decide)))
    rw [f_mul_assoc, div_mul_cancel (ne_of_gt (ofNatR_pos (n := 4) (by decide)))]
    rw [← ofNatR_mul, ← ofNatR_mul]
  rw [hcoef]
  have hres := general_summable_f_resistance_bound (dyadF (R := R)) dyadF_pos dyadF_mono hd hM
  rw [dyadF_pow2] at hres
  have hmul := mul_le_mul_of_nonneg_left hres (ofNatR_nonneg 36)
  rw [f_left_distrib, ← ofNatR_mul, ← f_mul_assoc] at hmul
  exact hmul

end FieldBasics

/-! ## Section 8: Non-Vacuity — Concrete `ArchField` Model `RatQ` (Exact Rationals) -/

structure RatRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def RatEquiv (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def RatQ : Type := Quot RatEquiv

namespace RatQ

def mk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quot.mk RatEquiv ⟨n, d, hd⟩

private theorem equiv_refl (a : RatRaw) : RatEquiv a a := rfl
private theorem equiv_symm {a b : RatRaw} (h : RatEquiv a b) : RatEquiv b a := h.symm
private theorem equiv_trans {a b c : RatRaw} (h1 : RatEquiv a b) (h2 : RatEquiv b c) : RatEquiv a c := by
  unfold RatEquiv at *
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  have hbpos := b.den_pos
  exact Int.eq_of_mul_eq_mul_right (by omega) hmul

private theorem exact_equiv {a b : RatRaw} (h : Quot.mk RatEquiv a = Quot.mk RatEquiv b) : RatEquiv a b := by
  let S : Setoid RatRaw := ⟨RatEquiv, ⟨equiv_refl, @equiv_symm, @equiv_trans⟩⟩
  exact Quotient.exact (s := S) h

private def addRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def negRaw (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

private def mulRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def invRaw (a : RatRaw) : RatRaw :=
  if h : a.num > 0 then ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if h' : a.num < 0 then ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

private def leRaw (a b : RatRaw) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private theorem add_resp {a a' b b' : RatRaw} (ha : RatEquiv a a') (hb : RatEquiv b b') :
    RatEquiv (addRaw a b) (addRaw a' b') := by
  unfold RatEquiv addRaw at *; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
      = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
      _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
      _ = a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
      = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    calc b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int))
        = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
      _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
      _ = b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
  rw [h1, h2]

private theorem mul_resp {a a' b b' : RatRaw} (ha : RatEquiv a a') (hb : RatEquiv b b') :
    RatEquiv (mulRaw a b) (mulRaw a' b') := by
  unfold RatEquiv mulRaw at *; dsimp only
  rw [Int.natCast_mul, Int.natCast_mul]
  calc a.num * b.num * ((a'.den : Int) * (b'.den : Int))
      = (a.num * (a'.den : Int)) * (b.num * (b'.den : Int)) := by ac_rfl
    _ = (a'.num * (a.den : Int)) * (b'.num * (b.den : Int)) := by rw [ha, hb]
    _ = a'.num * b'.num * ((a.den : Int) * (b.den : Int)) := by ac_rfl

private theorem neg_resp {a a' : RatRaw} (ha : RatEquiv a a') : RatEquiv (negRaw a) (negRaw a') := by
  unfold RatEquiv negRaw at *; dsimp only
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem inv_resp {a a' : RatRaw} (ha : RatEquiv a a') : RatEquiv (invRaw a) (invRaw a') := by
  unfold RatEquiv invRaw at *
  have hda0 := a.den_pos
  have hda'0 := a'.den_pos
  have hda : (0 : Int) < (a.den : Int) := by omega
  have hda' : (0 : Int) < (a'.den : Int) := by omega
  by_cases h1 : a.num > 0
  · have h1' : a'.num > 0 := by
      have : a'.num * (a.den : Int) > 0 := by rw [← ha]; exact Int.mul_pos h1 hda'
      by_cases hn : a'.num ≤ 0
      · have : a'.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hn (by omega)
        omega
      · omega
    simp only [h1, h1', ↓reduceDIte]
    have ha1 : (a.num.natAbs : Int) = a.num := by omega
    have ha2 : (a'.num.natAbs : Int) = a'.num := by omega
    rw [ha1, ha2, Int.mul_comm (a.den : Int), Int.mul_comm (a'.den : Int), ha]
  · by_cases h2 : a.num < 0
    · have h1' : ¬ (a'.num > 0) := by
        intro hp
        have : a'.num * (a.den : Int) > 0 := Int.mul_pos hp hda
        have : a.num * (a'.den : Int) < 0 := Int.mul_neg_of_neg_of_pos h2 hda'
        omega
      have h2' : a'.num < 0 := by
        have : a'.num * (a.den : Int) < 0 := by rw [← ha]; exact Int.mul_neg_of_neg_of_pos h2 hda'
        by_cases hn : a'.num ≥ 0
        · have : a'.num * (a.den : Int) ≥ 0 := Int.mul_nonneg hn (by omega)
          omega
        · omega
      simp only [h1, h2, h1', h2', ↓reduceDIte]
      have ha1 : (a.num.natAbs : Int) = -a.num := by omega
      have ha2 : (a'.num.natAbs : Int) = -a'.num := by omega
      rw [ha1, ha2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (a.den : Int), Int.mul_comm (a'.den : Int), ha]
    · have hz : a.num = 0 := by omega
      have hz' : a'.num = 0 := by
        rw [hz, Int.zero_mul] at ha
        have hne : (a.den : Int) ≠ 0 := by omega
        exact Int.eq_of_mul_eq_mul_right hne (by rw [← ha, Int.zero_mul])
      have h1' : ¬ (a'.num > 0) := by omega
      have h2' : ¬ (a'.num < 0) := by omega
      simp [h1, h2, h1', h2']

private theorem le_resp {a a' b b' : RatRaw} (ha : RatEquiv a a') (hb : RatEquiv b b') :
    leRaw a b = leRaw a' b' := by
  apply propext
  unfold leRaw RatEquiv at *
  have hda := a.den_pos; have hdb := b.den_pos; have hda' := a'.den_pos; have hdb' := b'.den_pos
  constructor <;> intro hle
  · have hmul : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
        ≤ (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
      have hL : (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
        calc (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int))
            = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
          _ = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [← ha]
          _ = (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by ac_rfl
      have hR : (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
          = (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
        calc (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int))
            = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
          _ = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [← hb]
          _ = (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by ac_rfl
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega) (by omega))
    have hpos : (0 : Int) < (a.den : Int) * (b.den : Int) := Int.mul_pos (by omega) (by omega)
    by_cases h : a'.num * (b'.den : Int) ≤ b'.num * (a'.den : Int)
    · exact h
    · exfalso
      have hgt : b'.num * (a'.den : Int) < a'.num * (b'.den : Int) := by omega
      have := Int.mul_lt_mul_of_pos_right hgt hpos
      omega
  · have hmul : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
        ≤ (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int)) := by
      have hL : (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
          = (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
        calc (a.num * (b.den : Int)) * ((a'.den : Int) * (b'.den : Int))
            = (a.num * (a'.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by ac_rfl
          _ = (a'.num * (a.den : Int)) * ((b.den : Int) * (b'.den : Int)) := by rw [ha]
          _ = (a'.num * (b'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      have hR : (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
          = (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
        calc (b.num * (a.den : Int)) * ((a'.den : Int) * (b'.den : Int))
            = (b.num * (b'.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by ac_rfl
          _ = (b'.num * (b.den : Int)) * ((a.den : Int) * (a'.den : Int)) := by rw [hb]
          _ = (b'.num * (a'.den : Int)) * ((a.den : Int) * (b.den : Int)) := by ac_rfl
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_right hle (Int.mul_nonneg (by omega) (by omega))
    have hpos : (0 : Int) < (a'.den : Int) * (b'.den : Int) := Int.mul_pos (by omega) (by omega)
    by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
    · exact h
    · exfalso
      have hgt : b.num * (a.den : Int) < a.num * (b.den : Int) := by omega
      have := Int.mul_lt_mul_of_pos_right hgt hpos
      omega

private def qLift₂.{u} {α : Sort u} (f : RatRaw → RatRaw → α)
    (h : ∀ a₁ a₂ b₁ b₂, RatEquiv a₁ a₂ → RatEquiv b₁ b₂ → f a₁ b₁ = f a₂ b₂) :
    RatQ → RatQ → α :=
  Quot.lift
    (fun a => Quot.lift (f a) (fun _ _ hb => h a a _ _ (equiv_refl a) hb))
    (fun a₁ a₂ ha => funext fun q =>
      Quot.ind (β := fun q => Quot.lift (f a₁) (fun _ _ hb => h a₁ a₁ _ _ (equiv_refl a₁) hb) q =
                              Quot.lift (f a₂) (fun _ _ hb => h a₂ a₂ _ _ (equiv_refl a₂) hb) q)
        (fun b => h a₁ a₂ b b ha (equiv_refl b)) q)

def qZero : RatQ := mk 0 1 Nat.zero_lt_one
def qOne : RatQ := mk 1 1 Nat.zero_lt_one
def qAdd : RatQ → RatQ → RatQ :=
  qLift₂ (fun a b => Quot.mk RatEquiv (addRaw a b)) (fun _ _ _ _ ha hb => Quot.sound (add_resp ha hb))
def qNeg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk RatEquiv (negRaw a)) (fun _ _ h => Quot.sound (neg_resp h))
def qMul : RatQ → RatQ → RatQ :=
  qLift₂ (fun a b => Quot.mk RatEquiv (mulRaw a b)) (fun _ _ _ _ ha hb => Quot.sound (mul_resp ha hb))
def qInv : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk RatEquiv (invRaw a)) (fun _ _ h => Quot.sound (inv_resp h))
def qLe : RatQ → RatQ → Prop :=
  qLift₂ leRaw (fun _ _ _ _ ha hb => le_resp ha hb)
def qLt (a b : RatQ) : Prop := qLe a b ∧ ¬ qLe b a

instance instArchFieldRatQ : ArchField RatQ where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound; unfold RatEquiv addRaw; dsimp only
    simp only [Int.natCast_mul, Int.add_mul, Int.add_assoc]
    congr 1; · ac_rfl
    · congr 1 <;> ac_rfl
  add_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound; unfold RatEquiv addRaw; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.add_comm (x.num * y.den), Int.mul_comm (y.den : Int) (x.den : Int)]
  zero_add := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound; unfold RatEquiv addRaw; dsimp only; simp
  add_left_neg := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound; unfold RatEquiv addRaw negRaw; dsimp only
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound; unfold RatEquiv mulRaw; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]; ac_rfl
  mul_comm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    apply Quot.sound; unfold RatEquiv mulRaw; dsimp only
    rw [Int.natCast_mul, Int.natCast_mul]; ac_rfl
  one_mul := by
    intro a
    induction a using Quot.ind with | _ x =>
    apply Quot.sound; unfold RatEquiv mulRaw; dsimp only; simp
  left_distrib := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    apply Quot.sound; unfold RatEquiv mulRaw addRaw; dsimp only
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl
  zero_ne_one := fun h => by
    have he := exact_equiv h; unfold RatEquiv at he; dsimp only at he; omega
  mul_inv_cancel := by
    intro a
    induction a using Quot.ind with | _ x =>
    intro hne
    have hx0 : x.num ≠ 0 := by
      intro hz; apply hne; apply Quot.sound; unfold RatEquiv; dsimp only; rw [hz]; simp
    apply Quot.sound; unfold RatEquiv mulRaw invRaw; dsimp only
    by_cases hp : x.num > 0
    · simp only [hp, ↓reduceDIte, Int.natCast_mul, Int.natCast_one, Int.one_mul]
      have ha : (x.num.natAbs : Int) = x.num := by omega
      rw [ha, Int.mul_one, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte, Int.natCast_mul, Int.natCast_one, Int.one_mul]
      have ha : (x.num.natAbs : Int) = -x.num := by omega
      rw [ha, Int.mul_neg, Int.mul_neg, Int.mul_one, Int.mul_comm]
  le_refl := by
    intro a
    induction a using Quot.ind with | _ x =>
    exact Int.le_refl _
  le_trans := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    intro h1 h2
    change leRaw x y at h1
    change leRaw y z at h2
    change leRaw x z
    unfold leRaw at *
    have hdx := x.den_pos; have hdy := y.den_pos; have hdz := z.den_pos
    have hmul : (x.num * (z.den : Int)) * (y.den : Int) ≤ (z.num * (x.den : Int)) * (y.den : Int) := by
      have h1' := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (z.den : Int))
      have h2' := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ (x.den : Int))
      have ha : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by ac_rfl
      have hb : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by ac_rfl
      have hc : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by ac_rfl
      rw [ha, hb] at h1'; rw [hc] at h2'
      exact Int.le_trans h1' h2'
    by_cases h : x.num * (z.den : Int) ≤ z.num * (x.den : Int)
    · exact h
    · exfalso; have hgt : z.num * (x.den : Int) < x.num * (z.den : Int) := by omega
      have := Int.mul_lt_mul_of_pos_right hgt (by omega : (0 : Int) < (y.den : Int))
      omega
  le_antisymm := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    intro h1 h2
    change leRaw x y at h1
    change leRaw y x at h2
    apply Quot.sound; unfold RatEquiv leRaw at *; omega
  le_total := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    change leRaw x y ∨ leRaw y x
    unfold leRaw; omega
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b c
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    induction c using Quot.ind with | _ z =>
    intro h
    change leRaw x y at h
    change leRaw (addRaw z x) (addRaw z y)
    unfold leRaw addRaw at *; dsimp only
    have hdz := z.den_pos
    rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
    have hcomm : z.num * (x.den : Int) * ((z.den : Int) * (y.den : Int))
        = z.num * (y.den : Int) * ((z.den : Int) * (x.den : Int)) := by ac_rfl
    rw [hcomm]
    apply Int.add_le_add_left
    have hL : x.num * (z.den : Int) * ((z.den : Int) * (y.den : Int))
        = (x.num * (y.den : Int)) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    have hR : y.num * (z.den : Int) * ((z.den : Int) * (x.den : Int))
        = (y.num * (x.den : Int)) * ((z.den : Int) * (z.den : Int)) := by ac_rfl
    rw [hL, hR]
    exact Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (by omega) (by omega))
  mul_nonneg := by
    intro a b
    induction a using Quot.ind with | _ x =>
    induction b using Quot.ind with | _ y =>
    intro hx hy
    change leRaw ⟨0, 1, Nat.zero_lt_one⟩ x at hx
    change leRaw ⟨0, 1, Nat.zero_lt_one⟩ y at hy
    change leRaw ⟨0, 1, Nat.zero_lt_one⟩ (mulRaw x y)
    unfold leRaw mulRaw at *; dsimp only at *
    simp only [Int.natCast_one, Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_nonneg hx hy
  nat_archimedean := by
    intro a
    induction a using Quot.ind with | _ x =>
    have hnat : ∀ n : Nat, (Nat.rec qZero (fun _ acc => qAdd acc qOne) n) = mk (n : Int) 1 Nat.zero_lt_one := by
      intro n; induction n with
      | zero => rfl
      | succ k ih =>
        show qAdd _ qOne = _
        rw [ih]; apply Quot.sound; unfold RatEquiv addRaw; dsimp only; omega
    refine ⟨x.num.natAbs + 1, ?_⟩
    suffices h : qLt (mk x.num x.den x.den_pos) (mk ((x.num.natAbs + 1 : Nat) : Int) 1 Nat.zero_lt_one) by
      rw [← hnat (x.num.natAbs + 1)] at h; exact h
    show leRaw x ⟨((x.num.natAbs + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ ∧
         ¬ leRaw ⟨((x.num.natAbs + 1 : Nat) : Int), 1, Nat.zero_lt_one⟩ x
    unfold leRaw; dsimp only
    have hxd : (1 : Int) ≤ (x.den : Int) := by have := x.den_pos; omega
    have hlt : x.num < ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
      have h1 : x.num < ((x.num.natAbs + 1 : Nat) : Int) := by omega
      have h2 : ((x.num.natAbs + 1 : Nat) : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int) * (x.den : Int) := by
        have := Int.mul_le_mul_of_nonneg_left hxd (by omega : (0 : Int) ≤ ((x.num.natAbs + 1 : Nat) : Int))
        rw [Int.mul_one] at this; exact this
      omega
    omega

end RatQ

/-- Concrete Rational Instantiation (Non-Vacuity Witness):
    Instantiates the negative resolution of Open Problem 1 and sharp d^2 log d obstruction
    over the concrete rational field RatQ. -/
theorem no_universal_quadratic_strategy_RatQ :
    ¬ ∃ (S : Strategy RatQ) (C : RatQ),
        ∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ C * (ofNatR d * ofNatR d) :=
  no_universal_quadratic_strategy

theorem no_universal_d2_log_strategy_RatQ :
    ¬ ∃ (S : Strategy RatQ) (C E1 : RatQ),
        (∀ T, H S 1 T 0 0 ≤ E1) ∧
        (∀ d, 1 ≤ d → ∀ T, H S d T 0 0 ≤ C * (ofNatR d * ofNatR d) * ofNatR (bitLen d)) :=
  no_universal_d2_log_strategy

#print axioms finite_all_d_implies_open_unit_interval
#print axioms invariant_mass_bound
#print axioms distance_lower_bound
#print axioms dyadic_kraft_cauchy_schwarz
#print axioms general_divergent_obstruction
#print axioms no_universal_quadratic_strategy
#print axioms no_universal_d2_log_strategy
#print axioms conductance_detailed_balance
#print axioms alternating_path_conductance
#print axioms even_component_total_mass
#print axioms dyadic_telescoping_conductance_bound
#print axioms dyadic_telescoping_resistance_bound
#print axioms general_summable_f_resistance_bound
#print axioms no_universal_quadratic_strategy_RatQ
#print axioms no_universal_d2_log_strategy_RatQ

end ObliviousRendezvousLine

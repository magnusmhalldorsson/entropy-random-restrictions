import History

/-!
# Lemma 3, summing over target symbols

Cells are indexed by C with a specified owner block. The alphabet may be
padded by symbols that occur with probability zero. The maximum used below
is taken over free sets only, after expectation over the pinned values.
-/
noncomputable section
namespace Block
open EntropyBridge Finset LocalComparison

variable {Ω B A C : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {ρ π : Ω → ℝ} {v : B → Ω → A} {U : Finset B} {i : B}

structure Cells (B A C : Type*) [DecidableEq B] where
  owner : C → B
  letters : C → Finset A
  active : Finset B → Finset C
  free : ∀ U d, d ∈ active U → owner d ∈ U
  unique : ∀ c d, owner c = owner d → ∀ a ∈ letters c, a ∈ letters d → c = d

variable (D : Cells B A C)

def tag (U : Finset B) (j : B) (d : C) : Prop :=
  d ∈ D.active U ∧ D.owner d = j

instance tagDecidable (U : Finset B) (j : B) (d : C) : Decidable (tag D U j d) := by
  unfold tag
  infer_instance

def mismatch (v : B → Ω → A) (ρ π : Ω → ℝ) (d : C) (U : Finset B) :=
  ∑ a ∈ D.letters d, ∑ x, ρ x * gap v ρ π U (D.owner d) x a

def worst (v : B → Ω → A) (ρ π : Ω → ℝ) (d : C) :=
  (univ : Finset (Finset B)).sup' univ_nonempty
    (fun U => if d ∈ D.active U then mismatch D v ρ π d U else 0)

omit [Fintype A] [Fintype C] in
theorem worst_bound (v : B → Ω → A) (ρ π : Ω → ℝ) (d : C) (U : Finset B)
    (hd : d ∈ D.active U) : mismatch D v ρ π d U ≤ worst D v ρ π d := by
  unfold worst
  have ht := Finset.le_sup' (s := (univ : Finset (Finset B)))
    (fun U => if d ∈ D.active U then mismatch D v ρ π d U else 0) (mem_univ U)
  simpa only [if_pos hd] using ht

omit [Fintype A] [Fintype C] in
theorem worst_nonneg (v : B → Ω → A) (ρ π : Ω → ℝ) (d : C) :
    0 ≤ worst D v ρ π d := by
  have hd : d ∉ D.active ∅ := fun h => notMem_empty _ (D.free ∅ d h)
  have ht := Finset.le_sup' (s := (univ : Finset (Finset B)))
    (fun U => if d ∈ D.active U then mismatch D v ρ π d U else 0) (mem_univ ∅)
  simpa only [if_neg hd] using ht

/-- One common order per target group. Unsupported inputs contribute zero.
The column test permits only active inputs, independent of the competitor. -/
structure Group (D : Cells B A C) (v : B → Ω → A) (π : Ω → ℝ) (U : Finset B)
    (i : B) (S : Finset A) (w : ℝ) (L : C → ℝ) where
  order : Order U i
  base : A → B → (B → Option A) → ℝ
  row : ∀ a ∈ S, Row v π order base a w
  col : ∀ j ∈ U.erase i, ∀ x, 0 < π x → ∀ b,
    ∑ a ∈ S, changeAt v π order base a j x b ≤
      ∑ d, if tag D (order.J j) j d ∧ b ∈ D.letters d then L d else 0

omit [Fintype C] in
theorem one_cell (_h : Supported ρ π) (v : B → Ω → A) (L : C → ℝ)
    (hl : ∀ d, 0 ≤ L d) (J : Finset B) (j : B) (d : C) :
    (∑ x, ρ x * ∑ b, (if tag D J j d ∧ b ∈ D.letters d then L d else 0)
      * gap v ρ π J j x b) ≤ if D.owner d = j then L d * worst D v ρ π d else 0 := by
  by_cases he : D.owner d = j
  · subst j
    rw [if_pos rfl]
    by_cases ha : d ∈ D.active J
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (worst_bound D v ρ π d J ha) (hl d))
      unfold mismatch
      rw [sum_comm (s := D.letters d), mul_sum]
      apply sum_le_sum
      intro x _
      have hS : univ.filter (fun b => b ∈ D.letters d) = D.letters d := by ext; simp
      simp only [tag, ha, and_self, true_and, ite_mul, zero_mul, ← sum_filter,
        hS, ← mul_sum, mul_left_comm (ρ x) (L d)]
      exact le_rfl
    · simp [tag, ha, mul_nonneg (hl d) (worst_nonneg D v ρ π d)]
  · simp [tag, he]

theorem column_step {S : Finset A} {w : ℝ} {L : C → ℝ}
    (h : Supported ρ π) (hl : ∀ d, 0 ≤ L d) (t : Group D v π U i S w L)
    (j : B) (hj : j ∈ U.erase i) :
    (∑ a ∈ S, ∑ x, ρ x * ∑ b, changeAt v π t.order t.base a j x b *
       gap v ρ π (t.order.J j) j x b) ≤
    ∑ d, if D.owner d = j then L d * worst D v ρ π d else 0 := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun d _ => one_cell D h v L hl (t.order.J j) j d))
  rw [sum_comm, sum_comm (s := (univ : Finset C)) (t := (univ : Finset Ω))]
  apply sum_le_sum
  intro x _
  simp only [← mul_sum]
  rcases (h.left x).eq_or_lt with hz | hp
  · simp [← hz]
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  rw [sum_comm, sum_comm (s := (univ : Finset C)) (t := (univ : Finset A))]
  apply sum_le_sum
  intro b _
  rw [← sum_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (t.col j hj x (h.support x hp) b) (sq_nonneg _)

/-- Lemma 3 for a target group, including the residual group. -/
theorem group_response {S : Finset A} {w : ℝ} {L : C → ℝ}
    (h : Supported ρ π) (hi : i ∈ U) (hw : 0 ≤ w)
    (hl : ∀ d, 0 ≤ L d) (t : Group D v π U i S w L) :
    ∑ a ∈ S, response v ρ π U i a ≤
      (2+16*w) * ∑ d, L d * worst D v ρ π d := by
  refine (sum_le_sum (s := S) (fun a ha =>
    symbol_response h v hi t.order t.base a hw (t.row a ha))).trans ?_
  rw [← mul_sum, sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (s := U.erase i) (column_step D h hl t)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact mul_nonneg (hl d) (worst_nonneg D v ρ π d)

/-- Residual symbols for the output group at a particular set of pins. -/
def rest (U : Finset B) (i : B) : Finset A :=
  univ.filter fun a => ¬ ∃ d, tag D U i d ∧ a ∈ D.letters d

omit [Fintype Ω] [Fintype B] in
theorem group_sum (U : Finset B) (i : B) (f : A → ℝ) :
    ∑ a, f a = (∑ c, if tag D U i c then ∑ a ∈ D.letters c, f a else 0) +
      ∑ a ∈ rest D U i, f a := by
  have he (c : C) : (if tag D U i c then ∑ a ∈ D.letters c, f a else 0) =
      ∑ a, if tag D U i c ∧ a ∈ D.letters c then f a else 0 := by
    by_cases h : tag D U i c
    · simp only [h, if_true, true_and, ← sum_filter]
      simp
    · simp [h]
  simp_rw [he]
  rw [sum_comm, rest, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases h : ∃ d, tag D U i d ∧ a ∈ D.letters d
  · rw [if_neg (not_not.mpr h), add_zero]
    obtain ⟨d, hd, hda⟩ := h
    rw [sum_eq_single d]
    · simp [hd, hda]
    · intro e _ hne
      exact if_neg (fun hh => hne (D.unique e d (hh.1.2.trans hd.2.symm) a hh.2 hda))
    · simp
  · rw [if_pos h]
    rw [sum_eq_zero (fun d _ => if_neg (fun hd => h ⟨d,hd⟩)), zero_add]

/-- Local tests for all initial pinnings on one collection, with no
quantification over a competitor. The symbol probabilities are computed
from the reference law. A separate group can use its own reveal order. -/
structure Tests (D : Cells B A C) (v : B → Ω → A) (π : Ω → ℝ) where
  L : C → C → ℝ
  H : B → C → ℝ
  w : ℝ
  s : ℝ
  K : ℝ
  L0 : ∀ c d, 0 ≤ L c d
  H0 : ∀ i d, 0 ≤ H i d
  w0 : 0 ≤ w
  s0 : 0 < s
  K1 : 1 ≤ K
  amp : ∀ U, ∀ i ∈ U, ∀ x, 0 < π x → ∀ a, prob v π {i} i x a ≤ K * prob v π U i x a
  cell : ∀ U, ∀ c ∈ D.active U,
    Group D v π U (D.owner c) (D.letters c) w (L c)
  residualGroup : ∀ U, ∀ i ∈ U, Group D v π U i (rest D U i) w (H i)

variable {D}
namespace Tests
variable (t : Tests D v π)

def T (c d : C) : ℝ := (2+16*t.w) * t.L c d

def U₀ (i : B) (d : C) : ℝ :=
  (2+16*t.w) * ((∑ c, if D.owner c = i then t.L c d else 0) + t.H i d)

theorem T_nonneg (c d : C) : 0 ≤ t.T c d :=
  mul_nonneg (by linarith [t.w0]) (t.L0 c d)

theorem U_nonneg (i : B) (d : C) : 0 ≤ t.U₀ i d := by
  unfold U₀
  apply mul_nonneg (by linarith [t.w0])
  exact add_nonneg (sum_nonneg (fun c _ => by split <;> first | exact t.L0 c d | exact le_rfl))
    (t.H0 i d)

include t in
theorem active_response (h : Supported ρ π) (U : Finset B) (c : C) (hc : c ∈ D.active U) :
    ∑ a ∈ D.letters c, response v ρ π U (D.owner c) a ≤ ∑ d, t.T c d * worst D v ρ π d := by
  have hh := group_response D h (D.free U c hc) t.w0 (t.L0 c) (t.cell U c hc)
  simpa only [T, mul_assoc, ← mul_sum] using hh

/-- Lemma 3 for the whole alphabet at block i. Inactive target cells can
only increase the upper bound when added to the incidence sum. -/
theorem full_response (h : Supported ρ π) {U : Finset B} {i : B} (hi : i ∈ U) :
    ∑ a, response v ρ π U i a ≤ ∑ d, t.U₀ i d * worst D v ρ π d := by
  rw [group_sum D U i]
  have H := group_response D h hi t.w0 (t.H0 i) (t.residualGroup U i hi)
  have A (c : C) : (if tag D U i c then ∑ a ∈ D.letters c, response v ρ π U i a else 0) ≤
      ∑ d, (2+16*t.w) * (if D.owner c = i then t.L c d else 0) * worst D v ρ π d := by
    split
    · next ht =>
        rw [← ht.2]
        simp only [if_true]
        exact t.active_response h U c ht.1
    · apply sum_nonneg
      intro d _
      apply mul_nonneg _ (worst_nonneg D v ρ π d)
      exact mul_nonneg (by linarith [t.w0]) (by split <;> first | exact t.L0 c d | exact le_rfl)
  refine (add_le_add (sum_le_sum (s := univ) (fun c _ => A c)) H).trans_eq ?_
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [← sum_mul, ← mul_sum, U₀]
  ring

end Tests
end Block

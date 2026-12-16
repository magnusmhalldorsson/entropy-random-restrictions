import ChoiceLaw
import Observation

/-!
# Mutual preferences on a clique

A label is a vertex and choosing one's own label means abstention.
Pinning fixes the exterior of the free set U and keeps all labels.
-/
noncomputable section
namespace Clique
open ChoiceLaw EntropyBridge Real Function Finset Block

def model (V : Type) [Fintype V] [DecidableEq V] : Model V V where
  N i := univ.erase i
  label _ j := j
  simple i := notMem_erase _ _
  symm i j h := mem_erase.mpr ⟨(mem_erase.mp h).1.symm, mem_univ _⟩
  degree i := by
    have hp : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
    rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub hp, Nat.cast_one]
  distinct _ _ _ _ _ h := h

def law (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (R : ℝ) :=
  (model V).prob R

variable {V : Type}
def v (i : V) (x : V → V) := x i

variable [Fintype V] [DecidableEq V] [Nonempty V]
  {U : Finset V} {i a k : V} {R : ℝ}

def incoming (R : ℝ) (U : Finset V) (i : V) (x : V → V) (a : V) : ℝ :=
  if a = i then 0 else if a ∈ U then
    prob v (law V R) (U.erase i) a (update x i i) i else if x a = i then 1 else 0

theorem law_pos (R : ℝ) (x : V → V) : 0 < law V R x :=
  div_pos (exp_pos _) ((model V).Z_pos R)

theorem law_sum (R : ℝ) : ∑ x, law V R x = 1 := by
  unfold law Model.prob
  simp only [div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ ((model V).Z_pos R).ne'

def mass (R : ℝ) (U : Finset V) (x : V → V) :=
  marginal (outside v U) (law V R) (outside v U x)

theorem mass_pos (R : ℝ) (U : Finset V) (x : V → V) : 0 < mass R U x :=
  (law_pos R x).trans_le (below (outside v U) (fun y => (law_pos R y).le) x)

omit [Fintype V] [Nonempty V] in
theorem clear (hi : i ∈ U) (x : V → V) (a : V) :
    outside v U (update x i a) = outside v U x :=
  (agree _ _ _ _).mpr fun j hj => update_of_ne (fun e : j = i => hj (e.symm ▸ hi)) _ _

omit [Fintype V] [Nonempty V] in
theorem pin_iff (hi : i ∈ U) (x y : V → V) (a : V) :
    outside v (U.erase i) y = outside v (U.erase i) (update x i a) ↔
      outside v U y = outside v U x ∧ y i = a := by
  rw [agree, agree]
  constructor
  · intro h
    refine ⟨fun j hj => (h j (fun hh => hj (mem_erase.mp hh).2)).trans ?_, ?_⟩
    · exact update_of_ne (fun e : j = i => hj (e.symm ▸ hi)) _ _
    · simpa [v] using h i (notMem_erase i U)
  · rintro ⟨h,hy⟩ j hj
    by_cases e : j = i
    · subst j; simp [v,hy]
    · exact (h j (fun hm => hj (mem_erase.mpr ⟨e,hm⟩))).trans (update_of_ne e _ _).symm

theorem after_eq (R : ℝ) (hi : i ∈ U) (x : V → V) (a k z : V) :
    after v (law V R) U k i x z a =
      prob v (law V R) (U.erase i) k (update x i a) z := by
  rw [after_obs]
  simp [after, clear hi, show v i (update x i a) = a by simp [v]]

theorem prob_mass (R : ℝ) (hi : i ∈ U) (x : V → V) (a : V) :
    prob v (law V R) U i x a =
      mass R (U.erase i) (update x i a) / mass R U x := by
  rw [prob, marginal_given]
  simp only [mass, marginal, Prod.mk.injEq, pin_iff hi]
  rfl

theorem prob_pos (R : ℝ) (hi : i ∈ U) (x : V → V) (a : V) :
    0 < prob v (law V R) U i x a := by
  rw [prob_mass R hi]
  exact div_pos (mass_pos _ _ _) (mass_pos _ _ _)

omit [Nonempty V] in
theorem row_self (x : V → V) (i : V) : (model V).row i (update x i i) = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases h : j = i <;> simp [Model.X, model, h, Ne.symm]

theorem law_ratio (hR : 1 ≤ R) (i a : V) (x : V → V) (hi : x i = i) :
    law V R (update x i a) =
      law V R x * (1 + (R-1) * (if a ≠ i ∧ x a = i then (1 : ℝ) else 0)) := by
  have h₀ : (model V).weight R x = (model V).outside R i x := by
    have hh := (model V).weight_update hR i i x
    rw [row_self] at hh
    have hxx : update x i i = x := by
      funext j
      by_cases e : j = i
      · subst j; simp [hi]
      · simp [e]
    simpa [hxx] using hh
  have h₁ : (model V).row i (update x i a) =
      if a ≠ i ∧ x a = i then (1 : ℝ) else 0 := by
    by_cases h : a = i
    · simp [h, row_self]
    · have he : a ∈ (model V).N i := mem_erase.mpr ⟨h, mem_univ _⟩
      rw [(model V).row_at he (update_self i a x), (model V).X_edge ((model V).symm i a he)]
      simp [h, model]
  unfold law Model.prob
  rw [(model V).weight_update hR, h₁, h₀, div_mul_eq_mul_div]

end Clique

import CliqueLaw
import UniformColumns

/-!
# Entrywise estimates for the clique with a reward for reciprocal choices

All conditioning sets are arbitrary. In particular, a pinned agent is
still an option. The bounds below are deliberately coarse for those options.
They permit a common reveal order and retain all sites in the comparison.
-/
noncomputable section
namespace Clique
open EntropyBridge Finset Block Function CliqueBounds

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {U : Finset V} {i j : V} {R : ℝ}

abbrev P (R : ℝ) := prob v (law V R)

/-- Exact conditional identities to be instantiated by the finite Gibbs law. -/
structure Identities (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (R : ℝ) : Prop where
  choice : ∀ {U : Finset V} {i : V}, i ∈ U → ∀ (x : V → V) a,
    P R U i x a = P R U i x i * (1+(R-1)*incoming R U i x a)
  inactive : ∀ {U : Finset V} {j b i : V}, j ∈ U → b ∉ U → i ∈ U.erase j →
    ∀ (x : V → V) a,
    P R (U.erase j) i (update x j b) a = P R (U.erase j) i (update x j j) a
  tilt : ∀ {U : Finset V} {j b i : V}, j ∈ U → b ∈ U.erase j → i ∈ U.erase j →
    ∀ (x : V → V) a,
    P R (U.erase j) i (update x j b) a - P R (U.erase j) i (update x j j) a =
      ((R-1)*incoming R U j x b / (1+(R-1)*incoming R U j x b)) *
      ((if i = b then (if a = j then (1:ℝ) else 0)
        else P R ((U.erase j).erase b) i (update (update x j j) b b) a)
        - P R (U.erase j) i (update x j j) a)

theorem total_prob (R : ℝ) (U : Finset V) (i : V) (x : V → V) : ∑ a, P R U i x a = 1 := by
  unfold P prob
  rw [marginal_sum]
  exact given_sum _ _ (mass_pos R U x)

theorem tower_prob (R : ℝ) (hj : j ∈ U) (i : V) (x : V → V) (a : V) :
    ∑ b, P R U j x b * P R (U.erase j) i (update x j b) a = P R U i x a := by
  simp only [P, ← after_eq R hj]
  have h := Reveal.tower (fun y => (law_pos (V:=V) R y).le)
    (fun y => if v i y = a then (1:ℝ) else 0) (outside v U) (v j) (outside v U x)
  simp_rw [predict_symbol] at h
  exact h

theorem incoming_bounds (R : ℝ) (U : Finset V) (i : V) (x : V → V) (a : V) :
    0 ≤ incoming R U i x a ∧ incoming R U i x a ≤ 1 := by
  unfold incoming
  split
  · norm_num
  · next hai =>
    split
    · next ha =>
      have hh := mem_erase.mpr ⟨hai,ha⟩
      refine ⟨(prob_pos R hh _ _).le, ?_⟩
      rw [← total_prob R (U.erase i) a (update x i i)]
      exact single_le_sum (f := fun b => P R (U.erase i) a (update x i i) b)
        (fun b _ => (prob_pos R hh _ b).le) (mem_univ _)
    · split <;> norm_num

namespace Identities
variable (E : Identities V R) (hR : 1 ≤ R)
local notation "N" => (Fintype.card V : ℝ)
include E hR

/-- Abstention has the smallest weight, and every ratio to it is at most R. -/
theorem compare_self (hi : i ∈ U) (x : V → V) (a : V) :
    P R U i x i ≤ P R U i x a ∧ P R U i x a ≤ P R U i x i * R := by
  have hf := (prob_pos R hi x i).le
  have ho := sub_nonneg.mpr hR
  have hu := incoming_bounds R U i x a
  conv => lhs; rhs; rw [E.choice hi x a]
  conv => rhs; lhs; rw [E.choice hi x a]
  exact ⟨le_mul_of_one_le_right hf (le_add_of_nonneg_right (mul_nonneg ho hu.1)),
    mul_le_mul_of_nonneg_left (by linarith only [mul_le_of_le_one_right ho hu.2]) hf⟩

theorem self_bounds (hi : i ∈ U) (x : V → V) :
    1/(N*R) ≤ P R U i x i ∧ P R U i x i ≤ 1/N := by
  have h₁ := sum_le_sum (s := univ) fun a _ => (E.compare_self hR hi x a).1
  have h₂ := sum_le_sum (s := univ) fun a _ => (E.compare_self hR hi x a).2
  simp only [total_prob, sum_const, card_univ, nsmul_eq_mul] at h₁ h₂
  have hn : 0 < N := by exact_mod_cast Fintype.card_pos
  have hr := zero_lt_one.trans_le hR
  rw [div_le_iff₀ (mul_pos hn hr), le_div_iff₀ hn]
  exact ⟨by linarith only [h₂], by linarith only [h₁]⟩

theorem bounds (hi : i ∈ U) (x : V → V) (a : V) :
    1/(N*R) ≤ P R U i x a ∧ P R U i x a ≤ R/N := by
  obtain ⟨h₁,h₂⟩ := E.self_bounds hR hi x
  obtain ⟨h₃,h₄⟩ := E.compare_self hR hi x a
  refine ⟨h₁.trans h₃, h₄.trans ?_⟩
  simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans hR)

/-- Given an abstention by i, choosing i earns no bonus even if i is pinned. -/
theorem small_incoming (_hi : i ∈ U) (x : V → V) {a : V} (ha : a ∈ U) :
    incoming R U i x a ≤ 1/N := by
  by_cases e : a = i
  · simp [incoming,e]
  have he := mem_erase.mpr ⟨e,ha⟩
  have h := E.choice he (update x i i) i
  simp only [incoming, e, if_false, ha, if_true]
  have hz : incoming R (U.erase i) a (update x i i) i = 0 := by
    simp [incoming,Ne.symm e]
  rw [hz, mul_zero, add_zero, mul_one] at h
  exact h.le.trans (E.self_bounds hR he _).2

theorem free_bound (hn : R ≤ N) (hi : i ∈ U) (x : V → V) {a : V} (ha : a ∈ U) :
    P R U i x a ≤ 2/N := by
  have hn₀ : 0 < N := by exact_mod_cast Fintype.card_pos
  have hz : (R-1)*incoming R U i x a ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (E.small_incoming hR hi x ha) (sub_nonneg.mpr hR)).trans ?_
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hn₀]
    linarith
  rw [E.choice hi]
  refine (mul_le_mul_of_nonneg_left (show 1+(R-1)*incoming R U i x a ≤ 2 by linarith)
    (prob_pos R hi x i).le).trans ?_
  simpa only [div_mul_eq_mul_div, one_mul] using mul_le_mul_of_nonneg_right (E.self_bounds hR hi x).2
    (by norm_num : (0:ℝ) ≤ 2)

end Identities
end Clique

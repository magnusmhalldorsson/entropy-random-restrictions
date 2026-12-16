import Proposition
import Amplification
import Mutual

/-!
# Direct tensorisation for small input columns

Retain the full block set, with no exceptional blocks. One may then sum the
finite discrepancy recurrence directly. This removes the spectral-radius
and retention calculations from the proof for this special case.
-/
noncomputable section
open EntropyBridge Finset LocalComparison

namespace Block

/-- Weighted sum of a nonnegative vector under a column bound. -/
theorem col_mass {I J : Type*} [Fintype I] [Fintype J] (M : I → J → ℝ)
    (x : J → ℝ) {u : ℝ} (hm : ∀ j, ∑ i, M i j ≤ u) (hx : ∀ j, 0 ≤ x j) :
    ∑ i, ∑ j, M i j * x j ≤ u * ∑ j, x j := by
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hm j) (hx j)

namespace Tests
variable {Ω B A C : Type*} [Fintype Ω] [Fintype B] [DecidableEq B]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {ρ π : Ω → ℝ} {v : B → Ω → A} {D : Cells B A C} (t : Tests D v π)
  {η ζ : ℝ}

/-- The worst discrepancy is maximised separately for each active symbol
group. Disjointness controls the sum of their initial costs. -/
theorem worst_sum (h : Supported ρ π)
    (hT : ∀ d, ∑ c, t.T c d ≤ η) (hη : 2*η < 1) :
    ∑ c, worst D v ρ π c ≤ 2 * Global.cost v ρ π univ / (1 - 2*η) := by
  have ha : (∑ c, cellCost D v ρ π c) ≤ Global.cost v ρ π univ := by
    rw [← sum_fiberwise univ D.owner]
    exact sum_le_sum fun i _ => cellCost_sum_le D h v i
  have hb := sum_le_sum (s := univ) fun c _ => t.recurrence h c
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hb
  have hh := col_mass t.T (worst D v ρ π) hT (worst_nonneg D v ρ π)
  apply (le_div_iff₀ (sub_pos.mpr hη)).mpr
  linarith only [ha, hb, hh]

/-- Full-retention version of the local comparison. -/
theorem uniform_AT (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, 0 < π x → 0 < π y → (∀ i, v i x = v i y) → x = y)
    (hT : ∀ d, ∑ c, t.T c d ≤ η) (hU : ∀ d, ∑ i, t.U₀ i d ≤ ζ)
    (hη : 2*η < 1) (hζ : 0 ≤ ζ) :
    Global.AT v univ π (1+1/t.s + 2*ζ*factor t.s t.K/(1-2*η)) := by
  intro ρ h hn
  have hf : 0 ≤ factor t.s t.K := by
    have h₁ := t.s0
    have h₂ : 0 < t.K := lt_of_lt_of_le zero_lt_one t.K1
    unfold factor
    positivity
  let d (i : B) := (1+1/t.s) * residual v ρ π {i} +
    factor t.s t.K * ∑ c, t.U₀ i c * worst D v ρ π c
  have hd (U : Finset B) (i : B) (hi : i ∈ U) :
      residual v ρ π U - residual v ρ π (U.erase i) ≤ d i :=
    (scalar_step h v hi t.s0 t.K1 (t.amp U i hi)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (t.full_response h hi) hf))
  refine (drop_chain h v hn hπ hv d hd).trans ?_
  have hm := (col_mass t.U₀ (worst D v ρ π) hU (worst_nonneg D v ρ π)).trans
    (mul_le_mul_of_nonneg_left (t.worst_sum h hT hη) hζ)
  unfold d
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, add_mul _ _ (Global.cost v ρ π univ)]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hm hf).trans_eq ?_)
  ring

end Tests
end Block

namespace CliqueBounds

/-- Entrywise change allowed when disclosing an individual preference. -/
def L {V : Type} [DecidableEq V] (n R : ℝ) (c d : V × V) : ℝ :=
  (if d.2 = c.1 then (R/n)*((if d.1 = c.2 then 1 else 0)+R/n) else 0) + 6*(R/n)^2/n

end CliqueBounds

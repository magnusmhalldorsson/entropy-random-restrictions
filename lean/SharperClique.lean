import PinnedClique
import CliqueSeparation

/-!
# Optimising the scalar comparison on the mutual-preference clique

The reveal and influence estimates are independent of the positive scalar
s. Choosing s = 1/4 gives a coefficient tending to 5, uniformly over all
feasible pinnings. This bound does not identify the optimal constant.
-/
noncomputable section
namespace CliqueBounds.Bounds
open Finset LocalComparison Block

variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π ν : Ω → ℝ} {S : Finset V} {R n : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}
  (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x)
include bds hπ

theorem parameter_bound (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (hp : Global.Pin v π S ν) {s : ℝ} (hs : 0 < s) :
    Global.AT v S ν (1 + 1/s + 2*(3000/R)*factor s (R^2)/(1 - 2*(3000/R))) := by
  let t : Tests (cells V) v ν := { bds.pinnedTest hπ hp with s := s, s0 := hs }
  have ha := t.uniform_AT (Global.pin_norm hp)
    (fun x y _ _ => hv x y) bds.small_T bds.small_U
    (lt_of_le_of_lt bds.large_enough (by norm_num)) (div_nonneg (by norm_num) bds.pos.le)
  intro ρ h hn
  rw [pin_cost hp h hv]
  exact ha ρ h hn

omit hπ in
theorem quarter_constant :
    1 + 1/(1/4:ℝ) + 2*(3000/R)*factor (1/4) (R^2)/(1 - 2*(3000/R)) ≤
      5 + 180000 / √R := by
  have hr := bds.pos
  have hs := Real.sqrt_pos.mpr hr
  have hf : factor (1/4) (R^2) = (15/2) * √R := by
    unfold factor
    rw [← Real.rpow_natCast_mul hr.le, Real.sqrt_eq_rpow]
    norm_num
  rw [hf, show 1 + 1/(1/4:ℝ) = 5 by norm_num]
  have he : 2*(3000/R)*((15/2)*√R) = 45000 / √R := by
    field_simp
    nlinarith [Real.sq_sqrt hr.le]
  rw [he]
  have hd : 1/4 ≤ 1-2*(3000/R) := by linarith only [bds.large_enough]
  refine add_le_add le_rfl (le_trans (div_le_div_of_nonneg_left
    (show 0 ≤ 45000 / √R by positivity) (by norm_num) hd) ?_)
  exact le_of_eq (by ring)

theorem quarter (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (hp : Global.Pin v π S ν) : Global.AT v S ν (5 + 180000 / √R) := by
  intro ρ h hn
  exact (bds.parameter_bound hπ hv hp (by norm_num : (0:ℝ)<1/4) ρ h hn).trans
    (mul_le_mul_of_nonneg_right bds.quarter_constant (Global.cost_nonneg h v S))

end CliqueBounds.Bounds

namespace Clique
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
local notation "N" => (Fintype.card V : ℝ)
local notation "r" => Mutual.reward (Fintype.card V)

theorem quarter_pinned (hn : 10^12 ≤ N) {S : Finset V} {ν : (V → V) → ℝ}
    (hp : Global.Pin v (law V r) S ν) :
    Global.AT v S ν (5 + 180000 / √r) :=
  (tests hn).quarter (fun x => (law_pos _ x).le) (fun _ _ h => funext h) hp

theorem quarter_entropy (hn : 10^12 ≤ N) :
    Global.AT v univ (law V r) (5 + 180000 / √r) :=
  quarter_pinned hn (Global.pin_root v (law_sum _))

end Clique

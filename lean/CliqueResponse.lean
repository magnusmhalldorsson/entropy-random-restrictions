import CliqueEstimates

/-!
# Bounding the effect of a particular choice
For the baseline use the conditional probability when the next site abstains.
A change at a different recipient is bounded by a comparison on a smaller set.
This is an induction on the unpinned sites, with no independence assumption.
-/
noncomputable section
namespace Clique
open EntropyBridge Finset Block Function CliqueBounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {U : Finset V} {i j b : V} {R : ℝ}
local notation "N" => (Fintype.card V : ℝ)
local notation "α" => (R/N)

def base (R : ℝ) (i a : V) (J : Finset V) (j : V) (z : V → Option V) :=
  marginal (v i) (given (fun y => (outside v J y,v j y)) (law V R) (z,j)) a

namespace Identities
variable (E : Identities V R) (hR : 1 ≤ R) (hs : R/(Fintype.card V : ℝ) ≤ 1/2)

include E hR
theorem multiplier (hj : j ∈ U) (x : V → V) (hb : b ∈ U) :
    |(R-1)*incoming R U j x b / (1+(R-1)*incoming R U j x b)| ≤ α := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hR) (incoming_bounds R U j x b).1
  have h₂ := mul_le_mul (show R-1 ≤ R by linarith) (E.small_incoming hR hj x hb)
    (incoming_bounds R U j x b).1 (zero_le_one.trans hR)
  rw [abs_of_nonneg (div_nonneg h₁ (by linarith))]
  exact (div_le_self h₁ (le_add_of_nonneg_right h₁)).trans (by simpa only [mul_one_div] using h₂)

include hs

/-- Convert bounds for specified inputs into one bound for the change from abstention.
Only probability at the single recipient i enters the direct term. -/
theorem from_change (hi : i ∈ U) (hj : j ∈ U) (_hij : i ≠ j) (x : V → V) (a : V)
    (step : ∀ b : V, |P R (U.erase j) i (update x j b) a -
      P R (U.erase j) i (update x j j) a| ≤ L N R (i,a) (j,b)) :
    |P R U i x a - P R (U.erase j) i (update x j j) a| ≤ 6*α/N := by
  have hn : 0 < N := by exact_mod_cast Fintype.card_pos
  have hα : 0 ≤ α := div_nonneg (zero_le_one.trans hR) hn.le
  have hRN : R ≤ N := (div_le_one hn).mp (hs.trans (by norm_num))
  let q := P R (U.erase j) i (update x j j) a
  have ht : P R U i x a - q =
      ∑ b, P R U j x b * (P R (U.erase j) i (update x j b) a - q) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, tower_prob R hj, ← sum_mul, total_prob, one_mul]
  rw [ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (s:=univ) (fun b _ =>
    show |P R U j x b * (P R (U.erase j) i (update x j b) a - q)| ≤
      P R U j x b * L N R (i,a) (j,b) from by
        rw [abs_mul, abs_of_pos (prob_pos R hj x b)]
        exact mul_le_mul_of_nonneg_left (step b) (prob_pos R hj x b).le)).trans ?_
  simp only [L, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
    mem_univ, if_true, ← sum_mul, total_prob, one_mul]
  have hci : (if j = a then (1:ℝ) else 0) ≤ 1 := by split <;> norm_num
  have hcp : 0 ≤ (if j = a then (1:ℝ) else 0) := by split <;> norm_num
  have hg := mul_le_mul (E.free_bound hR hRN hj x hi)
    (mul_le_mul_of_nonneg_left (add_le_add hci (le_refl α)) hα)
    (mul_nonneg hα (add_nonneg hcp hα)) (by positivity)
  have hz : 2*α*(1+α)+6*α^2 ≤ 6*α := by nlinarith [mul_le_mul_of_nonneg_right hs hα]
  calc
    _ ≤ 2/N * (α*(1+α)) + 6*α^2/N := by
      simp only [mul_add, mul_ite, mul_zero] at hg ⊢
      linarith only [hg]
    _ = (2*α*(1+α)+6*α^2)/N := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hz hn.le

/-- The inner comparison. Abstention on the smaller set is the indirect term. -/
theorem change_bound (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) (x : V → V) (a b : V) :
    |P R (U.erase j) i (update x j b) a - P R (U.erase j) i (update x j j) a| ≤
      L N R (i,a) (j,b) := by
  induction U using Finset.strongInductionOn generalizing j x b with
  | _ U ih =>
    have hn : 0 < N := by exact_mod_cast Fintype.card_pos
    have hα : 0 ≤ α := div_nonneg (zero_le_one.trans hR) hn.le
    have h₀ : 0 ≤ 6*α^2/N := by positivity
    have h₁ : 0 ≤ (if j = a then (1:ℝ) else 0) := by split <;> norm_num
    have hi' := mem_erase.mpr ⟨hij,hi⟩
    have hL : 0 ≤ L N R (i,a) (j,b) := by
      unfold L
      exact add_nonneg (by split <;> first | exact le_rfl | exact mul_nonneg hα (add_nonneg h₁ hα)) h₀
    by_cases hb : b ∈ U
    · by_cases he : b = j
      · subst b
        simpa only [sub_self, abs_zero] using hL
      have hb' := mem_erase.mpr ⟨he,hb⟩
      rw [E.tilt hj hb' hi', abs_mul]
      refine (mul_le_mul_of_nonneg_right (E.multiplier hR hj x hb) (abs_nonneg _)).trans ?_
      by_cases hbi : b = i
      · subst b
        simp only [L, if_true]
        refine le_trans ?_ (le_add_of_nonneg_right h₀)
        apply mul_le_mul_of_nonneg_left _ hα
        simp only [eq_comm (a:=a) (b:=j)]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg h₁, abs_of_pos (show 0 < P R (U.erase j) i (update x j j) a from prob_pos R hi' _ _)]
        exact add_le_add le_rfl (E.bounds hR hi' _ _).2
      · simp only [L, if_neg hbi, if_neg (Ne.symm hbi), zero_add]
        have sm := E.from_change hR hs hi' hb' (Ne.symm hbi) (update x j j) a
          (fun t => ih (U.erase j) (erase_ssubset hj) hi' hb' (Ne.symm hbi) _ t)
        rw [abs_sub_comm]
        refine (mul_le_mul_of_nonneg_left sm hα).trans_eq ?_
        ring
    · rw [E.inactive hj hb hi', sub_self, abs_zero]
      exact hL

theorem change (hi : i ∈ U) (hj : j ∈ U) (hij : i ≠ j) (x : V → V) (a b : V) :
    |after v (law V R) U i j x a b - base R i a U j (outside v U x)| ≤
      if b ∈ U then L N R (i,a) (j,b) else 0 := by
  change |after v (law V R) U i j x a b - after v (law V R) U i j x a j| ≤ _
  rw [after_eq R hj, after_eq R hj]
  split
  · exact E.change_bound hR hs hi hj hij x a b
  · next hb => exact (abs_eq_zero.mpr (sub_eq_zero.mpr (E.inactive hj hb (mem_erase.mpr ⟨hij,hi⟩) x a))).le

end Identities
end Clique

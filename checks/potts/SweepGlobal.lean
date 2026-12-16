import SweepTime
/-! # Average over restrictions and improve the initial estimate
For any valid K above the fixed floor, improve K to x + K/2 using
entropy retention and the tree expectation. The infimum argument removes
all dependence on the finite starting bound. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {U : Finset V} {ε L a b C : ℝ} {m : ℕ} {z : V → ℝ} {B : Finset (Finset V)}
variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    {v : V → Ω → X} {μ ρ : Ω → ℝ}

open Real
def All (v : V → Ω → X) (μ : Ω → ℝ) (K : ℝ) :=
  ∀ U : Finset V, Bound v μ U (fun _ => K)
def factor (m : ℕ) (L d : ℝ) := (1+d*((m:ℝ)+1)*L)^m
def Average (J : V → V → ℝ) (d L p : ℝ) (m : ℕ) :=
  ∀ (S : Finset V) (i : V),
    ∑ U, Independent.weight S p U * tree J d (p^m) U m {i} ≤
      factor m L d * (p^m+p^m)

lemma improve {A p d K : ℝ} {T : ℕ}
    (hei : UniformEI v μ A) (hn : ∑ x, μ x = 1)
    (r : Rules v μ J m L C) (hd : 0 < d) (hc : 128*C*((1+(m:ℝ)^2)/d) ≤ 1)
    (hp : 0 < p) (hp' : p ≤ 1) (av : Average J d L p m)
    (ht : exp (-(T:ℝ)/4) + 2*exp (T*rate L)*(factor m L d*(p^m+p^m)) ≤ p^A/2)
    (hk : 4*C ≤ K) (bound : All v μ K) :
    All v μ (4*C/p^A + K/2) := by
  intro S ρ h
  let w := Independent.weight S p
  let e := fun i => residual v ρ μ {i}
  let α := 4*C + K*exp (-(T:ℝ)/4)
  let β := 2*K*exp (T*rate L)
  let y := fun U i => tree J d (p^m) U m {i}
  have hK : 0 < K := by linarith [r.one]
  have hc0 : 0 < C := by linarith [r.one]
  have ha : 0 < α := by unfold α; positivity
  have hb : 0 < β := by unfold β; positivity
  have he (i) : 0 ≤ e i := Global.residual_nonneg h v _
  have hw (U) : 0 ≤ w U := Independent.weight_nonneg S hp hp' U
  have hU (U) (hs : U ⊆ S) :
      residual v ρ μ U ≤ ∑ i ∈ S, (α + β * y U i) * e i := by
    obtain ⟨z,B,t,hh⟩ := select_blocks r.nn r.sym hd (pow_pos hp m) U m
    have h1 := iterate r t (by positivity) hc hk (bound U) T ρ h
    refine h1.trans ((sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg hs ?_))
    · intro i hi
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hh i) hb.le)) (he i)
    · intro i _ _
      exact mul_nonneg (add_nonneg ha.le (mul_nonneg hb.le
        (tree_pos r.nn hd (pow_pos hp m) _ _ _).le)) (he i)
  have hret : p^A * residual v ρ μ S ≤ ∑ U, w U * residual v ρ μ U := by
    unfold w
    rw [Independent.expectation]
    simpa using retain S.toList (nodup_toList S) (residual v ρ μ) A
      (fun U _ => Independent.pinned_drops hei (Global.pin_root v hn) h (subset_univ U)) hp hp'
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp A)
  refine hret.trans ?_
  calc
    _ ≤ ∑ U, w U * ∑ i ∈ S, (α + β * y U i) * e i := by
      refine sum_le_sum fun U _ => ?_
      rcases (hw U).eq_or_lt with hu|hu
      · rw [← hu,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (hU _ (Independent.support hp hp' hu)) hu.le
    _ = ∑ i ∈ S, (α+β*(∑ U, w U * y U i)) * e i := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [← mul_assoc,← sum_mul]
      simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (w _) β,← mul_sum,
        show ∑ U, w U = 1 from Independent.weight_sum S p, one_mul]
      simp only [mul_sum,mul_assoc]
    _ ≤ _ := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (he i)
      have hu : ∑ U, w U * y U i ≤ factor m L d * (p^m+p^m) := av S i
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hb.le)).trans ?_
      rw [mul_add (p^A),mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp A).ne']
      unfold α β
      linarith only [mul_le_mul_of_nonneg_left ht hK.le]

lemma absorb (hc1 : 1 ≤ C) {x : ℝ} (hx : 4*C ≤ x) (init : ∃ K, 4*C ≤ K ∧ All v μ K)
    (step : ∀ K, 4*C ≤ K → All v μ K → All v μ (x + K/2)) :
    All v μ (2*x) := by
  let I := {K | 4*C ≤ K ∧ All v μ K}
  have ni : I.Nonempty := init
  have lower : BddBelow I := ⟨4*C,fun _ h => h.1⟩
  have pos : 4*C ≤ sInf I := le_csInf ni fun _ h => h.1
  have infbd : All v μ (sInf I) := by
    intro U ρ h
    rw [← mul_sum]
    have hc : 0 ≤ ∑ j ∈ U, residual v ρ μ {j} := Global.cost_nonneg h _ _
    rcases hc.eq_or_lt with h0|h0
    · obtain ⟨k,_,hk⟩ := init
      have h1 := hk U ρ h
      rw [← mul_sum, ← h0,mul_zero] at h1
      rwa [← h0,mul_zero]
    · rw [← div_le_iff₀ h0]
      refine le_csInf ni fun k hk => (div_le_iff₀ h0).mpr ?_
      simpa only [mul_sum] using hk.2 U ρ h
  have hs := csInf_le lower (show x+sInf I/2 ∈ I from
    ⟨by linarith,step _ pos infbd⟩)
  intro U ρ h
  exact (infbd U ρ h).trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (by linarith only [hs]) (Global.residual_nonneg h _ _))
end Sweep

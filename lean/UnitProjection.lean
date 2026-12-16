import PairProjection
import ChoiceLaw

/-! A projection coefficient is at most one when the corresponding choice is
nonconstant. Test the inequality with the law conditioned on one choice. -/

noncomputable section
namespace UnitProjection

open EntropyBridge PairProjection Finset

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] [Nonempty A]

theorem unit (M : ChoiceLaw.Model V A) {R : ℝ} {r : V → ℝ}
    (hR : 1 ≤ R) (hA : 1 < Fintype.card A) (hr : ∀ i, 0 ≤ r i)
    (hp : PairProjection.Projection (M.prob R) (fun i x => x i) r) (i : V) :
    r i ≤ 1 := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hA
  let μ := M.prob R
  let v (j : V) (x : V → A) := x j
  let s := univ.filter fun x : V → A => x i = a
  have hμ (x : V → A) : 0 < μ x := div_pos (Real.exp_pos _) (M.Z_pos R)
  have h1 : ∑ x, μ x = 1 := (M.law R hR).total
  have hm : 0 < mass μ s :=
    sum_pos' (fun x _ => (hμ x).le)
      ⟨fun _ => a, mem_filter.mpr ⟨mem_univ _, rfl⟩, hμ _⟩
  have hm' : mass μ s < 1 := by
    rw [← h1]
    exact sum_lt_sum_of_subset (subset_univ s) (mem_univ (fun _ => b))
      (by simp [s, hab.symm]) (hμ _) (fun x _ _ => (hμ x).le)
  let ρ := conditional μ s
  have hs : Supported ρ μ := conditional_supported (fun x => (hμ x).le) hm
  have hn : ∑ x, ρ x = 1 := conditional_sum hm
  let d (j : V) := kl (marginal (v j) ρ) (marginal (v j) μ)
  have hd (j : V) : 0 ≤ d j := kl_nonneg (hs.map (v j)) (by
    rw [marginal_sum, marginal_sum, hn, h1])
  have htest : r i * d i ≤ kl ρ μ :=
    (single_le_sum (f := fun j => r j * d j)
      (fun j _ => mul_nonneg (hr j) (hd j)) (mem_univ i)).trans (hp ρ hs hn)
  have hforced : marginal (v i) ρ = Mixing.point a :=
    forced hm (fun _ hx => (mem_filter.mp hx).2)
  have hcost : d i = -Real.log (mass μ s) := by
    unfold d
    rw [hforced, Mixing.point_kl]
    rfl
  rw [hcost, show kl ρ μ = -Real.log (mass μ s) from conditional_cost hm] at htest
  exact le_of_mul_le_mul_right (htest.trans_eq (one_mul _).symm)
    (neg_pos.mpr (Real.log_neg hm hm'))

end UnitProjection

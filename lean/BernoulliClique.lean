import CliqueCaps
import Independent

/-!
# Independent restrictions for mutual preferences

Take the retained sites as singleton regular blocks. For any exterior,
including earlier pinnings, the same capped comparison applies with zero
cost at all fixed coordinates. The only additional input is uniform
entropic independence, to give the retention inequality.
-/

noncomputable section
namespace CliqueBounds.Bounds
open EntropyBridge Finset Block
variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π ν : Ω → ℝ} {S U : Finset V} {R n p A : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}
  (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x)
  (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)

include bds hπ hv in
theorem regular (pin : Global.Pin v π S ν) (hu : U ⊆ S) :
    Global.Regular v ν U (fun _ => 150000) := by
  intro y hy ρ h hρ
  have hf := Global.pin_closed pin hu hy
  have he := (bds.pinnedTest hπ hf).joint (bds.pinned_caps hπ hf)
    h hρ (Global.pin_norm hf) (fun x z _ _ => hv x z)
  rw [← mul_sum] at he ⊢
  have hcost := pin_cost hf h hv
  unfold Global.cost at hcost
  rw [← hcost] at he
  exact he

def bernoulliRows (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) (hei : UniformEI v π A)
    (hp : 0 < p) (hp' : p ≤ 1) (pin : Global.Pin v π S ν) :
    Global.RowTest v S ν (p^A) 0 150000 where
  w := Independent.weight S p
  T U := U
  g _ _ := 150000
  a _ _ _ := 0
  nonneg := Independent.weight_nonneg S hp hp'
  support _ hu := Independent.support hp hp' hu
  subset _ _ := Subset.rfl
  charge := by simp
  diagonal := by simp
  regular_budget j _ := by
    calc
      _ ≤ ∑ U, Independent.weight S p U * 150000 := by
        refine sum_le_sum fun U _ => mul_le_mul_of_nonneg_left ?_
          (Independent.weight_nonneg S hp hp' U)
        unfold Global.goodCharge
        split <;> norm_num
      _ = 150000 := by rw [← sum_mul, Independent.weight_sum, one_mul]
  exceptional_budget := by simp [Global.badCharge]
  retention _ h hn := Independent.retention hei pin hp hp' h hn
  regular _ hu := bds.regular hπ hv pin (Independent.support hp hp' hu)
  exceptional := by simp

include bds hπ hv in
theorem bernoulli (hei : UniformEI v π A) (hp : 0 < p) (hp' : p ≤ 1) :
    ∀ S ν, Global.Pin v π S ν → Global.AT v S ν (max 1 (150000 / p^A)) := by
  have hh := Global.row_tensorisation v π (Real.rpow_pos_of_pos hp A)
    (le_refl 0) zero_lt_one (by norm_num : (0 : ℝ) ≤ 150000)
    (fun _ _ pin => bds.bernoulliRows hπ hv hei hp hp' pin)
  simpa only [sub_zero, one_mul] using hh

end CliqueBounds.Bounds

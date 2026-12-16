import PrefixTransfer
import PrefixOrder
import PrefixScalar
import BernoulliClique

/-! # Uniform entropic independence for the cubic-reward model

No tensorisation estimate is used for the competitor. Prefix costs add up
to its joint divergence. The column sum of L compensates for the factor R
in the scalar bound, giving a numerical EI constant independent of n.
-/
noncomputable section
namespace Prefix
open EntropyBridge Finset Block LocalComparison CliqueBounds CliqueBounds.Bounds
variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π ν ρ : Ω → ℝ} {S : Finset V} {i : V} {n R : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}
  (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x) (hp : Global.Pin v π S ν)
include bds hπ hp

theorem response (h : Supported ρ ν) (hn : ∑ x, ρ x = 1)
    (hi : i ∈ S) (o : Order V) (a : V) :
    hell (q v ρ ν (o.J i) i a) (marginal (v i) ν a) ≤
      258 * ∑ d, L n R (i,a) d * u o v ρ ν d := by
  have valid : ∀ j ∈ o.earlier i, i ∈ o.J j ∧ j ∈ o.J j ∧ i ≠ j :=
    fun j hj => ⟨(o.before i j hj).1,o.present j,(o.before i j hj).2⟩
  refine (truncated bds hπ hp h hn hi o.J (o.earlier i) valid (o.path i) a).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [u, mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (d:V×V) x => L n R (i,a) d *
    (ρ x * cost (prob v ρ (o.J d.1) d.1 x d.2) (prob v ν (o.J d.1) d.1 x d.2)))]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rcases (h.left x).eq_or_lt with hx|hx
  · simp [← hx]
  have hc (j b : V) : gap v ρ ν (o.J j) j x b ≤
      cost (prob v ρ (o.J j) j x b) (prob v ν (o.J j) j x b) := by
    have ht := p_support h v (o.J j) j x
    exact gap_le_cost (ht.left b) (ht.right b) (ht.support b)
  have hl (j b : V) := L_nonneg bds.pos bds.size_pos (i,a) (j,b)
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s:=o.earlier i) (fun j =>
    sum_nonneg fun b _ => mul_nonneg (hl j b)
      (mul_nonneg hx.le ((sq_nonneg _).trans (hc j b)))))
  refine sum_le_sum fun j hj => sum_le_sum fun b _ => ?_
  rw [mul_left_comm (L n R _ _) (ρ x)]
  apply mul_le_mul_of_nonneg_left _ hx.le
  have hd := bds.diff_bound hπ hp (valid j hj).1 (o.present j) (valid j hj).2.2
    (h.support x hx) a b
  exact mul_le_mul (hd.trans (by split <;> first | exact le_rfl | exact hl j b))
    (hc j b) (sq_nonneg _) (hl j b)

theorem marginal (h : Supported ρ ν) (hn : ∑ x, ρ x = 1) (hi : i ∈ S)
    (o : Order V) (a : V) :
    cost (EntropyBridge.marginal (v i) ρ a) (EntropyBridge.marginal (v i) ν a) ≤
      3 * u o v ρ ν (i,a) + (6*R*258) * ∑ d, L n R (i,a) d * u o v ρ ν d := by
  have hf : factor (1/2) (R^2) = 6*R := by
    rw [factor, ← Real.sqrt_eq_rpow, Real.sqrt_sq bds.pos.le]
    ring
  have hK : 1 ≤ R^2 := one_le_pow₀ (by linarith [bds.large])
  have h₀ := marginal_scalar h hn (Global.pin_norm hp) v (o.J i) i a (o.present i) hK
    (fun x hx => ampl bds hπ hp hi (o.present i) x hx a)
  rw [hf] at h₀
  refine h₀.trans (add_le_add le_rfl ?_)
  rw [mul_assoc (6*R) 258]
  exact mul_le_mul_of_nonneg_left (response bds hπ hp h hn hi o a)
    (mul_nonneg (by norm_num) bds.pos.le)

omit hp in
theorem uniform (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) : UniformEI v π 12387 := by
  intro S y hy ρ h hn
  let ν := given (outside v S) π y
  have pin : Global.Pin v π S ν := ⟨y,hy,rfl⟩
  have hs := Global.pin_norm pin
  let o := Order.mkOrder V
  let f := u o v ρ ν
  let g := fun z : V × V => 3 * f z + (6*R*258) * ∑ d, L n R z d * f d
  have hf : ∀ z, 0 ≤ f z := u_nonneg o v h
  have hr := bds.pos
  have hg (z : V × V) : 0 ≤ g z :=
    add_nonneg (mul_nonneg (by norm_num) (hf z)) (mul_nonneg (by positivity)
      (sum_nonneg fun d _ => mul_nonneg (L_nonneg hr bds.size_pos _ _) (hf d)))
  have htotal : ∑ z, f z = kl ρ ν := u_sum o v h hn hs hv
  have hi (i : V) (hi : i ∈ S) : kl (EntropyBridge.marginal (v i) ρ)
      (EntropyBridge.marginal (v i) ν) ≤ ∑ a, g (i,a) := by
    refine le_trans (le_of_eq ?_) (sum_le_sum (s:=univ) fun a _ =>
      marginal bds hπ pin h hn hi o a)
    simp only [cost,sum_add_distrib,sum_sub_distrib,marginal_sum,hn,hs,sub_add_cancel]
    rfl
  refine (sum_le_sum hi).trans ((sum_le_univ_sum_of_nonneg fun i =>
    sum_nonneg fun a _ => hg (i,a)).trans ?_)
  rw [← Fintype.sum_prod_type g]
  simp only [g,sum_add_distrib,← mul_sum]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (col_mass (L n R) f (col_sum bds.size bds.large bds.cube) hf)
    (by positivity : 0 ≤ 6*R*258))).trans_eq ?_
  rw [htotal]
  change _ = 12387 * kl ρ ν
  field_simp
  ring
end Prefix

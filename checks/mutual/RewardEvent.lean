import RewardOrders
/-! A competitor obtained by forcing two people to choose one another. -/
noncomputable section
namespace Clique.Range
open EntropyBridge Finset Block Real CliqueBounds.Bounds
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {S : Finset V} {i j k : V} {R : ℝ} {x : V → V} {ρ : (V → V) → ℝ}
local notation "N" => (Fintype.card V : ℝ)

theorem full (R : ℝ) (x : V → V) : mass R univ x = 1 := by
  have h (y : V → V) : outside v univ y = outside v univ x := by funext; simp [outside]
  simp only [mass,marginal,sum_filter,h,if_true,law_sum]

theorem ratio (R : ℝ) (x : V → V) (hi : i ∈ S) :
    mass R (S.erase i) x = P R S i x (x i) * mass R S x := by
  rw [P,prob_mass R hi,Function.update_eq_self,div_mul_cancel₀]
  exact (mass_pos R _ x).ne'

theorem total_kl (R : ℝ) (S : Finset V) (x : V → V) :
    kl (given (outside v S) (law V R) (outside v S x)) (law V R) = -log (mass R S x) := by
  let E := univ.filter fun y => outside v S y = outside v S x
  have hm : 0 < PairProjection.mass (law V R) E := mass_pos R S x
  have he : given (outside v S) (law V R) (outside v S x) = PairProjection.conditional (law V R) E := by
    funext y
    simp only [PairProjection.conditional,E,mem_filter,mem_univ,true_and,given]
    rfl
  rw [he]
  exact PairProjection.conditional_cost hm

theorem cost_formula (hp : Global.Pin v (law V R) S ρ) (k : V) :
    residual v ρ (law V R) {k} =
    ∑ x, ρ x * (if k ∈ S then 0 else -log (P R {k} k x (x k))) := by
  have hρ := Global.pin_nonneg (nn R) hp
  have hs : Supported ρ (law V R) := ⟨hρ,nn R,fun x _ => law_pos R x⟩
  let f := outside v ({k} : Finset V)
  let H := fun z => kl (marginal (v k) (given f ρ z)) (marginal (v k) (given f (law V R) z))
  have he := residual_drop hs v {k} k
  rw [erase_singleton,empty_residual hs v (fun _ _ _ _ e => funext e),sub_zero] at he
  rw [he,marginal_test f ρ H]
  refine sum_congr rfl fun x _ => ?_
  rcases (hρ x).eq_or_lt with hz|hx
  · rw [← hz,zero_mul,zero_mul]
  change ρ x * kl (prob v ρ {k} k x) (P R {k} k x) = _
  split
  · next hk =>
    have eq : prob v ρ {k} k x = P R {k} k x := by
      funext a
      rw [prob_inter (nn R) hp hx,inter_eq_left.mpr (singleton_subset_iff.mpr hk)]
    rw [eq,kl_self]
  · next hk =>
    have eq : prob v ρ {k} k x = Mixing.point (x k) := by
      funext a
      rw [frozen (nn R) hp hx hk]
      simp only [Mixing.point,v,eq_comm]
    rw [eq,Mixing.point_kl]

def countIn (i : V) (x : V → V) : ℝ :=
  ∑ k, if x k = i then (1:ℝ) else 0

theorem count_expect (hR : 1 ≤ R) (hp : Global.Pin v (law V R) S ρ)
    (hi : i ∉ S) (_hj : j ∉ S) (hs : ∀ k, k ≠ i → k ≠ j → k ∈ S)
    (hx : 0 < ρ x) (he : x i = j) (hne : i ≠ j) :
    ∑ y, ρ y * countIn i y ≤ 2 := by
  have hn := size V
  have hρ := Global.pin_nonneg (nn R) hp
  have hnorm := Global.pin_norm hp
  have m (k : V) : (∑ y, ρ y * (if y k = i then (1:ℝ) else 0)) ≤
      (if k = j then 1 else 0) + 1/N := by
    by_cases ek : k = j
    · rw [if_pos ek]
      refine le_trans (b:=∑ y, ρ y) (sum_le_sum fun y _ => ?_) ?_
      · split <;> simp [hρ y]
      · rw [hnorm]; exact le_add_of_nonneg_right (by positivity)
    rw [if_neg ek,zero_add]
    by_cases ei : k = i
    · subst k
      refine le_trans (b:=0) (sum_nonpos fun y _ => ?_) (by positivity)
      rcases (hρ y).eq_or_lt with hz|hy
      · rw [← hz,zero_mul]
      have hy' : y i = x i := (agree _ _ _ _).mp (Global.pin_fixed hp y x hy hx) i hi
      simp [hy',he,Ne.symm hne]
    have hk := hs k ei ek
    have hv : (∑ y, ρ y * (if y k = i then (1:ℝ) else 0)) = prob v ρ univ k x i := by
      have hf : given (outside v univ) ρ (outside v univ x) = ρ := by
        have ht (y : V → V) : outside v univ y = outside v univ x := by funext; simp [outside]
        have hm : marginal (outside v univ) ρ (outside v univ x) = 1 := by
          simp only [marginal,sum_filter,ht,if_true,hnorm]
        funext y; simp [given,ht,hm]
      simp only [prob,hf,marginal,sum_filter,v,mul_ite,mul_one,mul_zero]
    rw [hv,prob_inter (nn R) hp hx,univ_inter]
    change P R S k x i ≤ _
    rw [(identities hR).choice hk x i, show incoming R S k x i = 0 by
      simp [incoming,Ne.symm ei,hi,he,Ne.symm ek],mul_zero,add_zero,mul_one]
    exact ((identities hR).self_bounds hR hk x).2
  unfold countIn
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) fun k _ => m k).trans ?_
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  field_simp; linarith

theorem price (hR : 1 ≤ R) (hne : i ≠ j) (hij : x i = j) (hji : x j = i) :
    1/P R {i} i x (x i) ≤ N/R + countIn i x := by
  have hi := mem_singleton_self i
  have E := identities (V:=V) hR
  have hr := zero_lt_one.trans_le hR
  have h0 := prob_pos R hi x i
  have hm : P R {i} i x (x i) = P R {i} i x i * R := by
    rw [hij,E.choice hi x j,show incoming R {i} i x j = 1 by simp [incoming,Ne.symm hne,hji]]
    ring
  have he (k : V) : P R {i} i x k ≤ P R {i} i x i * (1 + R * (if x k = i then 1 else 0)) := by
    rw [E.choice hi x k]
    apply mul_le_mul_of_nonneg_left _ h0.le
    unfold incoming
    simp only [mem_singleton]
    split_ifs <;> linarith
  have hh := sum_le_sum (s:=univ) fun k _ => he k
  simp only [total_prob,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  rw [hm,div_le_iff₀ (mul_pos h0 hr)]
  refine hh.trans_eq ?_
  unfold countIn
  field_simp
end Clique.Range

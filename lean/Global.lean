import PinAverage

/-!
# Tensorisation by random restriction and a single idempotent lift

This argument avoids a non-uniform initial constant. For a proper retained set,
apply the induction hypothesis to the lifted law on each conditional fibre.
For the full retained set S, the only unresolved term is the tensorisation
deficit of one lifted law. Applying the same inequality to that law a second
time works because this lift is idempotent and the partition at S is fixed.
-/
noncomputable section
namespace Global
open EntropyBridge Finset

variable {Ω ι X : Type*} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {ρ π : Ω → ℝ}
  {S U T : Finset ι} {θ γ B C : ℝ}

/-- The local conclusions required after averaging over the exterior.
T U consists of regular sites. The exceptional row at i controls the
divergence of revealing i when only T U and i remain free. -/
structure Test (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (θ γ B : ℝ) where
  w : Finset ι → ℝ
  T : Finset ι → Finset ι
  g : Finset ι → ι → ℝ
  b : Finset ι → ι → ℝ
  nonneg : ∀ U, 0 ≤ w U
  support : ∀ U, 0 < w U → U ⊆ S
  subset : ∀ U, 0 < w U → T U ⊆ U
  charge : ∀ U i, 0 ≤ b U i
  diagonal : 0 < w S → ∀ i ∈ S \ T S, 1 ≤ b S i
  regular_budget : ∀ j ∈ S, ∑ U, w U * g U j ≤ B
  exceptional_budget : ∀ j ∈ S, ∑ U, w U * b U j ≤ γ * θ
  retention : ∀ ρ, Supported ρ π → (∑ x, ρ x) = 1 →
    θ * kl ρ π ≤ ∑ U, w U * residual v ρ π U
  regular : ∀ ρ, Supported ρ π → (∑ x, ρ x) = 1 → ∀ U, 0 < w U →
    residual v ρ π (T U) ≤ ∑ j ∈ S, g U j * residual v ρ π {j}
  exceptional : ∀ ρ, Supported ρ π → (∑ x, ρ x) = 1 → ∀ U, 0 < w U →
    (∑ i ∈ U \ T U, (residual v ρ π (insert i (T U)) - residual v ρ π (T U))) ≤
      ∑ j ∈ S, b U j * residual v ρ π {j}

def cost (v : ι → Ω → X) (ρ π : Ω → ℝ) (S : Finset ι) :=
  ∑ i ∈ S, residual v ρ π {i}

def AT (v : ι → Ω → X) (S : Finset ι) (π : Ω → ℝ) (C : ℝ) : Prop :=
  ∀ ρ, Supported ρ π → (∑ x, ρ x) = 1 → kl ρ π ≤ C * cost v ρ π S

variable {v : ι → Ω → X}

theorem cost_nonneg (h : Supported ρ π) (v : ι → Ω → X) (S : Finset ι) :
    0 ≤ cost v ρ π S :=
  sum_nonneg fun _ _ => residual_nonneg h v _

/-- The lifted competitor preserves all observed values outside T. -/
def liftLaw (v : ι → Ω → X) (ρ π : Ω → ℝ) (T : Finset ι) :=
  refresh (outside v T) ρ π

theorem lift_norm (h : Supported ρ π) (v : ι → Ω → X) (T : Finset ι) :
    ∑ x, liftLaw v ρ π T x = ∑ x, ρ x := by
  unfold liftLaw
  rw [← marginal_sum (outside v T) (refresh _ ρ π), marginal_refresh h, marginal_sum]

omit [Fintype X] in
theorem lift_idem (h : Supported ρ π) (v : ι → Ω → X) (T : Finset ι) :
    liftLaw v (liftLaw v ρ π T) π T = liftLaw v ρ π T := by
  funext x
  change π x * (marginal (outside v T) (refresh (outside v T) ρ π) (outside v T x) / marginal (outside v T) π (outside v T x)) = _
  rw [marginal_refresh h]
  rfl

theorem lift_residual (h : Supported ρ π) (v : ι → Ω → X) (htu : T ⊆ U) :
    residual v ρ π U = residual v ρ π T + residual v (liftLaw v ρ π T) π U := by
  let f := outside v T
  let g := outside v U
  let s := fun (z : ι → Option X) j => if j ∈ U then none else z j
  have he : s ∘ f = g := project_outside v htu
  have hh : marginal g (refresh f ρ π) = marginal g ρ := by
    rw [← he, ← marginal_comp, marginal_refresh h, marginal_comp]
  have hc := kl_chain (h.refresh_left f) g
  rw [kl_refresh h, hh] at hc
  change kl ρ (refresh g ρ π) = kl ρ (refresh f ρ π) + kl (refresh f ρ π) (refresh g (refresh f ρ π) π)
  linarith only [hc, kl_chain h f, kl_chain h g]

theorem lift_regular (h : Supported ρ π) (v : ι → Ω → X) {i : ι} (hi : i ∈ T) :
    residual v (liftLaw v ρ π T) π {i} = 0 :=
  lifted_regular_zero h (outside v T) (outside v {i}) _
    (project_outside v (singleton_subset_iff.mpr hi))

theorem lift_exceptional (h : Supported ρ π) (v : ι → Ω → X) (T : Finset ι) (i : ι) :
    residual v (liftLaw v ρ π T) π {i} ≤
      residual v ρ π (insert i T) - residual v ρ π T := by
  let f := outside v T
  let g := outside v {i}
  let r := fun (z : ι → Option X) j => if j ∈ insert i T then none else z j
  have hr : r ∘ f = outside v (insert i T) := project_outside v (subset_insert _ _)
  have hs : r ∘ g = outside v (insert i T) := project_outside v
    (singleton_subset_iff.mpr (mem_insert_self _ _))
  have hh := lifted_cost_le h f g r r (hs.trans hr.symm)
  rw [hr] at hh
  change kl (refresh f ρ π) (refresh g (refresh f ρ π) π) ≤
    kl ρ (refresh (outside v (insert i T)) ρ π) - kl ρ (refresh f ρ π)
  linarith only [hh, kl_chain h f, kl_chain h (outside v (insert i T))]

theorem lift_cost (h : Supported ρ π) (v : ι → Ω → X) (htu : T ⊆ U) :
    cost v (liftLaw v ρ π T) π U ≤
    ∑ i ∈ U \ T, (residual v ρ π (insert i T) - residual v ρ π T) := by
  unfold cost
  rw [← sum_sdiff htu, sum_eq_zero (s := T) (fun i hi => lift_regular h v hi), add_zero]
  exact sum_le_sum fun i _ => lift_exceptional h v T i

/-- A conditional tensorisation bound on every feasible exterior implies
a bound on its average, with the original local costs. -/
theorem conditional_AT (h : Supported ρ π) (v : ι → Ω → X)
    (pins : ∀ y, 0 < marginal (outside v U) π y → AT v U (given (outside v U) π y) C) :
    residual v ρ π U ≤ C * cost v ρ π U := by
  let f := outside v U
  have hav : cost v ρ π U =
      ∑ y, marginal f ρ y * cost v (given f ρ y) (given f π y) U := by
    unfold cost
    simp only [mul_sum]
    rw [sum_comm (s := univ)]
    exact sum_congr rfl fun i hi =>
      (average_residual h v (singleton_subset_iff.mpr hi)).symm
  rw [hav, mul_sum]
  change kl ρ (refresh f ρ π) ≤ _
  rw [kl_conditional h f]
  apply sum_le_sum
  intro y _
  rcases ((h.map f).left y).eq_or_lt with hz | hy
  · rw [← hz, zero_mul, zero_mul, mul_zero]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left
    (pins y ((h.map f).support y hy) _ (h.given f y) (given_sum f ρ hy)) hy.le

/-- With the local estimates in hand, the sole obstruction at the current
rank is the deficit of a single, deterministic lifted competitor. -/
def deficit (v : ι → Ω → X) (S : Finset ι) (ρ π : Ω → ℝ) (C : ℝ) :=
  residual v ρ π S - C * cost v ρ π S

theorem one_subset (t : Test v S π θ γ B) (hC : 0 ≤ C)
    (pins : ∀ U, U ⊂ S → ∀ y, 0 < marginal (outside v U) π y →
      AT v U (given (outside v U) π y) C)
    (h : Supported ρ π) (hn : ∑ x, ρ x = 1) (hu : 0 < t.w U) :
    residual v ρ π U ≤
      (∑ j ∈ S, (t.g U j + C * t.b U j) * residual v ρ π {j}) +
      if U = S then deficit v S (liftLaw v ρ π (t.T S)) π C else 0 := by
  have ht := t.subset U hu
  have reg := t.regular ρ h hn U hu
  have exc := (lift_cost h v ht).trans (t.exceptional ρ h hn U hu)
  have both := add_le_add reg (mul_le_mul_of_nonneg_left exc hC)
  simp only [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
  rw [lift_residual h v ht]
  by_cases he : U = S
  · subst U
    rw [if_pos rfl, deficit]
    linarith only [both]
  · rw [if_neg he, add_zero]
    have hh := conditional_AT (h.refresh_left (outside v (t.T U))) v
      (pins U (Finset.ssubset_iff_subset_ne.mpr ⟨t.support U hu, he⟩))
    change residual v (liftLaw v ρ π (t.T U)) π U ≤
      C * cost v (liftLaw v ρ π (t.T U)) π U at hh
    linarith only [both, hh]

theorem budget_sum (t : Test v S π θ γ B) (hC : 0 ≤ C) (h : Supported ρ π) :
    ∑ U, t.w U * (∑ j ∈ S, (t.g U j + C * t.b U j) * residual v ρ π {j}) ≤
      (B + C * (γ * θ)) * cost v ρ π S := by
  unfold cost
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (residual_nonneg h v _)
  rw [mul_assoc C γ θ]
  simp only [mul_add, sum_add_distrib, mul_left_comm (t.w _) C, ← mul_sum]
  exact add_le_add (t.regular_budget j hj)
    (mul_le_mul_of_nonneg_left (t.exceptional_budget j hj) hC)

theorem comparison (t : Test v S π θ γ B) (hC : 0 ≤ C)
    (hbalance : B + C * (γ * θ) ≤ θ * C)
    (pins : ∀ U, U ⊂ S → ∀ y, 0 < marginal (outside v U) π y →
      AT v U (given (outside v U) π y) C)
    (h : Supported ρ π) (hn : ∑ x, ρ x = 1) :
    θ * (kl ρ π - C * cost v ρ π S) ≤
      t.w S * deficit v S (liftLaw v ρ π (t.T S)) π C := by
  have bound (U : Finset ι) :
      t.w U * residual v ρ π U ≤
        t.w U * (∑ j ∈ S, (t.g U j + C * t.b U j) * residual v ρ π {j}) +
        if U = S then t.w U * deficit v S (liftLaw v ρ π (t.T S)) π C else 0 := by
    rcases (t.nonneg U).eq_or_lt with hz | hu
    · simp [← hz]
    · rw [← mul_ite_zero, ← mul_add]
      exact mul_le_mul_of_nonneg_left (one_subset t hC pins h hn hu) hu.le
  have hav := (t.retention ρ h hn).trans (sum_le_sum (s := univ) fun U _ => bound U)
  rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)] at hav
  have bg := (budget_sum t hC h).trans
    (mul_le_mul_of_nonneg_right hbalance (cost_nonneg h v S))
  linarith only [hav, bg]

omit [Fintype X] in
/-- If the partition at the full set has an exceptional site, its own
diagonal charge bounds the probability of retaining the full set. -/
theorem full_weight (t : Test v S π θ γ B) (hu : 0 < t.w S) (hne : t.T S ≠ S) :
    t.w S ≤ γ * θ := by
  obtain ⟨i, hi, hnot⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨t.subset S hu, hne⟩)
  calc
    t.w S ≤ t.w S * t.b S i :=
      le_mul_of_one_le_right hu.le (t.diagonal hu i (mem_sdiff.mpr ⟨hi, hnot⟩))
    _ ≤ ∑ U, t.w U * t.b U i :=
      single_le_sum (fun U _ => mul_nonneg (t.nonneg U) (t.charge U i)) (mem_univ _)
    _ ≤ γ * θ := t.exceptional_budget i hi

/-- The fixed point of the lift settles the full-set term. No finite seed
constant, connectivity argument or extremising competitor is required. -/
theorem absorb_full (t : Test v S π θ γ B) (hθ : 0 < θ) (hγ : γ < 1) (hC : 0 ≤ C)
    (hbalance : B + C * (γ * θ) ≤ θ * C) (hπ : ∑ x, π x = 1)
    (pins : ∀ U, U ⊂ S → ∀ y, 0 < marginal (outside v U) π y →
      AT v U (given (outside v U) π y) C) :
    AT v S π C := by
  intro ρ h hn
  have cmp := comparison t hC hbalance pins h hn
  suffices t.w S * deficit v S (liftLaw v ρ π (t.T S)) π C ≤ 0 by
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (cmp.trans this) hθ)
  rcases (t.nonneg S).eq_or_lt with hz | hw
  · rw [← hz, zero_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hw.le
  let τ := liftLaw v ρ π (t.T S)
  have hs : Supported τ π := h.refresh_left _
  have ht : ∑ x, τ x = 1 := (lift_norm h v _).trans hn
  change deficit v S τ π C ≤ 0
  by_cases he : t.T S = S
  · have zh : residual v τ π S = 0 := by
      have hh := lift_idem h v (t.T S)
      change liftLaw v τ π (t.T S) = τ at hh
      rw [he] at hh
      change kl τ (liftLaw v τ π S) = 0
      rw [hh, kl_self]
    exact sub_nonpos.mpr (zh.le.trans (mul_nonneg hC (cost_nonneg hs v S)))
  have less := (full_weight t hw he).trans_lt (mul_lt_of_lt_one_left hθ hγ)
  have hself := comparison t hC hbalance pins hs ht
  have fixed : liftLaw v τ π (t.T S) = τ := lift_idem h v (t.T S)
  rw [fixed] at hself
  have haux : θ * deficit v S τ π C ≤ t.w S * deficit v S τ π C :=
    le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (residual_le hs v (ht.trans hπ.symm) S) _) hθ.le) hself
  by_contra! hd
  exact (not_lt.mpr haux) (mul_lt_mul_of_pos_right less hd)

/-- A pinning-stable family of actual finite laws satisfying the regular and
exceptional row estimates, retention and column budgets tensorises uniformly.
The laws may have arbitrary hard constraints. Zero-probability subsets and
infeasible exterior assignments require no tests. -/
theorem tensorisation (v : ι → Ω → X) (Good : Finset ι → (Ω → ℝ) → Prop)
    (hθ : 0 < θ) (_hγ : 0 ≤ γ) (hγ' : γ < 1) (_hB : 0 ≤ B)
    (norm : ∀ S π, Good S π → ∑ x, π x = 1)
    (tests : ∀ S π, Good S π → Test v S π θ γ B)
    (closed : ∀ S π, Good S π → ∀ U, U ⊂ S → ∀ y, 0 < marginal (outside v U) π y →
      Good U (given (outside v U) π y)) :
    ∀ S π, Good S π → AT v S π (max 1 (B / ((1 - γ) * θ))) := by
  let C := max 1 (B / ((1 - γ) * θ))
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hbalance : B + C * (γ * θ) ≤ θ * C := by
    have hb : B ≤ C * ((1 - γ) * θ) :=
      (div_le_iff₀ (mul_pos (sub_pos.mpr hγ') hθ)).mp (le_max_right _ _)
    linarith only [hb]
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro π hp
    exact absorb_full (tests S π hp) hθ hγ' hC hbalance (norm S π hp)
      (fun U hu y hy => ih U hu _ (closed S π hp U hu y hy))

end Global

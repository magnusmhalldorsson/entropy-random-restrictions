import Criterion

/-!
# The independent restriction corollary on every feasible pinning

The weight of a subset is the expectation of its indicator under the same
sequence of independent decisions used in EntropyBridge.keep. The resulting
criterion replaces retention by uniform entropic independence of the original
reference law. No previously pinned site is tested as a free site.
-/

noncomputable section
namespace Independent
open EntropyBridge Finset

variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X]
  [DecidableEq ι] [DecidableEq X] {μ π ρ : Ω → ℝ}
  {S U : Finset ι} {v : ι → Ω → X} {A p γ Bstar : ℝ}

def weight (S : Finset ι) (p : ℝ) (U : Finset ι) : ℝ :=
  keep S.toList p (fun V => if U = V then 1 else 0)

omit [Fintype ι] in
theorem keep_const (l : List ι) (p c : ℝ) :
    keep l p (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [keep, ih]; ring

omit [Fintype ι] in
theorem keep_sum {J : Type} [Fintype J] (l : List ι) (p : ℝ) (F : J → Finset ι → ℝ) :
    keep l p (fun V => ∑ j, F j V) = ∑ j, keep l p (F j) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih =>
    rw [keep, ih (fun j V => F j (insert i V)), ih]
    simp only [keep, mul_sum, sum_add_distrib]

theorem expectation (S : Finset ι) (p : ℝ) (F : Finset ι → ℝ) :
    ∑ U, weight S p U * F U = keep S.toList p F := by
  let H := fun U V : Finset ι => F U * (if U = V then (1 : ℝ) else 0)
  have hall : (fun V => ∑ U, H U V) = F := by
    funext V
    simp [H]
  rw [← hall, keep_sum]
  simp only [H, weight, keep_mul]
  apply sum_congr rfl
  intro U _
  simp [mul_comm]

theorem weight_sum (S : Finset ι) (p : ℝ) : ∑ U, weight S p U = 1 := by
  simpa using (expectation S p (fun _ => 1)).trans (keep_const S.toList p 1)

omit [Fintype ι] in
theorem weight_nonneg (S : Finset ι) (hp : 0 < p) (hp' : p ≤ 1) (U : Finset ι) :
    0 ≤ weight S p U := by
  rw [← keep_const S.toList p 0]
  apply keep_mono _ hp.le hp'
  intro V _
  split <;> norm_num

omit [Fintype ι] in
theorem support (hp : 0 < p) (hp' : p ≤ 1) (hu : 0 < weight S p U) : U ⊆ S := by
  by_contra h
  apply not_le_of_gt hu
  rw [← keep_const S.toList p 0]
  apply keep_mono _ hp.le hp'
  intro V hv
  have he : U ≠ V := by
    intro hh
    apply h
    simpa [hh] using hv
  simp [he]

theorem pinned_drops (hei : UniformEI v μ A) (pin : Global.Pin v μ S π)
    (h : Supported ρ π) (hu : U ⊆ S) :
    drops (residual v ρ π) U ≤ A * residual v ρ π U := by
  unfold drops
  simp only [residual_drop h v U]
  rw [sum_comm, show residual v ρ π U = _ from kl_conditional h (outside v U), mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum, mul_left_comm A]
  rcases ((h.map (outside v U)).left y).eq_or_lt with hy | hy
  · simp [← hy]
  · have hf := Global.pin_closed pin hu ((h.map _).support y hy)
    obtain ⟨z, hz, he⟩ := hf
    apply mul_le_mul_of_nonneg_left _ hy.le
    rw [he]
    exact hei U z hz _ (he ▸ h.given _ y) (given_sum _ _ hy)

theorem retention (hei : UniformEI v μ A) (pin : Global.Pin v μ S π)
    (hp : 0 < p) (hp' : p ≤ 1) (h : Supported ρ π) (hn : ∑ x, ρ x = 1) :
    p ^ A * kl ρ π ≤ ∑ U, weight S p U * residual v ρ π U := by
  have ht := retain S.toList (nodup_toList S) (residual v ρ π) A
    (fun U hu => pinned_drops hei pin h (by simpa using hu)) hp hp'
  have he : refresh (outside v S) ρ π = refresh (outside v univ) ρ π := by
    apply Partition.same_refresh h
    intro x y hx hy
    exact iff_of_true (Global.pin_fixed pin x y hx hy) (by funext i; simp [outside])
  rw [toList_toFinset] at ht
  have hs : residual v ρ π S = kl ρ π := by
    unfold EntropyBridge.residual
    rw [he]
    exact residual_full h v (hn.trans (Global.pin_norm pin).symm)
  rw [hs] at ht
  rw [expectation]
  exact ht

/-- The tests for a Bernoulli restriction differ from the general tests only
in having an explicit expectation and no separate retention hypothesis. -/
structure Test (Check : Criterion.CheckType Ω ι X) (v : ι → Ω → X)
    (S : Finset ι) (π : Ω → ℝ) (A p γ Bstar : ℝ) where
  T : Finset ι → Finset ι
  g : Finset ι → ι → ℝ
  a : Finset ι → ι → ι → ℝ
  subset : ∀ U ⊆ S, T U ⊆ U
  regular_budget : ∀ j ∈ S,
    keep S.toList p (fun U => Global.goodCharge (T U) (g U) j) ≤ Bstar
  exceptional_budget : ∀ j ∈ S,
    keep S.toList p (fun U => Global.badCharge U (T U) (a U) j) ≤ γ * p ^ A
  regular : ∀ U ⊆ S, Criterion.Regular Check v π (T U) (g U)
  exceptional : ∀ U ⊆ S, ∀ i ∈ U \ T U, Criterion.Exceptional Check v π (T U) i (a U i)

def toTest {Check : Criterion.CheckType Ω ι X}
    (hei : UniformEI v μ A) (pin : Global.Pin v μ S π)
    (hp : 0 < p) (hp' : p ≤ 1) (t : Test Check v S π A p γ Bstar) :
    Criterion.Test Check v S π (p ^ A) γ Bstar where
  w := weight S p
  T := t.T
  g := t.g
  a := t.a
  nonneg := weight_nonneg S hp hp'
  normal := weight_sum S p
  support _ hu := support hp hp' hu
  subset U hu := t.subset U (support hp hp' hu)
  regular_budget j hj := by rw [expectation]; exact t.regular_budget j hj
  exceptional_budget j hj := by rw [expectation]; exact t.exceptional_budget j hj
  retention _ h hn := retention hei pin hp hp' h hn
  regular U hu := t.regular U (support hp hp' hu)
  exceptional U hu := t.exceptional U (support hp hp' hu)

/-- Under uniform entropic independence and the local tests, the same
tensorisation constant works for all feasible pinnings simultaneously. -/
theorem tensorisation (Check : Criterion.CheckType Ω ι X) (sound : Criterion.Sound Check)
    (v : ι → Ω → X) (μ : Ω → ℝ)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y) (hμ : ∀ x, 0 ≤ μ x)
    (hei : UniformEI v μ A) (hp : 0 < p) (hp' : p ≤ 1)
    (hγ : 0 ≤ γ) (hγ' : γ < 1) (hB : 0 ≤ Bstar)
    (tests : ∀ S π, Global.Pin v μ S π → Test Check v S π A p γ Bstar) :
    ∀ S π, Global.Pin v μ S π → Global.AT v S π (max 1 (Bstar / ((1 - γ) * p ^ A))) :=
  Criterion.tensorisation Check sound v μ hv hμ (Real.rpow_pos_of_pos hp A) hγ hγ' hB
    (fun S π pin => toTest hei pin hp hp' (tests S π pin))

end Independent

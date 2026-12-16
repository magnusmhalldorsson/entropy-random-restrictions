import Pinning
import SIApply

/-! # The weighted law in the finite observation framework
The states are precisely positive-mass assignments. A pin is expressed
either by the free set U and an exterior observation (EntropyBridge) or by
the complementary fixed set and a feasible witness (WeightedPotts). -/
open Finset EntropyBridge SpectralEntropy
open scoped Classical
noncomputable section
namespace WeightedPotts
variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ} {δ S η : ℝ}

def κ (δ : ℝ) := min (1/2) (δ/(1+δ))

structure Model (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (δ S η : ℝ) where
  A : V → Finset ℕ
  β : Sym2 V → ℝ
  w : V → ℕ → ℝ
  palette : ∀ i, A i ⊆ range q
  edges : ∀ i j, G.Adj i j → 0 ≤ β s(i,j) ∧ β s(i,j) ≤ 1
  fields : ∀ i, ∀ a ∈ A i, 0 < w i a ∧ w i a ≤ 1
  delta : 0 < δ
  slack : 0 < S
  eta : 0 < η
  eta_lt : η < 1
  surplus : ∀ i, degree G β i + S ≤ total A w i
  relative : ∀ i, δ * degree G β i ≤ S
  penalty : ∀ i j, G.Adj i j → 1 - β s(i,j) ≤ (1-η) * max 1 S

namespace Model
variable (M : Model G q δ S η)
abbrev State := ↥(support G M.A M.β M.w)
def Z := ∑ x ∈ support G M.A M.β M.w, mass G M.β M.w x
def law (x : M.State) := mass G M.β M.w x.val / M.Z
lemma data : Data G M.A M.β M.w (κ δ) q :=
  from_slack M.palette M.edges M.fields M.delta M.slack M.surplus M.relative
lemma Zpos : 0 < M.Z := M.data.partition_pos
lemma law_pos (x : M.State) : 0 < M.law x := div_pos (mem_filter.mp x.property).2 M.Zpos
lemma law_sum : ∑ x, M.law x = 1 := by
  unfold law
  rw [← Finset.sum_div]
  have he : (∑ x : M.State, mass G M.β M.w x.val) = M.Z :=
    (sum_subtype _ (fun _ => Iff.rfl) (mass G M.β M.w)).symm
  rw [he, div_self M.Zpos.ne']

def site (i : V) (x : M.State) : Fin q :=
  ⟨x.val i, mem_range.mp (M.palette i (Fintype.mem_piFinset.mp (mem_filter.mp x.property).1 i))⟩

lemma separates (x y : M.State) (h : ∀ i, M.site i x = M.site i y) : x = y :=
  Subtype.ext (funext fun i => congrArg Fin.val (h i))

lemma agree (U : Finset V) (x y : M.State) :
    outside M.site U x = outside M.site U y ↔ ∀ i ∈ Uᶜ, x.val i = y.val i := by
  constructor
  · intro h i hi
    have h' : M.site i x = M.site i y := by
      simpa [outside,mem_compl.mp hi] using congrFun h i
    exact congrArg Fin.val h'
  · intro h
    funext i
    by_cases hi : i ∈ U
    · simp [outside,hi]
    · simp [outside,hi,show M.site i x = M.site i y from Fin.ext (h i (mem_compl.mpr hi))]

lemma sum_fiber (U : Finset V) (z : M.State) (f : (V → ℕ) → ℝ) :
    (∑ x : M.State with outside M.site U x = outside M.site U z, M.law x * f x.val) =
    (∑ x ∈ fiber G M.A M.β M.w Uᶜ z.val, mass G M.β M.w x * f x) / M.Z := by
  rw [Finset.sum_div]
  refine sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨x.property,(M.agree U x z).mp (mem_filter.mp hx).2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    exact ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,(M.agree _ _ _).mpr hv⟩,rfl⟩
  · intro x _
    exact div_mul_eq_mul_div _ _ _

lemma pin_mean {U : Finset V} {π : M.State → ℝ} (hp : Global.Pin M.site M.law U π) :
    ∃ z : M.State, ∀ f : (V → ℕ) → ℝ, (∑ x, π x * f x.val) =
      conditionalMean G M.A M.β M.w Uᶜ z.val f := by
  obtain ⟨y, hy, rfl⟩ := hp
  obtain ⟨z,hz⟩ : ∃ z, outside M.site U z = y := by
    by_contra! h
    simp [marginal,h] at hy
  subst y
  refine ⟨z, fun f => ?_⟩
  have hd := M.sum_fiber U z (fun _ => 1)
  simp only [mul_one] at hd
  simp only [given, ite_mul, zero_mul, ← sum_filter, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [M.sum_fiber U z f, marginal, hd, div_div_div_cancel_right₀ M.Zpos.ne']
  rfl

theorem spectral (U : Finset V) (π : M.State → ℝ) (hp : Global.Pin M.site M.law U π) :
    Spectral M.site U π (1 / κ δ) := by
  intro g
  obtain ⟨z,hz⟩ := M.pin_mean hp
  have hn := Global.pin_norm hp
  have hv (f : (V → ℕ) → ℝ) : conditionalVar G M.A M.β M.w Uᶜ z.val f =
      SmallTests.var π (fun x => f x.val) := by
    unfold conditionalVar
    rw [← hz f, ← hz]
    simp only [SmallTests.var, sub_sq, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    simp_rw [show ∀ x, π x * (2 * f x.val * (∑ y, π y * f y.val)) =
        2 * (π x * f x.val) * (∑ y, π y * f y.val) from fun x => by ring]
    rw [← sum_mul, ← mul_sum, ← sum_mul, hn]
    ring
  let u := fun (i : V) (a : ℕ) =>
    if i ∈ U then (if h : a < q then g i ⟨a,h⟩ else 0) else 0
  have he (i : V) (x : M.State) :
      u i (x.val i) = if i ∈ U then g i (M.site i x) else 0 := by
    have h : x.val i < q := (M.site i x).isLt
    simp [u,h,site]
  have hs := pinned_variance M.palette M.edges M.fields M.delta M.slack M.surplus M.relative
    Uᶜ z.val ⟨z.val,mem_filter.mpr ⟨z.property,fun _ _ => rfl⟩⟩ u
  simp_rw [hv, he] at hs
  have hd (i : V) : SmallTests.var π (fun x => if i ∈ U then g i (M.site i x) else 0) =
      if i ∈ U then SmallTests.var π (g i ∘ M.site i) else 0 := by
    by_cases h : i ∈ U <;> simp [h,SmallTests.var]
  simp_rw [hd, ← sum_filter, filter_mem_eq_inter, univ_inter] at hs
  exact hs

end Model
end WeightedPotts

import SIReveal
import SITilt
import Reveal
import SmallTests

/-! # One-step costs telescope to an exponential moment
The reference law can have zeros. Both the tilted and reference law are
conditioned on the same next outcome. Only positive tilted branches recur. -/
noncomputable section
namespace SpectralEntropy
open Finset EntropyBridge

variable {Ω ι X : Type} [Fintype Ω] [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {π ν μ : Ω → ℝ} {S : Finset ι} {v : ι → Ω → X}

def gap (H : Ω → ℝ) (t : ℝ) (π ν : Ω → ℝ) :=
  t * (expect ν H - expect π H) - kl ν π

/-- The one-site contribution to the gap in conditional expectations. -/
def charge (H : Ω → ℝ) (t : ℝ) (π ν : Ω → ℝ) (f : Ω → X) : ℝ :=
  t * ((∑ a, marginal f ν a * Reveal.predict π H f a) - expect π H)
    - kl (marginal f ν) (marginal f π)

theorem gap_chain (h : Supported ν π) (H : Ω → ℝ) (t : ℝ) (f : Ω → X) :
    gap H t π ν = charge H t π ν f +
      ∑ a, marginal f ν a * gap H t (given f π a) (given f ν a) := by
  have hs : (∑ a, marginal f ν a * expect (given f ν a) H) = expect ν H := by
    change (∑ a, marginal f ν a * Reveal.predict ν H f a) = _
    simp_rw [Reveal.fibre_average h.left, sum_fiberwise]
    rfl
  have hd := kl_chain h f
  rw [kl_conditional h] at hd
  unfold gap charge
  simp only [mul_sub, sum_sub_distrib]
  simp_rw [mul_left_comm (marginal f ν _) t, ← mul_sum]
  rw [hs, hd]
  unfold Reveal.predict expect
  ring

omit [Fintype X] in
theorem condition_tilt (h : ∀ x, 0 ≤ π x) (hn : ∑ x, π x = 1)
    (F : Ω → ℝ) (f : Ω → X) (a : X) (ha : 0 < marginal f (tilt π F) a) :
    given f (tilt π F) a = tilt (given f π a) F := by
  have hz := (partition_pos h hn F).ne'
  have hp := ((tilt_support h hn F).map f).support a ha
  have hm : partition (given f π a) F =
      marginal f (tilt π F) a * partition π F / marginal f π a := by
    unfold partition
    rw [show (∑ x, π x * Real.exp (F x)) = partition π F by rfl]
    simp only [marginal, tilt, given, sum_filter, ite_mul, zero_mul, div_eq_mul_inv, sum_mul]
    apply sum_congr rfl
    intro x _
    split
    · field_simp
    · ring
  funext x
  change given f (tilt π F) a x = given f π a x * Real.exp (F x) / partition (given f π a) F
  rw [given, hm, given]
  split
  · unfold tilt
    have ha' := ha.ne'
    unfold tilt at ha'
    field_simp
  · simp

omit [Fintype X] in
theorem gap_leaf (hp : Global.Pin v μ ∅ π) (h : Supported ν π) (hn : ∑ x, ν x = 1)
    (H : Ω → ℝ) (hf : ∀ x y, (∀ i, v i x = v i y) → H x = H y) (t : ℝ) :
    t * (expect ν H - expect π H) ≤ kl ν π := by
  obtain ⟨x,hx⟩ : ∃ x, 0 < ν x := by
    by_contra! hh
    have := sum_nonpos (s := univ) fun y _ => hh y
    linarith
  have he (ρ : Ω → ℝ) (hr : ∑ y, ρ y = 1) (hs : Supported ρ π) :
      expect ρ H = H x := by
    calc
      _ = ∑ y, ρ y * H x := by
        refine sum_congr rfl fun y _ => ?_
        rcases (hs.left y).eq_or_lt with hz|hz
        · simp [← hz]
        congr 1
        apply hf
        intro i
        simpa [outside] using congrFun (Global.pin_fixed hp y x (hs.support y hz) (h.support x hx)) i
      _ = _ := by rw [← sum_mul, hr, one_mul]
  rw [he ν hn h, he π (Global.pin_norm hp) ⟨h.right,h.right,fun _ h' => h'⟩, sub_self, mul_zero]
  exact kl_nonneg h (hn.trans (Global.pin_norm hp).symm)

omit [Fintype X] in
lemma pin_same (hp : Global.Pin v μ S π) (h : ∀ x, 0 ≤ π x) : Global.Pin v π S π := by
  have hn := Global.pin_norm hp
  obtain ⟨x,hx⟩ : ∃ x, 0 < π x := by
    by_contra! hh
    have := sum_nonpos (s := univ) fun y _ => hh y
    linarith
  have he (y) (hy : outside v S y ≠ outside v S x) : π y = 0 :=
    le_antisymm (not_lt.mp fun h' => hy (Global.pin_fixed hp y x h' hx)) (h y)
  have hm : marginal (outside v S) π (outside v S x) = 1 := by
    rw [← hn]
    exact sum_subset (filter_subset _ _) fun y hy hw => he y
      (fun hf => hw (mem_filter.mpr ⟨hy,hf⟩))
  refine ⟨outside v S x, hm.symm ▸ zero_lt_one, ?_⟩
  funext y
  rw [given, hm, div_one]
  split
  · rfl
  · exact he _ ‹_›

/-- It suffices to control the sum of the one-site charges at each pinning.
The charge of any one site may exceed its individual budget. -/
theorem reveal_gap (hμ : ∀ x, 0 ≤ μ x) (hp : Global.Pin v μ S π)
    (H : Ω → ℝ) (hf : ∀ x y, (∀ i, v i x = v i y) → H x = H y)
    (F : Ω → ℝ) (b : ι → ℝ) (t : ℝ)
    (hb : ∀ U ⊆ S, ∀ σ, Global.Pin v μ U σ → Global.Pin v π U σ →
      (∑ i ∈ U, charge H t σ (tilt σ F) (v i)) ≤ ∑ i ∈ U, b i) :
    gap H t π (tilt π F) ≤ ∑ i ∈ S, b i := by
  let P := (Ω → ℝ) × (Ω → ℝ)
  let ok := fun (U : Finset ι) (p : P) => U ⊆ S ∧ Global.Pin v μ U p.1 ∧
    Global.Pin v π U p.1 ∧ p.2 = tilt p.1 F
  let child := fun (p : P) i a => (given (v i) p.1 a, given (v i) p.2 a)
  let prob := fun (p : P) i => marginal (v i) p.2
  let D := fun (p : P) => kl p.2 p.1
  let E := fun (p : P) => expect p.2 H - expect p.1 H
  let cost := fun (_ : Finset ι) (p : P) i => charge H t p.1 p.2 (v i)
  have hπ := Global.pin_nonneg hμ hp
  refine adaptive_reveal ok child prob D E b cost t ?_ ?_ ?_ S (π,tilt π F)
    ⟨Subset.refl _, hp, pin_same hp hπ, rfl⟩
  · rintro ⟨σ,τ⟩ ⟨_,hs,_,he⟩
    change τ = tilt σ F at he
    subst τ
    have h := Global.pin_nonneg hμ hs
    exact gap_leaf hs (tilt_support h (Global.pin_norm hs) F)
      (tilt_norm h (Global.pin_norm hs) F) H hf t
  · rintro U ⟨σ,τ⟩ ⟨hu,hs,ht,he⟩
    change τ = tilt σ F at he
    subst τ
    exact hb U hu σ hs ht
  · rintro U ⟨σ,τ⟩ ⟨hu,hs,ht,he⟩ i hi
    change τ = tilt σ F at he
    subst τ
    have h := Global.pin_nonneg hμ hs
    have hn := Global.pin_norm hs
    have hσ := tilt_support h hn F
    refine ⟨(hσ.map (v i)).left, (marginal_sum _ _).trans (tilt_norm h hn F), ?_,
      le_of_eq (gap_chain hσ H t (v i))⟩
    intro a ha
    have hpos := (hσ.map (v i)).support a ha
    exact ⟨(erase_subset _ _).trans hu, SmallTests.pin_more hμ hs i hpos,
      SmallTests.pin_more hπ ht i hpos, condition_tilt h hn F (v i) a ha⟩

import CliqueBounds

/-!
# Cubic-reward mixing bound

The amplification hypothesis follows from the same local test used to
prove tensorisation. We allow arbitrary supported initial distributions.
-/
noncomputable section
open EntropyBridge Finset LocalComparison Block

namespace Block.Tests

/-- Translate the pointwise test of the block comparison into the exterior
test used in the covering argument. A null exterior yields the zero measure. -/
theorem amplify {Ω A C : Type*} [Fintype Ω] [Fintype A] [Fintype C] [DecidableEq C] [DecidableEq A]
    {m : ℕ} {v : Fin m → Ω → A} {π : Ω → ℝ} {D : Cells (Fin m) A C}
    (t : Tests D v π) (hp : ∀ x, 0 ≤ π x) :
    Global.Amplify v π t.K := by
  intro S ν pin i hi a z
  have hν := Global.pin_nonneg hp pin
  by_cases h : marginal (outside v {i}) ν z = 0
  · have hz : given (outside v {i}) ν z = fun _ => 0 := by
      funext x
      simp [given, h]
    rw [hz]
    simpa only [marginal, sum_const_zero] using
      (mul_nonneg (zero_le_one.trans t.K1)
        (show 0 ≤ marginal (v i) ν a from sum_nonneg fun x _ => hν x))
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hx' : 0 < ν x := (hν x).lt_of_ne (Ne.symm hne)
  have hz := (mem_filter.mp hx).2
  obtain ⟨y, _, rfl⟩ := pin
  obtain ⟨he, hpx⟩ := given_positive _ hp hx'
  rw [← hz, nested (outside v S) (outside v {i})
    (refine_obs v (singleton_subset_iff.mpr hi)) hp hx', ← he]
  exact t.amp S i hi x hpx a

end Block.Tests

namespace CliqueBounds.Bounds
variable {Ω : Type} [Fintype Ω] {m : ℕ}
  {v : Fin m → Ω → Fin m} {π ρ : Ω → ℝ} {R n ε : ℝ}
  {c : Fin m → Fin m → Finset (Fin m) → Fin m → (Fin m → Option (Fin m)) → ℝ}
  (bds : Bounds v π n R c)

include bds in
theorem mixing_time (hπ : ∑ x, π x = 1)
    (hv : ∀ x y, (∀ i, v i x = v i y) → x = y)
    (h : Supported ρ π) (hρ : ∑ x, ρ x = 1)
    (he : 0 < ε) (he' : ε ≤ 1/2) {t : ℕ}
    (ht : 1200004 * (m : ℝ) * Real.log (m/ε) ≤ (t:ℝ)) :
    Mixing.tv (Mixing.run (fun i => outside v {i}) π ρ t) π ≤ ε := by
  have hm : (m:ℝ) = R^3 := by simpa only [Fintype.card_fin, bds.cube] using bds.size
  have hpos : 0 < (m:ℝ) := by rw [hm, bds.cube]; exact bds.size_pos
  have hpos' : 0 < m := by exact_mod_cast hpos
  have hg : Real.log bds.test.K ≤ 1*(m:ℝ)^(1:ℝ) := by
    rw [one_mul, Real.rpow_one, hm]
    have hr := bds.pos
    refine (Real.log_le_sub_one_of_pos (show 0 < R^2 by positivity)).trans ?_
    have hb : 0 ≤ R-1 := by linarith [bds.large]
    linarith only [mul_nonneg (sq_nonneg R) hb]
  have ht' := bds.at_bound hπ (fun x y _ _ => hv x y)
  refine Global.mixing_time hpos' (by norm_num : (0:ℝ)<150000) ht' hv
    (bds.test.amplify h.right) bds.test.K1 zero_le_one zero_le_one hg h hρ hπ he he' ?_
  norm_num
  exact ht

end CliqueBounds.Bounds

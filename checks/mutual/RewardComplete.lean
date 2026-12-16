import RewardFinite
/-! The infimum is attained for all n. Uniform boundedness for every n
is equivalent to the eventual polynomial reward condition. -/
noncomputable section
namespace Clique.Range
open Real Filter Topology Finset EntropyBridge
variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {R C D : ℝ} {n : ℕ} {pins : Bool}

theorem valid_mono (hv : Valid n R pins C) (he : C ≤ D) : Valid n R pins D := by
  refine ⟨hv.1.trans he,?_⟩
  intro inst
  have m {S : Finset (Fin n)} {ν : (Fin n → Fin n) → ℝ} (ha : Global.AT v S ν C) :
      Global.AT v S ν D :=
    fun ρ h hn => (ha ρ h hn).trans (mul_le_mul_of_nonneg_right he (Global.cost_nonneg h v S))
  exact ⟨m hv.2.1,fun p S ν hp => m (hv.2.2 p S ν hp)⟩

theorem finite_valid (n : ℕ) (R : ℝ) (pins : Bool) : ∃ C, Valid n R pins C := by
  by_cases h : n = 0
  · subst n
    refine ⟨0, le_rfl,?_⟩
    intro inst
    exact False.elim (inst.out rfl)
  haveI : NeZero n := ⟨h⟩
  obtain ⟨C,hc,ha⟩ := finite_all (Fin n) R
  exact ⟨C,hc,fun [_] => ⟨ha _ _ (Global.pin_root v (law_sum R)),fun _ => ha⟩⟩

theorem attained (n : ℕ) (R : ℝ) (pins : Bool) :
    Valid n R pins (optimal n R pins) := by
  obtain ⟨B,hB⟩ := finite_valid n R pins
  have ne : Set.Nonempty {C | Valid n R pins C} := ⟨B,hB⟩
  refine ⟨le_csInf ne (fun _ h => h.1),?_⟩
  intro inst
  have m {S : Finset (Fin n)} {ν : (Fin n → Fin n) → ℝ}
      (ha : ∀ C, Valid n R pins C → Global.AT v S ν C) :
      Global.AT v S ν (optimal n R pins) := by
    intro ρ h hn
    rcases (Global.cost_nonneg h v S).eq_or_lt with hz|hp
    · simpa only [← hz,mul_zero] using ha B hB ρ h hn
    apply (div_le_iff₀ hp).mp
    exact le_csInf ne (fun C hC => (div_le_iff₀ hp).mpr (ha C hC ρ h hn))
  exact ⟨m (fun _ hv => hv.2.1),fun p S ν hp => m (fun _ hv => hv.2.2 p S ν hp)⟩

theorem bounded_iff (r : ℕ → ℝ) (pins : Bool) (hr : ∀ᶠ n in atTop, 1 ≤ r n) :
    (∃ C, ∀ n, optimal n (r n) pins ≤ C) ↔
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ᶠ n in atTop, r n ≤ (n:ℝ)^(1-δ) := by
  rw [← threshold r pins hr]
  constructor
  · rintro ⟨C,hc⟩
    exact ⟨C,Eventually.of_forall fun n => valid_mono (attained _ _ _) (hc n)⟩
  · rintro ⟨C,hc⟩
    obtain ⟨m,hm⟩ := eventually_atTop.mp hc
    let f (n : ℕ) := optimal n (r n) pins
    refine ⟨max C (∑ n ∈ Finset.range m, f n),fun n => ?_⟩
    by_cases h : m ≤ n
    · exact (below (hm n h)).trans (le_max_left _ _)
    exact (single_le_sum (s:=Finset.range m) (f:=f)
      (fun k _ => (attained k (r k) pins).1) (mem_range.mpr (lt_of_not_ge h))).trans
      (le_max_right _ _)
end Clique.Range

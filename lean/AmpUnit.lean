import Amplification

namespace Global
open EntropyBridge Finset

/-- A normalized law on at least one site forces the amplification bound to be
at least one. Summing over symbols on any positive exterior proves this. -/
theorem Amplify.one_le {Ω X : Type*} [Fintype Ω] [Fintype X] [DecidableEq X]
    {n : ℕ} {v : Fin n → Ω → X} {μ : Ω → ℝ} {K : ℝ}
    (ha : Amplify v μ K) (hn : 0 < n) (hm : ∑ x, μ x = 1) : 1 ≤ K := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨z, hz⟩ : ∃ z, 0 < marginal (outside v {i}) μ z := by
    by_contra! hs
    have hf := sum_nonpos (s := univ) (fun z _ => hs z)
    rw [marginal_sum, hm] at hf
    exact one_pos.not_ge hf
  have hf := sum_le_sum (s := univ) fun a _ => ha univ μ (pin_root v hm) i (mem_univ _) a z
  rw [marginal_sum, given_sum _ _ hz, ← mul_sum, marginal_sum, hm, mul_one] at hf
  exact hf

end Global

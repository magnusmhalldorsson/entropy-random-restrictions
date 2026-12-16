import TreeBlocks
/-! # Refreshing a block in a proposed entropy inequality
Bound uses residuals under the original law, averaged over the exterior.
The updated competitor has zero cost inside the chosen block. Rules.spill
controls the possible increase in each cost outside. A small weighted
boundary lets us save at least half the old price on the block. -/
noncomputable section
open Finset EntropyBridge
namespace Sweep
variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ}
  {U : Finset V} {ε L a b C : ℝ} {m : ℕ} {z : V → ℝ} {B : Finset (Finset V)}
variable {Ω X : Type} [Fintype Ω] [Fintype X] [DecidableEq X]
    {v : V → Ω → X} {μ ρ : Ω → ℝ}

def Bound (v : V → Ω → X) (μ : Ω → ℝ) (U : Finset V) (w : V → ℝ) :=
  ∀ ρ, Supported ρ μ → residual v ρ μ U ≤ ∑ i ∈ U, w i * residual v ρ μ {i}

structure Rules (v : V → Ω → X) (μ : Ω → ℝ) (J : V → V → ℝ) (m : ℕ) (L C : ℝ) : Prop where
  one : 1 ≤ C
  lpos : 0 ≤ L
  nn : ∀ i j, 0 ≤ J i j
  sym : ∀ i j, J i j = J j i
  row : ∀ i, ∑ j, J i j ≤ L
  small : ∀ F : Finset V, 0 < F.card → F.card ≤ m → ∀ ρ, Supported ρ μ →
    residual v ρ μ F ≤ C * ∑ i ∈ F, residual v ρ μ {i}
  spill : ∀ F : Finset V, ∀ j ∉ F, edge J F j ≤ 1/32 → ∀ ρ, Supported ρ μ →
    residual v (Global.liftLaw v ρ μ F) μ {j} ≤
      residual v ρ μ {j} + 32 * edge J F j * (residual v ρ μ F + residual v ρ μ {j})

lemma energy_split (h : Supported ρ μ) (v : V → Ω → X) {F : Finset V} (hf : F ⊆ U) :
    residual v ρ μ U =
    residual v ρ μ F + residual v (Global.liftLaw v ρ μ F) μ U := by
  let f := outside v F
  let g := outside v U
  let k := fun (y : V → Option X) j => if j ∈ U then none else y j
  have hk : k ∘ f = g := Global.project_outside v hf
  have hh : marginal g (refresh f ρ μ) = marginal g ρ := by
    rw [← hk, ← marginal_comp, ← marginal_comp f k ρ, marginal_refresh h]
  have h1 := kl_chain h f
  have h2 := kl_chain h g
  have h3 := kl_chain (h.refresh_left f) g
  rw [kl_refresh h,hh] at h3
  unfold Global.liftLaw EntropyBridge.residual
  change kl ρ (refresh g ρ μ) = kl ρ (refresh f ρ μ) + kl (refresh f ρ μ) (refresh g (refresh f ρ μ) μ)
  linarith only [h1,h2,h3]

def price (a b : ℝ) (z : V → ℝ) (i : V) := a + b * z i

lemma one_step (r : Rules v μ J m L C) (t : Blocks J U m ε z B)
    (he : 0 ≤ ε) (hc : 128*C*ε ≤ 1) (ha : 4*C ≤ a) (hb : a ≤ b)
    (bd : Bound v μ U (price a b z)) {F : Finset V} (hf : F ∈ B)
    (h : Supported ρ μ) :
    residual v ρ μ U + (1/2)*∑ j ∈ F, price a b z j * residual v ρ μ {j} ≤
      (∑ j ∈ U, price a b z j * residual v ρ μ {j}) +
      ∑ j ∈ U \ F, 32 * edge J F j * (price a b z j * residual v ρ μ {j}) := by
  let w := price a b z
  let e := fun j => residual v ρ μ {j}
  let Q := residual v ρ μ F
  let y := ∑ j ∈ U \ F, edge J F j * w j
  have e0 (i) : 0 ≤ e i := Global.residual_nonneg h v _
  have a0 : 0 ≤ a := by linarith [r.one]
  have b0 := a0.trans hb
  have w0 (i) : a ≤ w i := le_add_of_nonneg_right (mul_nonneg b0 (t.pos i))
  have hn := t.inside _ hf
  have hε : ε ≤ 1/32 := by nlinarith [r.one]
  have y0 : 0 ≤ y := sum_nonneg fun j _ =>
    mul_nonneg (edge_nn r.nn _ _) (a0.trans (w0 j))
  have y1 (i) (hi : i ∈ F) : y ≤ ε * w i := by
    have h1 := mul_le_mul_of_nonneg_left (t.cut _ hf i hi) a0
    have h2 := mul_le_mul_of_nonneg_left (t.weighted _ hf i hi) b0
    unfold y w price
    simp only [mul_add,mul_left_comm (edge J F _) b,mul_comm (edge J F _) a,
      sum_add_distrib,← mul_sum]
    linarith
  have hcost : (1+32*y)*Q ≤ (1/2)*∑ i ∈ F, w i * e i := by
    refine (mul_le_mul_of_nonneg_left (r.small F (t.size F hf).1 (t.size F hf).2 ρ h)
      (by positivity : 0 ≤ 1+32*y)).trans ?_
    change _ * (C * ∑ j ∈ F, e j) ≤ _
    rw [← mul_assoc,mul_sum,mul_sum (s := F) (a := (1/2:ℝ))]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (e0 i)
    have h1 := mul_le_mul_of_nonneg_left (y1 i hi) (show 0 ≤ C by linarith [r.one])
    have h2 := mul_le_mul_of_nonneg_right hc (a0.trans (w0 i))
    linarith only [h1,h2,ha,w0 i]
  let τ := Global.liftLaw v ρ μ F
  have hD := bd τ (h.refresh_left _)
  rw [← sum_sdiff hn, sum_eq_zero (s := F) (fun i hi =>
    by rw [show residual v τ μ {i} = 0 from Global.lift_regular h v hi,mul_zero]),add_zero] at hD
  have hx : residual v τ μ U ≤
      (∑ j ∈ U \ F, w j * e j) + 32*y*Q +
      ∑ j ∈ U \ F, 32 * edge J F j * (w j * e j) := by
    refine hD.trans ?_
    unfold y
    rw [mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨k,hk⟩ := card_pos.mp (t.size F hf).1
    have hl := (single_le_sum (f := edge J F) (fun j _ => edge_nn r.nn F j) hj).trans
      ((t.cut F hf k hk).trans hε)
    refine (mul_le_mul_of_nonneg_left (r.spill F j (mem_sdiff.mp hj).2 hl ρ h)
      (a0.trans (w0 j))).trans ?_
    exact le_of_eq (by unfold w e Q; ring)
  rw [energy_split h v hn,← sum_sdiff hn]
  change Q + residual v τ μ U + (1/2)*∑ j ∈ F, w j * e j ≤
    ((∑ j ∈ U \ F, w j * e j) + ∑ j ∈ F, w j * e j) +
     ∑ j ∈ U \ F, 32 * edge J F j * (w j * e j)
  linarith only [hcost,hx]
end Sweep

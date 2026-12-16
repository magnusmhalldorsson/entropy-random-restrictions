import PinnedClique

/-! # Truncating the reveal calculation at a common prefix

Instead of comparing with a full heat-bath update, compare with the
reference probability conditional on the sites preceding the target.
Every target uses the same order, so all input costs have one chain rule.
-/
noncomputable section
namespace Prefix
open EntropyBridge Finset Block LocalComparison CliqueBounds CliqueBounds.Bounds
variable {Ω V : Type} [Fintype Ω] [Fintype V] [DecidableEq V]
  {v : V → Ω → V} {π ν ρ : Ω → ℝ} {S : Finset V} {i : V} {n R : ℝ}
  {c : V → V → Finset V → V → (V → Option V) → ℝ}

theorem full_given (h : ∑ x, π x = 1) (v : V → Ω → V) (x : Ω) :
    given (outside v univ) π (outside v univ x) = π := by
  have he (z : Ω) : outside v univ z = outside v univ x := by funext i; simp [outside]
  have hm : marginal (outside v univ) π (outside v univ x) = 1 := by
    simp only [marginal, sum_filter, he, if_true,h]
  funext z
  rw [given, if_pos (he _), hm, div_one]

theorem full_prob (h : ∑ x, π x = 1) (v : V → Ω → V) (x : Ω) (i a : V) :
    prob v π univ i x a = marginal (v i) π a := by rw [prob,full_given h]

variable (bds : Bounds v π n R c) (hπ : ∀ x, 0 ≤ π x) (hp : Global.Pin v π S ν)
include bds hπ hp

theorem marginal_floor (hi : i ∈ S) (a : V) :
    1/(n*R) ≤ marginal (v i) ν a := by
  have ht := Global.pin_norm hp
  obtain ⟨x,_,hne⟩ := exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  have hx : 0 < ν x := (Global.pin_nonneg hπ hp x).lt_of_ne (Ne.symm hne)
  rw [← full_prob ht v x, prob_inter hπ hp hx, univ_inter]
  exact (bds.probRange S i hi x (pin_support hπ hp hx) a).1

theorem ampl (hi : i ∈ S) {J : Finset V} (hJ : i ∈ J) (x : Ω) (hx : 0 < ν x) (a : V) :
    prob v ν J i x a ≤ R^2 * marginal (v i) ν a := by
  rw [prob_inter hπ hp hx]
  refine (bds.probRange _ i (mem_inter.mpr ⟨hJ,hi⟩) x (pin_support hπ hp hx) a).2.trans ?_
  have hR := bds.pos
  have hn := bds.size_pos
  exact le_trans (le_of_eq (by field_simp))
    (mul_le_mul_of_nonneg_left (marginal_floor bds hπ hp hi a) (sq_nonneg R))

theorem prefix_row (hi : i ∈ S) (J : V → Finset V) (F : Finset V)
    (valid : ∀ j ∈ F, i ∈ J j ∧ j ∈ J j ∧ i ≠ j) (x : Ω) (hx : 0 < ν x) (a : V) :
    ∑ j ∈ F, ∑ b, |diff v ν (J j) i j (centre v ν S c i a (J j) j) x a b| *
      prob v ν (J j) j x b ≤ 16 * marginal (v i) ν a := by
  have hn := bds.size_pos
  have hr := bds.pos
  refine (sum_le_sum fun j hj => sum_le_sum fun b _ =>
    bds.pin_input hπ hp (valid j hj).1 (valid j hj).2.1 (valid j hj).2.2 hx a b).trans ?_
  simp only [if_pos hi]
  calc
    _ ≤ ∑ j, ∑ b, L n R (i,a) (j,b) * (2/n) :=
      sum_le_univ_sum_of_nonneg fun j => sum_nonneg fun b _ =>
        mul_nonneg (L_nonneg hr hn _ _) (by positivity)
    _ ≤ 8/R * (2/n) := by
      simp_rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (row_sum bds.size bds.large bds.cube i a) (by positivity)
    _ = 16 * (1/(n*R)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (marginal_floor bds hπ hp hi a) (by norm_num)

/-- A truncated analogue of the one-symbol estimate. The input discrepancy
is measured just before revealing the input, in a single global order. -/
theorem truncated (h : Supported ρ ν) (hn : ∑ x, ρ x = 1)
    (hi : i ∈ S) (J : V → Finset V) (F : Finset V)
    (valid : ∀ j ∈ F, i ∈ J j ∧ j ∈ J j ∧ i ≠ j)
    (path : ∀ f : Finset V → ℝ, f (J i) - f univ =
      ∑ j ∈ F, (f ((J j).erase j) - f (J j))) (a : V) :
    hell (∑ z, ρ z * prob v ν (J i) i z a) (marginal (v i) ν a) ≤
      258 * ∑ z, ρ z * ∑ j ∈ F, ∑ b,
        |diff v ν (J j) i j (centre v ν S c i a (J j) j) z a b| * gap v ρ ν (J j) j z b := by
  let D := fun j x b => diff v ν (J j) i j (centre v ν S c i a (J j) j) x a b
  let W := fun t : Ω × V × V => ρ t.1 * |D t.2.1 t.1 t.2.2|
  let p := fun t : Ω × V × V => prob v ρ (J t.2.1) t.2.1 t.1 t.2.2
  let q := fun t : Ω × V × V => prob v ν (J t.2.1) t.2.1 t.1 t.2.2
  let T : Finset (Ω × V × V) := univ ×ˢ (F ×ˢ univ)
  have hrow : ∑ t ∈ T, W t * q t ≤ 16 * marginal (v i) ν a := by
    simp only [T,W,q,sum_product,mul_assoc,← mul_sum]
    calc
      _ ≤ ∑ z, ρ z * (16 * marginal (v i) ν a) := by
        refine sum_le_sum fun z _ => ?_
        rcases (h.left z).eq_or_lt with hz|hz
        · simp [← hz]
        exact mul_le_mul_of_nonneg_left (prefix_row bds hπ hp hi J F valid z (h.support z hz) a) hz.le
      _ = _ := by rw [← sum_mul,hn,one_mul]
  have htel : |(∑ z, ρ z * prob v ν (J i) i z a) - marginal (v i) ν a| ≤
      ∑ t ∈ T, W t * |p t - q t| := by
    have h₀ : ∑ z, ρ z * prob v ν univ i z a = marginal (v i) ν a := by
      simp_rw [full_prob (Global.pin_norm hp)]
      rw [← sum_mul, hn, one_mul]
    rw [← h₀, path (fun U => ∑ z, ρ z * prob v ν U i z a)]
    simp only [T,W,p,q,sum_product]
    rw [sum_comm (s:=univ) (t:=F)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    obtain ⟨x,_,_⟩ := exists_ne_zero_of_sum_ne_zero (hn.trans_ne one_ne_zero)
    have hd := increment_pin h v i j a (J j) (subset_univ _)
      (outside v univ x) (centre v ν S c i a (J j) j)
    simp only [full_given hn] at hd
    rw [hd]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [abs_mul,abs_of_nonneg (h.left z)]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (h.left z)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun b _ => ?_
    rw [abs_mul,mul_assoc,mul_comm |prob v ρ _ _ _ _ - _|]
  have hu := sum_nonneg (s:=univ) fun z _ =>
    mul_nonneg (h.left z) ((p_support h v (J i) i z).right a)
  have hh := transfer T W p q hu ((h.map (v i)).right a) (by norm_num : (0:ℝ) ≤ 16)
    (fun t => mul_nonneg (h.left _) (abs_nonneg _))
    (fun t => (p_support h v _ _ _).left _) (fun t => (p_support h v _ _ _).right _) hrow htel
  rw [show (2+16*16:ℝ)=258 by norm_num] at hh
  simpa only [T,W,p,q,D,sum_product,mul_assoc,← mul_sum,gap] using hh
end Prefix

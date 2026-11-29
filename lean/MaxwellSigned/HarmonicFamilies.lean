import Mathlib
import MaxwellSigned.Coulomb3D
import MaxwellSigned.LegendreHarmonics
import MaxwellSigned.FourFamilies
import MaxwellSigned.AsymptoticBound
import MaxwellSigned.SignedMultipole

/-!
# Multiscale 3-Shell + Generalized ABK Hyperbola Equilibria for Signed Harmonics

Proves Theorem A (`signed_harmonic_3M2_equilibria`): for every odd `M ≥ 3`,
there exists a coefficient vector `c : Fin ((M + 1) / 2) → ℝ` such that the
3D harmonic polynomial
`targetHarmonic M c x = ∑ m, c m * solidZonal (2*(m+1)) e3 x + sectoralH M (x 0) (x 1) (x 2)`
possesses `critCount M = 3M² - 3M + 3` pairwise distinct strictly nondegenerate
critical points in `ℝ³`, organized into five radially/geometrically separated families:
1. Origin: `1` equilibrium at `x = 0`.
2. Shell 0: `M * (M - 3)` equilibria at radius `‖x‖ ~ ε₀` near the Chebyshev critical circles on `z = 0`.
3. Shell 1: `M * (M - 2)` equilibria at radius `‖x‖ ~ 1` (inner sectoral-zonal resonance `d = M - 1`).
4. Outer Axial: `2` equilibria on the `z`-axis at `z ≈ ±z₀`, `z₀ = √((M - 1) R₂ / (M + 1))`.
5. Generalized ABK Hyperbola: `2 * M` equilibria at `(r, z) ≈ (r₀, ±z₀)`.
6. Shell 2: `M²` equilibria at radius `‖x‖ ~ R₂` (outer sectoral-zonal resonance `d = M + 1`).
-/

namespace MaxwellSigned

open Real Polynomial Matrix BigOperators

/-! ## Section 1: Multivariable Chain Rule & Smooth 3D Chart Transfer -/

/-- If `f : ℝ³ → ℝ` has all three coordinate partial derivatives everywhere and they are
    continuous at `x₀`, then `f` is Fréchet differentiable at `x₀` with total derivative
    `v ↦ ∑ i, df x₀ i * v i`. -/
lemma hasFDerivAt_of_partial_derivs {f : (Fin 3 → ℝ) → ℝ} {df : (Fin 3 → ℝ) → Fin 3 → ℝ}
    {x₀ : Fin 3 → ℝ}
    (hd : ∀ x : Fin 3 → ℝ, ∀ i : Fin 3, HasDerivAt (fun s => f (Function.update x i s)) (df x i) (x i))
    (hcont : ∀ i : Fin 3, ContinuousAt (fun x => df x i) x₀) :
    HasFDerivAt f (∑ i : Fin 3, (df x₀ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x₀ := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ∑ i : Fin 3, (df x₀ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hev : ∀ᶠ x in nhds x₀, ∀ i : Fin 3, |df x i - df x₀ i| ≤ c / 3 := by
    rw [Filter.eventually_all]; intro i
    have hlt : |df x₀ i - df x₀ i| < c / 3 := by simp; linarith
    have h1 := ((hcont i).sub continuousAt_const).abs.eventually (Iio_mem_nhds hlt)
    exact h1.mono (fun x hx => le_of_lt hx)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hL_eval : L h = df x₀ 0 * h 0 + df x₀ 1 * h 1 + df x₀ 2 * h 2 := by
    dsimp only [L]
    simp [Fin.sum_univ_three]
  -- Telescoping intermediate points `p0 = x₀`, `p1 = x₀ + (h 0, 0, 0)`, `p2 = x₀ + (h 0, h 1, 0)`, `p3 = x₀ + h`
  let p0 : Fin 3 → ℝ := x₀
  let p1 : Fin 3 → ℝ := Function.update p0 0 (x₀ 0 + h 0)
  let p2 : Fin 3 → ℝ := Function.update p1 1 (x₀ 1 + h 1)
  let p3 : Fin 3 → ℝ := Function.update p2 2 (x₀ 2 + h 2)
  have hp3 : p3 = x₀ + h := by
    ext j; fin_cases j <;> simp [p3, p2, p1, p0, Function.update]
  -- 1D MVT along coordinate `i` from `p` to `Function.update p i (x₀ i + h i)`
  have hmvt : ∀ (p : Fin 3 → ℝ) (i : Fin 3),
      p i = x₀ i →
      (∀ j : Fin 3, j ≠ i → |p j - x₀ j| ≤ ‖h‖) →
      |f (Function.update p i (x₀ i + h i)) - f p - df x₀ i * h i| ≤ (c / 3) * ‖h‖ := by
    intro p i hpi hp_other
    let g : ℝ → ℝ := fun t => f (Function.update p i t) - df x₀ i * t
    have hg_d : ∀ t : ℝ, HasDerivAt g (df (Function.update p i t) i - df x₀ i) t := by
      intro t
      have h1 := hd (Function.update p i t) i
      simp only [Function.update_idem, Function.update_self] at h1
      exact h1.sub ((hasDerivAt_id t).const_mul (df x₀ i) |>.congr_deriv (by ring))
    have hdiff : g (x₀ i + h i) - g (x₀ i) =
        f (Function.update p i (x₀ i + h i)) - f p - df x₀ i * h i := by
      dsimp only [g]
      have hup : Function.update p i (x₀ i) = p := by rw [← hpi, Function.update_eq_self]
      rw [hup]; ring
    rw [← hdiff]
    have hhi_le : |h i| ≤ ‖h‖ := norm_le_pi_norm h i
    have hbound : ∀ t ∈ Set.uIcc (x₀ i) (x₀ i + h i), |df (Function.update p i t) i - df x₀ i| ≤ c / 3 := by
      intro t ht
      have hdist_pt : dist (Function.update p i t) x₀ < r := by
        rw [dist_pi_lt_iff hr_pos]
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Real.dist_eq]
          have h1 : |t - x₀ j| ≤ |h j| := by
            rw [Set.mem_uIcc] at ht
            rcases ht with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ <;> rw [abs_le] <;>
              constructor <;> linarith [le_abs_self (h j), neg_abs_le (h j)]
          exact lt_of_le_of_lt (le_trans h1 hhi_le) hh
        · simp only [Function.update_of_ne hj, Real.dist_eq]
          exact lt_of_le_of_lt (hp_other j hj) hh
      exact hr hdist_pt i
    -- Apply MVT on `[min a b, max a b]`
    rcases le_or_gt (x₀ i) (x₀ i + h i) with hle | hgt
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, sub_self, abs_zero]; positivity
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => df (Function.update p i t) i - df x₀ i) hlt
          (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
          (fun t _ => hg_d t)
        have hξ_mem : ξ ∈ Set.uIcc (x₀ i) (x₀ i + h i) := by
          rw [Set.uIcc_of_le hle]; exact Set.Ioo_subset_Icc_self hξ
        have hlen : x₀ i + h i - x₀ i = h i := by ring
        have hval : g (x₀ i + h i) - g (x₀ i) = (df (Function.update p i ξ) i - df x₀ i) * h i := by
          have hne : x₀ i + h i - x₀ i ≠ 0 := by linarith
          field_simp [hne] at hslope; linarith
        rw [hval, abs_mul]
        exact mul_le_mul (hbound ξ hξ_mem) hhi_le (abs_nonneg _) (by linarith)
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => df (Function.update p i t) i - df x₀ i) hgt
        (fun t _ => (hg_d t).continuousAt.continuousWithinAt)
        (fun t _ => hg_d t)
      have hξ_mem : ξ ∈ Set.uIcc (x₀ i) (x₀ i + h i) := by
        rw [Set.uIcc_of_ge (le_of_lt hgt)]; exact Set.Ioo_subset_Icc_self hξ
      have hval : g (x₀ i) - g (x₀ i + h i) = (df (Function.update p i ξ) i - df x₀ i) * (-h i) := by
        have hne : x₀ i - (x₀ i + h i) ≠ 0 := by linarith
        field_simp [hne] at hslope; linarith
      rw [← abs_neg, neg_sub, hval, abs_mul, abs_neg]
      exact mul_le_mul (hbound ξ hξ_mem) hhi_le (abs_nonneg _) (by linarith)
  have hb0 := hmvt p0 0 rfl (fun j _ => by simp [p0, norm_nonneg])
  have hb1 := hmvt p1 1 (by simp [p1, p0]) (fun j hj => by
    match j with
    | 0 => simp only [p1, p0, Function.update_self, add_sub_cancel_left]; exact norm_le_pi_norm h 0
    | 1 => exact absurd rfl hj
    | 2 => simp [p1, p0, norm_nonneg])
  have hb2 := hmvt p2 2 (by simp [p2, p1, p0]) (fun j hj => by
    match j with
    | 0 =>
      simp only [p2, p1, p0, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_self, add_sub_cancel_left]
      exact norm_le_pi_norm h 0
    | 1 =>
      simp only [p2, p1, p0, Function.update_self, add_sub_cancel_left]
      exact norm_le_pi_norm h 1
    | 2 => exact absurd rfl hj)
  rw [Real.norm_eq_abs, hL_eval, ← hp3]
  have hsum_eq : f p3 - f x₀ - (df x₀ 0 * h 0 + df x₀ 1 * h 1 + df x₀ 2 * h 2) =
      (f p1 - f p0 - df x₀ 0 * h 0) + (f p2 - f p1 - df x₀ 1 * h 1) + (f p3 - f p2 - df x₀ 2 * h 2) := by
    dsimp only [p0]; ring
  rw [hsum_eq]
  have htri : ∀ a b d : ℝ, |a + b + d| ≤ |a| + |b| + |d| := fun a b d =>
    le_trans (abs_add_le (a + b) d) (add_le_add (abs_add_le a b) le_rfl)
  linarith [htri (f p1 - f p0 - df x₀ 0 * h 0) (f p2 - f p1 - df x₀ 1 * h 1) (f p3 - f p2 - df x₀ 2 * h 2)]

set_option maxHeartbeats 400000 in
/-- Smooth 3D chart transfer of gradient vanishing and Hessian transformation:
    if `F` is `IsSmoothC2`, `Φ : ℝ³ → ℝ³` is `C²` on an open neighborhood `U` of `q₀` with
    `det (JΦ q₀) ≠ 0`, and `G = F ∘ Φ` satisfies `grad3D G q₀ = 0`, then
    `grad3D F (Φ q₀) = 0` and `hess3D (F ∘ Φ) q₀ = (JΦ q₀)ᵀ * hess3D F (Φ q₀) * JΦ q₀`! -/
theorem smooth_chart_grad_hess {F : (Fin 3 → ℝ) → ℝ} (hF : IsSmoothC2 F)
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {JΦ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {HΦ : Fin 3 → Fin 3 → Fin 3 → ℝ} {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {q₀ : Fin 3 → ℝ} (hq₀ : q₀ ∈ U)
    (hΦ_d1 : ∀ q ∈ U, ∀ m i : Fin 3,
      HasDerivAt (fun s => Φ (Function.update q i s) m) (JΦ q m i) (q i))
    (hΦ_d2 : ∀ m i k : Fin 3,
      HasDerivAt (fun s => JΦ (Function.update q₀ k s) m i) (HΦ m i k) (q₀ k))
    (hdetΦ : Matrix.det (JΦ q₀) ≠ 0)
    (hG_grad : ∀ i : Fin 3, grad3D (fun q => F (Φ q)) q₀ i = 0) :
    (∀ m : Fin 3, grad3D F (Φ q₀) m = 0) ∧
      hess3D (fun w => F (Φ w)) q₀ = (JΦ q₀)ᵀ * hess3D F (Φ q₀) * JΦ q₀ := by
  -- Step 1: First derivative of `G = F ∘ Φ` at every `q ∈ U`
  have hG_d1 : ∀ q ∈ U, ∀ i : Fin 3,
      HasDerivAt (fun s => F (Φ (Function.update q i s)))
        (∑ m : Fin 3, grad3D F (Φ q) m * JΦ q m i) (q i) := by
    intro q hq i
    have hF_fd : HasFDerivAt F
        (∑ m : Fin 3, (grad3D F (Φ q) m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m)
        (Φ (Function.update q i (q i))) := by
      rw [Function.update_eq_self]
      exact hasFDerivAt_of_partial_derivs (df := fun x m => grad3D F x m)
        (fun x m => hF.hasDeriv1 x m) (fun m => (hF.cont1 m).continuousAt)
    have hΦ_pi : HasDerivAt (fun s => Φ (Function.update q i s)) (fun m => JΦ q m i) (q i) :=
      hasDerivAt_pi.mpr (fun m => hΦ_d1 q hq m i)
    have hcomp := hF_fd.comp_hasDerivAt (q i) hΦ_pi
    simpa [Function.comp_def] using hcomp
  have hG_g_eq : ∀ q ∈ U, ∀ i : Fin 3,
      grad3D (fun w => F (Φ w)) q i = ∑ m : Fin 3, grad3D F (Φ q) m * JΦ q m i :=
    fun q hq i => (hG_d1 q hq i).deriv
  -- Step 2: Deduce `grad3D F (Φ q₀) = 0` from `(JΦ q₀)ᵀ *ᵥ grad3D F (Φ q₀) = 0` and `det (JΦ q₀) ≠ 0`!
  have hF_grad : ∀ m : Fin 3, grad3D F (Φ q₀) m = 0 := by
    have hmv : (JΦ q₀)ᵀ *ᵥ grad3D F (Φ q₀) = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
      have h0 := hG_grad i
      rw [hG_g_eq q₀ hq₀ i] at h0
      rw [← h0]; apply Finset.sum_congr rfl; intro m _; ring
    have hdetT : ((JΦ q₀)ᵀ).det ≠ 0 := by rwa [Matrix.det_transpose]
    have hunit : IsUnit ((JΦ q₀)ᵀ).det := isUnit_iff_ne_zero.mpr hdetT
    have hzero : grad3D F (Φ q₀) = 0 := by
      calc grad3D F (Φ q₀)
          = (((JΦ q₀)ᵀ)⁻¹ * (JΦ q₀)ᵀ) *ᵥ grad3D F (Φ q₀) := by
              rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
        _ = ((JΦ q₀)ᵀ)⁻¹ *ᵥ ((JΦ q₀)ᵀ *ᵥ grad3D F (Φ q₀)) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmv, Matrix.mulVec_zero]
    intro m; exact congrFun hzero m
  -- Step 3: Compute `hess3D (F ∘ Φ) q₀ = (JΦ q₀)ᵀ * hess3D F (Φ q₀) * JΦ q₀`!
  have hG_h_eq : hess3D (fun w => F (Φ w)) q₀ = (JΦ q₀)ᵀ * hess3D F (Φ q₀) * JΦ q₀ := by
    ext i k
    have hev : (fun s => grad3D (fun w => F (Φ w)) (Function.update q₀ k s) i) =ᶠ[nhds (q₀ k)]
        (fun s => ∑ m : Fin 3, grad3D F (Φ (Function.update q₀ k s)) m * JΦ (Function.update q₀ k s) m i) := by
      have hcont : Continuous (fun s : ℝ => Function.update q₀ k s) := by
        rw [continuous_pi_iff]; intro j
        by_cases hj : j = k
        · subst hj; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hj] using continuous_const
      have hmem : (fun s : ℝ => Function.update q₀ k s) ⁻¹' U ∈ nhds (q₀ k) := by
        apply IsOpen.mem_nhds (hU.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hq₀
      filter_upwards [hmem] with s hs
      exact hG_g_eq _ hs i
    have hterm_d : ∀ m : Fin 3,
        HasDerivAt (fun s => grad3D F (Φ (Function.update q₀ k s)) m * JΦ (Function.update q₀ k s) m i)
          ((∑ l : Fin 3, hess3D F (Φ q₀) m l * JΦ q₀ l k) * JΦ q₀ m i +
            grad3D F (Φ q₀) m * HΦ m i k) (q₀ k) := by
      intro m
      have hg_fd : HasFDerivAt (fun x => grad3D F x m)
          (∑ l : Fin 3, (hess3D F (Φ q₀) m l) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) l)
          (Φ (Function.update q₀ k (q₀ k))) := by
        rw [Function.update_eq_self]
        exact hasFDerivAt_of_partial_derivs (f := fun x => grad3D F x m) (df := fun x l => hess3D F x m l)
          (fun x l => hF.hasDeriv2 x m l) (fun l => (hF.cont2 m l).continuousAt)
      have hΦ_pi : HasDerivAt (fun s => Φ (Function.update q₀ k s)) (fun l => JΦ q₀ l k) (q₀ k) :=
        hasDerivAt_pi.mpr (fun l => hΦ_d1 q₀ hq₀ l k)
      have hg_comp : HasDerivAt (fun s => grad3D F (Φ (Function.update q₀ k s)) m)
          (∑ l : Fin 3, hess3D F (Φ q₀) m l * JΦ q₀ l k) (q₀ k) := by
        simpa [Function.comp_def] using hg_fd.comp_hasDerivAt (q₀ k) hΦ_pi
      have hmul := hg_comp.fun_mul (hΦ_d2 m i k)
      simpa [Function.update_eq_self] using hmul
    have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) (fun m (_ : m ∈ Finset.univ) => hterm_d m)
    change deriv (fun s => grad3D (fun w => F (Φ w)) (Function.update q₀ k s) i) (q₀ k) = _
    rw [Filter.EventuallyEq.deriv_eq hev, hsum_d.deriv]
    have h0term : ∀ m : Fin 3, grad3D F (Φ q₀) m * HΦ m i k = 0 := fun m => by rw [hF_grad m, zero_mul]
    simp_rw [h0term, add_zero]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro m _; ring
  exact ⟨hF_grad, hG_h_eq⟩

/-- Smooth 3D chart transfer of nondegenerate critical points:
    if `F` is `IsSmoothC2`, `Φ : ℝ³ → ℝ³` is `C²` on an open neighborhood `U` of `q₀` with
    `Φ q₀ = p₀` and `det (JΦ q₀) ≠ 0`, and `G = F ∘ Φ` satisfies `grad3D G q₀ = 0` and
    `det (hess3D G q₀) ≠ 0`, then `grad3D F p₀ = 0` and `det (hess3D F p₀) ≠ 0`! -/
theorem nondeg_of_smooth_chart {F : (Fin 3 → ℝ) → ℝ} (hF : IsSmoothC2 F)
    {Φ : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {JΦ : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {HΦ : Fin 3 → Fin 3 → Fin 3 → ℝ} {U : Set (Fin 3 → ℝ)} (hU : IsOpen U)
    {q₀ : Fin 3 → ℝ} (hq₀ : q₀ ∈ U)
    (hΦ_d1 : ∀ q ∈ U, ∀ m i : Fin 3,
      HasDerivAt (fun s => Φ (Function.update q i s) m) (JΦ q m i) (q i))
    (hΦ_d2 : ∀ m i k : Fin 3,
      HasDerivAt (fun s => JΦ (Function.update q₀ k s) m i) (HΦ m i k) (q₀ k))
    (hdetΦ : Matrix.det (JΦ q₀) ≠ 0)
    (hG_grad : ∀ i : Fin 3, grad3D (fun q => F (Φ q)) q₀ i = 0)
    (hG_hess : Matrix.det (hess3D (fun q => F (Φ q)) q₀) ≠ 0) :
    (∀ m : Fin 3, grad3D F (Φ q₀) m = 0) ∧ Matrix.det (hess3D F (Φ q₀)) ≠ 0 := by
  obtain ⟨hF_grad, hG_h_eq⟩ := smooth_chart_grad_hess hF hU hq₀ hΦ_d1 hΦ_d2 hdetΦ hG_grad
  refine ⟨hF_grad, ?_⟩
  intro hdet0
  rw [hG_h_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet0, mul_zero, zero_mul] at hG_hess
  exact hG_hess rfl

/-- Special case of `nondeg_of_smooth_chart` for an affine shift + scaling `x = x₀ + r • u`,
    combined with scalar multiplication by `λ ≠ 0`:
    if `F` is `IsSmoothC2` and `G u = (F (x₀ + r • u) - c₀) / λ` has a nondegenerate critical point at `u₀`,
    then `F` has a nondegenerate critical point at `x₀ + r • u₀`! -/
theorem nondeg_of_affine_rescaled {F : (Fin 3 → ℝ) → ℝ} (hF : IsSmoothC2 F)
    {x₀ u₀ : Fin 3 → ℝ} {r c₀ lam : ℝ} (hr : r ≠ 0) (hlam : lam ≠ 0)
    (hG_grad : ∀ i : Fin 3, grad3D (fun u => (F (x₀ + r • u) - c₀) / lam) u₀ i = 0)
    (hG_hess : Matrix.det (hess3D (fun u => (F (x₀ + r • u) - c₀) / lam) u₀) ≠ 0) :
    (∀ m : Fin 3, grad3D F (x₀ + r • u₀) m = 0) ∧ Matrix.det (hess3D F (x₀ + r • u₀)) ≠ 0 := by
  -- First strip `- c₀` and `/ lam`!
  let G0 : (Fin 3 → ℝ) → ℝ := fun u => F (x₀ + r • u)
  have hΦ_d1 : ∀ q ∈ (Set.univ : Set (Fin 3 → ℝ)), ∀ m i : Fin 3,
      HasDerivAt (fun s => (x₀ + r • Function.update q i s) m) ((r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) m i) (q i) := by
    intro q _ m i
    by_cases hmi : m = i
    · subst hmi
      have hfn : (fun s => (x₀ + r • Function.update q m s) m) = (fun s => x₀ m + r * s) := by
        ext s; simp [Function.update]
      rw [hfn]
      simpa [Matrix.smul_apply, Matrix.one_apply_eq] using
        ((hasDerivAt_id (q m)).const_mul r).const_add (x₀ m)
    · have hfn : (fun s => (x₀ + r • Function.update q i s) m) = (fun _ => x₀ m + r * q m) := by
        ext s; simp [Function.update, hmi]
      rw [hfn]
      simpa [Matrix.smul_apply, Matrix.one_apply_ne hmi] using hasDerivAt_const (q i) (x₀ m + r * q m)
  have hG0_d1 : ∀ q : Fin 3 → ℝ, ∀ i : Fin 3,
      HasDerivAt (fun s => G0 (Function.update q i s)) (r * grad3D F (x₀ + r • q) i) (q i) := by
    intro q i
    have hF_fd : HasFDerivAt F
        (∑ m : Fin 3, (grad3D F (x₀ + r • q) m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m)
        (x₀ + r • Function.update q i (q i)) := by
      rw [Function.update_eq_self]
      exact hasFDerivAt_of_partial_derivs (fun x m => hF.hasDeriv1 x m) (fun m => (hF.cont1 m).continuousAt)
    have hΦ_pi : HasDerivAt (fun s => x₀ + r • Function.update q i s)
        (fun m => (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) m i) (q i) :=
      hasDerivAt_pi.mpr (fun m => hΦ_d1 q (Set.mem_univ q) m i)
    have hcomp := hF_fd.comp_hasDerivAt (q i) hΦ_pi
    have hsum : (∑ m : Fin 3, grad3D F (x₀ + r • q) m * (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) m i) =
        r * grad3D F (x₀ + r • q) i := by
      rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro m _ hm; simp [Matrix.one_apply_ne hm]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have h1 : HasDerivAt (fun s => G0 (Function.update q i s))
        (∑ m : Fin 3, grad3D F (x₀ + r • q) m * (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) m i) (q i) := by
      simpa [G0, Function.comp_def] using hcomp
    exact h1.congr_deriv hsum
  have hG_g : ∀ q : Fin 3 → ℝ, ∀ i : Fin 3,
      grad3D (fun u => (F (x₀ + r • u) - c₀) / lam) q i = grad3D G0 q i / lam := by
    intro q i
    have h1 := ((hG0_d1 q i).sub_const c₀).div_const lam
    rw [← (hG0_d1 q i).deriv] at h1
    exact h1.deriv
  have hG0_g0 : ∀ i : Fin 3, grad3D G0 u₀ i = 0 := by
    intro i
    have h0 := hG_grad i
    rw [hG_g u₀ i, div_eq_zero_iff] at h0
    exact h0.resolve_right hlam
  have hG0_h : hess3D (fun u => (F (x₀ + r • u) - c₀) / lam) u₀ = lam⁻¹ • hess3D G0 u₀ := by
    ext i k
    change deriv (fun s => grad3D (fun u => (F (x₀ + r • u) - c₀) / lam) (Function.update u₀ k s) i) (u₀ k) =
      lam⁻¹ * deriv (fun s => grad3D G0 (Function.update u₀ k s) i) (u₀ k)
    simp_rw [hG_g, div_eq_mul_inv, mul_comm _ lam⁻¹]
    exact deriv_const_mul_field lam⁻¹
  have hG0_det : Matrix.det (hess3D G0 u₀) ≠ 0 := by
    rw [hG0_h, Matrix.det_smul] at hG_hess
    intro h0; rw [h0, mul_zero] at hG_hess; exact hG_hess rfl
  have hdetΦ : Matrix.det (r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    exact pow_ne_zero 3 hr
  exact nondeg_of_smooth_chart (Φ := fun q => x₀ + r • q)
    (JΦ := fun _ => r • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (HΦ := fun _ _ _ => 0)
    hF isOpen_univ (Set.mem_univ u₀) hΦ_d1
    (fun m i k => hasDerivAt_const (u₀ k) _) hdetΦ hG0_g0 hG0_det

/-- Cylindrical coordinate chart `(r, θ, z) ↦ ![r cos θ, r sin θ, z]`. -/
noncomputable def cylChart (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 * Real.cos (q 1), q 0 * Real.sin (q 1), q 2]

/-- Jacobian matrix of `cylChart`. -/
noncomputable def Jcyl (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos (q 1), -(q 0 * Real.sin (q 1)), 0],
              ![Real.sin (q 1), q 0 * Real.cos (q 1), 0],
              ![0, 0, 1]]

lemma cylChart_hasDeriv1 (q : Fin 3 → ℝ) (m i : Fin 3) :
    HasDerivAt (fun s => cylChart (Function.update q i s) m) (Jcyl q m i) (q i) := by
  match m, i with
  | 0, 0 =>
    have hfn : (fun s => cylChart (Function.update q 0 s) 0) = (fun s => s * Real.cos (q 1)) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using (hasDerivAt_id (q 0)).mul_const (Real.cos (q 1))
  | 0, 1 =>
    have hfn : (fun s => cylChart (Function.update q 1 s) 0) = (fun s => q 0 * Real.cos s) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; exact ((Real.hasDerivAt_cos (q 1)).const_mul (q 0)).congr_deriv (by simp [Jcyl])
  | 0, 2 =>
    have hfn : (fun s => cylChart (Function.update q 2 s) 0) = (fun _ => q 0 * Real.cos (q 1)) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using hasDerivAt_const (q 2) _
  | 1, 0 =>
    have hfn : (fun s => cylChart (Function.update q 0 s) 1) = (fun s => s * Real.sin (q 1)) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using (hasDerivAt_id (q 0)).mul_const (Real.sin (q 1))
  | 1, 1 =>
    have hfn : (fun s => cylChart (Function.update q 1 s) 1) = (fun s => q 0 * Real.sin s) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; exact ((Real.hasDerivAt_sin (q 1)).const_mul (q 0)).congr_deriv (by simp [Jcyl])
  | 1, 2 =>
    have hfn : (fun s => cylChart (Function.update q 2 s) 1) = (fun _ => q 0 * Real.sin (q 1)) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using hasDerivAt_const (q 2) _
  | 2, 0 =>
    have hfn : (fun s => cylChart (Function.update q 0 s) 2) = (fun _ => q 2) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using hasDerivAt_const (q 0) _
  | 2, 1 =>
    have hfn : (fun s => cylChart (Function.update q 1 s) 2) = (fun _ => q 2) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using hasDerivAt_const (q 1) _
  | 2, 2 =>
    have hfn : (fun s => cylChart (Function.update q 2 s) 2) = (fun s => s) := by
      ext s; simp [cylChart, Function.update]
    rw [hfn]; simpa [Jcyl] using hasDerivAt_id' (q 2)

lemma cylChart_hasDeriv2_exists (q : Fin 3 → ℝ) :
    ∃ Hcyl : Fin 3 → Fin 3 → Fin 3 → ℝ,
      ∀ m i l : Fin 3, HasDerivAt (fun s => Jcyl (Function.update q l s) m i) (Hcyl m i l) (q l) := by
  refine ⟨fun m i l => deriv (fun s => Jcyl (Function.update q l s) m i) (q l), fun m i l => ?_⟩
  apply DifferentiableAt.hasDerivAt
  match m, i, l with
  | 0, 0, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (Real.cos (q 1))
  | 0, 0, 1 => simpa [Jcyl, Function.update] using Real.differentiableAt_cos (q 1)
  | 0, 0, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (Real.cos (q 1))
  | 0, 1, 0 => simpa [Jcyl, Function.update] using (differentiableAt_id.mul_const (Real.sin (q 1))).neg
  | 0, 1, 1 => simpa [Jcyl, Function.update] using ((Real.differentiableAt_sin (q 1)).const_mul (q 0)).neg
  | 0, 1, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (-(q 0 * Real.sin (q 1)))
  | 0, 2, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 0, 2, 1 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 0, 2, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 1, 0, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (Real.sin (q 1))
  | 1, 0, 1 => simpa [Jcyl, Function.update] using Real.differentiableAt_sin (q 1)
  | 1, 0, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (Real.sin (q 1))
  | 1, 1, 0 => simpa [Jcyl, Function.update] using differentiableAt_id.mul_const (Real.cos (q 1))
  | 1, 1, 1 => simpa [Jcyl, Function.update] using (Real.differentiableAt_cos (q 1)).const_mul (q 0)
  | 1, 1, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (q 0 * Real.cos (q 1))
  | 1, 2, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 1, 2, 1 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 1, 2, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 0, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 0, 1 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 0, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 1, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 1, 1 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 1, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (0 : ℝ)
  | 2, 2, 0 => simpa [Jcyl, Function.update] using differentiableAt_const (1 : ℝ)
  | 2, 2, 1 => simpa [Jcyl, Function.update] using differentiableAt_const (1 : ℝ)
  | 2, 2, 2 => simpa [Jcyl, Function.update] using differentiableAt_const (1 : ℝ)

lemma det_Jcyl (q : Fin 3 → ℝ) : Matrix.det (Jcyl q) = q 0 := by
  rw [Matrix.det_fin_three]
  dsimp only [Jcyl]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination q 0 * Real.cos_sq_add_sin_sq (q 1)

/-! ## Section 2: Chebyshev Zonal Coefficients `chebCoeff` for Shell 0 -/

/-- For every `K ≥ 1`, `T_{2K}(x)` is an even polynomial of degree `2K`:
    `T_{2K}(x) = ∑_{j=0}^K (T_{2K}.coeff (2j)) * x^(2j)`,
    with leading coefficient `2^(2K - 1) > 0` and quadratic coefficient `T_{2K}.coeff 2 ≠ 0`. -/
lemma chebyshev_even_poly_props (K : ℕ) (hK : 1 ≤ K) :
    let T2K : ℝ[X] := Polynomial.Chebyshev.T ℝ (2 * K : ℤ)
    (∀ x : ℝ, T2K.eval x = ∑ j ∈ Finset.range (K + 1), T2K.coeff (2 * j) * x ^ (2 * j)) ∧
    T2K.coeff (2 * K) = (2 : ℝ) ^ (2 * K - 1) ∧
    T2K.coeff 2 ≠ 0 := by
  dsimp only
  let T2K : ℝ[X] := Polynomial.Chebyshev.T ℝ (2 * K : ℤ)
  have hnatAbs : (2 * (K : ℤ)).natAbs = 2 * K := by omega
  have hdeg : T2K.natDegree = 2 * K := by
    have h := Polynomial.Chebyshev.natDegree_T (R := ℝ) (2 * (K : ℤ))
    rwa [hnatAbs] at h
  have hlead : T2K.coeff (2 * K) = (2 : ℝ) ^ (2 * K - 1) := by
    have hl := Polynomial.Chebyshev.leadingCoeff_T (R := ℝ) (2 * (K : ℤ))
    rw [Polynomial.leadingCoeff, hdeg, hnatAbs] at hl
    exact hl
  -- Show odd coefficients vanish by 2-step induction on `n` via `T_add_two`!
  have hT_parity : ∀ (m : ℕ) (r : ℕ), (m + r) % 2 = 1 → (Polynomial.Chebyshev.T ℝ (m : ℤ)).coeff r = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hr
      match m with
      | 0 =>
        rw [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.coeff_one]
        have hr0 : r ≠ 0 := by omega
        simp [hr0]
      | 1 =>
        rw [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.coeff_X]
        have hr1 : r ≠ 1 := by omega
        simp [hr1.symm]
      | n + 2 =>
        have hrec : Polynomial.Chebyshev.T ℝ ((n + 2 : ℕ) : ℤ) =
            2 * X * Polynomial.Chebyshev.T ℝ ((n + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ (n : ℤ) := by
          have := Polynomial.Chebyshev.T_add_two (R := ℝ) (n : ℤ)
          simpa [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using this
        rw [hrec, Polynomial.coeff_sub, show (2 : ℝ[X]) * X = C (2 : ℝ) * X by rw [map_ofNat], mul_assoc,
            Polynomial.coeff_C_mul]
        cases r with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, mul_zero, ih n (by omega) 0 (by omega), sub_self]
        | succ r' =>
          rw [Polynomial.coeff_X_mul, ih (n + 1) (by omega) r' (by omega),
              ih n (by omega) (r' + 1) (by omega)]
          ring
  -- Clean standalone `hodd_coeff`:
  have hodd_coeff : ∀ n : ℕ, Odd n → T2K.coeff n = 0 := by
    intro n hn
    rcases hn with ⟨t, rfl⟩
    have h2K_cast : (2 * (K : ℤ)) = ((2 * K : ℕ) : ℤ) := by push_cast; ring
    dsimp only [T2K]; rw [h2K_cast]
    exact hT_parity (2 * K) (2 * t + 1) (by omega)
  have heval_sum : ∀ x : ℝ, T2K.eval x = ∑ j ∈ Finset.range (K + 1), T2K.coeff (2 * j) * x ^ (2 * j) := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (show T2K.natDegree < 2 * K + 1 by omega)]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (2 * K + 1)) Even]
    have hodd0 : (∑ n ∈ (Finset.range (2 * K + 1)).filter (fun n => ¬ Even n), T2K.coeff n * x ^ n) = 0 := by
      apply Finset.sum_eq_zero; intro n hn
      rw [Finset.mem_filter] at hn
      rw [hodd_coeff n (Nat.not_even_iff_odd.mp hn.2), zero_mul]
    rw [hodd0, add_zero]
    refine Finset.sum_nbij' (fun n => n / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact ⟨by omega, ⟨j, by omega⟩⟩
    · intro n hn; simp only [Finset.mem_filter] at hn; rcases hn.2 with ⟨r, hr⟩; omega
    · intro j _; omega
    · intro n hn; simp only [Finset.mem_filter] at hn; rcases hn.2 with ⟨r, hr⟩
      have heq : 2 * (n / 2) = n := by omega
      rw [heq]
  -- Prove `T2K.coeff 2 ≠ 0` by differentiating `T2K.eval (sin t) = (-1)^K cos(2K t)` twice at `t = 0`!
  have hcoeff2 : T2K.coeff 2 ≠ 0 := by
    have htrig : ∀ t : ℝ, T2K.eval (Real.sin t) = (-1 : ℝ) ^ K * Real.cos (((2 * K : ℕ) : ℝ) * t) := by
      intro t
      rw [← Real.cos_pi_div_two_sub t]
      have hc := Polynomial.Chebyshev.T_real_cos (n := (2 * K : ℤ)) (θ := Real.pi / 2 - t)
      have harg : ((2 * (K : ℤ) : ℤ) : ℝ) * (Real.pi / 2 - t) = (K : ℝ) * Real.pi - ((2 * K : ℕ) : ℝ) * t := by
        push_cast; ring
      change (Polynomial.Chebyshev.T ℝ (2 * (K : ℤ))).eval (Real.cos (Real.pi / 2 - t)) = _
      rw [hc, harg, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    -- 1st derivative of `t ↦ T2K.eval (sin t)`: `deriv T2K (sin t) * cos t`
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s => T2K.eval (Real.sin s))
        ((Polynomial.derivative T2K).eval (Real.sin t) * Real.cos t) t := by
      intro t
      exact (T2K.hasDerivAt (Real.sin t)).comp t (Real.hasDerivAt_sin t)
    -- 2nd derivative at `t = 0`: `(derivative^[2] T2K).eval 0`
    have hd2_lhs : HasDerivAt (fun t => (Polynomial.derivative T2K).eval (Real.sin t) * Real.cos t)
        ((Polynomial.derivative (Polynomial.derivative T2K)).eval 0) 0 := by
      have h1 : HasDerivAt (fun t => (Polynomial.derivative T2K).eval (Real.sin t))
          ((Polynomial.derivative (Polynomial.derivative T2K)).eval (Real.sin 0) * Real.cos 0) 0 :=
        ((Polynomial.derivative T2K).hasDerivAt (Real.sin 0)).comp 0 (Real.hasDerivAt_sin 0)
      have h2 := Real.hasDerivAt_cos 0
      have hmul := h1.fun_mul h2
      have hd1_0 : (Polynomial.derivative T2K).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
        simpa using hodd_coeff 1 ⟨0, by ring⟩
      simpa [Real.sin_zero, Real.cos_zero, hd1_0] using hmul
    -- 2nd derivative of RHS `t ↦ (-1)^K * cos(2K t)` at `t = 0`: `-(-1)^K * (2K)^2`
    have hd1_rhs : ∀ t : ℝ, HasDerivAt (fun s => (-1 : ℝ) ^ K * Real.cos (((2 * K : ℕ) : ℝ) * s))
        (-((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * t))) t := by
      intro t
      have h := (((hasDerivAt_id t).const_mul ((2 * K : ℕ) : ℝ)).cos).const_mul ((-1 : ℝ) ^ K)
      exact h.congr_deriv (by simp only [id_eq]; ring)
    have hd2_rhs : HasDerivAt (fun t => -((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * t)))
        (-((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) ^ 2)) 0 := by
      have h : HasDerivAt (fun t => (-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * t))
          ((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) * (Real.cos (((2 * K : ℕ) : ℝ) * 0) * (((2 * K : ℕ) : ℝ) * 1))) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_mul ((2 * K : ℕ) : ℝ)).sin).const_mul ((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ))
      exact h.fun_neg.congr_deriv (by rw [mul_zero, Real.cos_zero]; ring)
    have hfun1 : (fun t => (Polynomial.derivative T2K).eval (Real.sin t) * Real.cos t) =
        (fun t => -((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * t))) := by
      ext t
      have h1 := (hd1 t).deriv
      have h2 := (hd1_rhs t).deriv
      have heq : (fun s => T2K.eval (Real.sin s)) = (fun s => (-1 : ℝ) ^ K * Real.cos (((2 * K : ℕ) : ℝ) * s)) :=
        funext htrig
      rw [heq] at h1; linarith
    have heq2 : (Polynomial.derivative (Polynomial.derivative T2K)).eval 0 =
        -((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) ^ 2) := by
      have h1 := hd2_lhs.deriv
      have h2 := hd2_rhs.deriv
      rw [hfun1] at h1; linarith
    have hcoeff_rel : (Polynomial.derivative (Polynomial.derivative T2K)).eval 0 = 2 * T2K.coeff 2 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      norm_num; ring
    rw [hcoeff_rel] at heq2
    intro h0
    rw [h0, mul_zero] at heq2
    have hne : -((-1 : ℝ) ^ K * ((2 * K : ℕ) : ℝ) ^ 2) ≠ 0 := by
      apply neg_ne_zero.mpr
      apply mul_ne_zero (pow_ne_zero K (by norm_num))
      exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
    exact hne heq2.symm
  exact ⟨heval_sum, hlead, hcoeff2⟩

/-- Explicit inner Chebyshev zonal coefficients `chebCoeff K : Fin K → ℝ` (`K ≥ 1`), normalized so that:
    - `chebCoeff K (K - 1) = -1` (leading degree `2K` zonal harmonic has coefficient `-1`),
    - `chebCoeff K 0 ≠ 0` (quadratic term at the origin is nondegenerate),
    - on `z = 0`, `∑ k, chebCoeff K k * solidZonal (2*(k+1)) e3 ![r cos θ, r sin θ, 0]` is a nonzero
      constant multiple of `T_{2K}(r) - T_{2K}(0)`. -/
noncomputable def chebScale (K : ℕ) : ℝ :=
  -(legendrePoly (2 * K)).eval 0 / ((Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).coeff (2 * K))

noncomputable def chebCoeff (K : ℕ) (k : Fin K) : ℝ :=
  chebScale K * ((Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).coeff (2 * (k.val + 1))) /
    (legendrePoly (2 * (k.val + 1))).eval 0

lemma chebScale_ne_zero (K : ℕ) (hK : 1 ≤ K) : chebScale K ≠ 0 := by
  unfold chebScale
  have hlead := (chebyshev_even_poly_props K hK).2.1
  rw [hlead]
  exact div_ne_zero (neg_ne_zero.mpr (legendrePoly_even_eval_zero_ne K)) (pow_ne_zero _ (by norm_num))

lemma chebCoeff_last (K : ℕ) (hK : 1 ≤ K) :
    chebCoeff K ⟨K - 1, by omega⟩ = -1 := by
  unfold chebCoeff chebScale
  have hsub : K - 1 + 1 = K := by omega
  simp only [hsub]
  have hP := legendrePoly_even_eval_zero_ne K
  have hlead : (Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).coeff (2 * K) ≠ 0 := by
    rw [(chebyshev_even_poly_props K hK).2.1]; exact pow_ne_zero _ (by norm_num)
  field_simp [hP, hlead]

lemma chebCoeff_zero_ne (K : ℕ) (hK : 1 ≤ K) :
    chebCoeff K ⟨0, by omega⟩ ≠ 0 := by
  unfold chebCoeff
  simp only [zero_add, mul_one]
  exact div_ne_zero (mul_ne_zero (chebScale_ne_zero K hK) (chebyshev_even_poly_props K hK).2.2)
    (legendrePoly_even_eval_zero_ne 1)

lemma chebZonal_equator (K : ℕ) (hK : 1 ≤ K) (r θ : ℝ) :
    (∑ k : Fin K, chebCoeff K k * solidZonal (2 * (k.val + 1)) e3 ![r * Real.cos θ, r * Real.sin θ, 0]) =
      chebScale K * ((Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).eval r -
        (Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).coeff 0) := by
  have hterm : ∀ k : Fin K,
      chebCoeff K k * solidZonal (2 * (k.val + 1)) e3 ![r * Real.cos θ, r * Real.sin θ, 0] =
      chebScale K * ((Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).coeff (2 * (k.val + 1)) * r ^ (2 * (k.val + 1))) := by
    intro k
    rw [solidZonal_e3_equator]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have h := Real.cos_sq_add_sin_sq θ
      linear_combination r ^ 2 * h
    rw [hsq, ← pow_mul]
    unfold chebCoeff
    have hP := legendrePoly_even_eval_zero_ne (k.val + 1)
    field_simp [hP]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  rw [(chebyshev_even_poly_props K hK).1 r, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, mul_one, add_sub_cancel_right]
  exact Fin.sum_univ_eq_sum_range (fun j =>
    (Polynomial.Chebyshev.T ℝ (2 * K : ℤ)).coeff (2 * (j + 1)) * r ^ (2 * (j + 1))) K

/-! ## Section 3: Companion Legendre Identity & Unified 3D Resonance Shells -/

/-- **Companion Rodrigues–Legendre Identity**:
    `(1 - X²) * P_{n+1}' = (n + 1) * (P_n - X * P_{n+1})` for every `n : ℕ`. -/
theorem legendrePoly_deriv_identity (n : ℕ) :
    (1 - X ^ 2) * Polynomial.derivative (legendrePoly (n + 1)) =
      C ((n + 1 : ℕ) : ℝ) * (legendrePoly n - X * legendrePoly (n + 1)) := by
  -- From `FourFamilies.lean`:
  -- (A) `D^{n+1} R_{n+1} = 2(n+1) (X D^n R_n + n D^{n-1} R_n)` → differentiate once:
  --     `D^{n+2} R_{n+1} = 2(n+1) ((n+1) D^n R_n + X D^{n+1} R_n)`
  -- (E) `D^{n+1} R_{n+1} = 2(X² - 1) D^{n+1} R_n + 2(n+1) X D^n R_n`
  have hA : Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
      C (2 * ((n + 1 : ℕ) : ℝ)) *
        (X * Polynomial.derivative^[n] (rodriguesBase n) +
         C (n : ℝ) * Polynomial.derivative^[n - 1] (rodriguesBase n)) := by
    rw [Function.iterate_succ_apply, derivative_rodriguesBase_succ,
        iterate_derivative_C_mul, iterate_derivative_X_mul]
  have hDA : Polynomial.derivative^[n + 2] (rodriguesBase (n + 1)) =
      C (2 * ((n + 1 : ℕ) : ℝ)) *
        (C ((n + 1 : ℕ) : ℝ) * Polynomial.derivative^[n] (rodriguesBase n) +
         X * Polynomial.derivative^[n + 1] (rodriguesBase n)) := by
    rw [Function.iterate_succ_apply', hA]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_mul, zero_add, one_mul]
    have hd1 : Polynomial.derivative (Polynomial.derivative^[n] (rodriguesBase n)) =
        Polynomial.derivative^[n + 1] (rodriguesBase n) := (Function.iterate_succ_apply' _ n _).symm
    rw [hd1]
    cases n with
    | zero => simp
    | succ m =>
      have hd0 : Polynomial.derivative (Polynomial.derivative^[m] (rodriguesBase (m + 1))) =
          Polynomial.derivative^[m + 1] (rodriguesBase (m + 1)) := (Function.iterate_succ_apply' _ m _).symm
      simp only [Nat.add_sub_cancel] at *
      rw [hd0]
      push_cast; simp only [map_add, map_one]; ring
  have hB : Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
      (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n) +
      C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n) +
      C (((n + 1 : ℕ) : ℝ) * (n : ℝ)) * Polynomial.derivative^[n - 1] (rodriguesBase n) := by
    have hsplit : rodriguesBase (n + 1) = (X ^ 2 - 1) * rodriguesBase n := by
      unfold rodriguesBase; rw [pow_succ']
    rw [hsplit, iterate_derivative_X_sq_sub_one_mul]
    simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega]
    push_cast; simp only [map_mul, map_add, map_sub, map_one, map_ofNat]; ring
  have hElim : C (2 : ℝ) * (1 - X ^ 2) * Polynomial.derivative^[n + 1] (rodriguesBase n) =
      C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n) -
      Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) := by
    have h1 := congrArg (fun p => C (2 : ℝ) * p) hB
    have hsub : C (2 : ℝ) * Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) -
        Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
        Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
    have hc_eq : C (2 : ℝ) * C (((n + 1 : ℕ) : ℝ) * (n : ℝ)) =
        C (2 * ((n + 1 : ℕ) : ℝ)) * C (n : ℝ) := by
      simp only [← map_mul]; congr 1; ring
    have h2X : C (2 : ℝ) * C (2 * ((n + 1 : ℕ) : ℝ)) - C (2 * ((n + 1 : ℕ) : ℝ)) =
        C (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
    linear_combination h1 - hA - hsub +
      (Polynomial.derivative^[n - 1] (rodriguesBase n)) * hc_eq +
      (X * Polynomial.derivative^[n] (rodriguesBase n)) * h2X
  have hMain : (1 - X ^ 2) * Polynomial.derivative^[n + 2] (rodriguesBase (n + 1)) =
      C (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * Polynomial.derivative^[n] (rodriguesBase n) -
      C ((n + 1 : ℕ) : ℝ) * X * Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) := by
    rw [hDA]
    have hmul : (1 - X ^ 2) * (C (2 * ((n + 1 : ℕ) : ℝ)) * (X * Polynomial.derivative^[n + 1] (rodriguesBase n))) =
        C ((n + 1 : ℕ) : ℝ) * X * (C (2 : ℝ) * (1 - X ^ 2) * Polynomial.derivative^[n + 1] (rodriguesBase n)) := by
      simp only [map_mul]; ring
    calc (1 - X ^ 2) * (C (2 * ((n + 1 : ℕ) : ℝ)) *
            (C ((n + 1 : ℕ) : ℝ) * Polynomial.derivative^[n] (rodriguesBase n) +
             X * Polynomial.derivative^[n + 1] (rodriguesBase n)))
        = (1 - X ^ 2) * (C (2 * ((n + 1 : ℕ) : ℝ)) * (C ((n + 1 : ℕ) : ℝ) * Polynomial.derivative^[n] (rodriguesBase n))) +
          (1 - X ^ 2) * (C (2 * ((n + 1 : ℕ) : ℝ)) * (X * Polynomial.derivative^[n + 1] (rodriguesBase n))) := by ring
      _ = (1 - X ^ 2) * (C (2 * ((n + 1 : ℕ) : ℝ)) * (C ((n + 1 : ℕ) : ℝ) * Polynomial.derivative^[n] (rodriguesBase n))) +
          C ((n + 1 : ℕ) : ℝ) * X * (C (2 : ℝ) * (1 - X ^ 2) * Polynomial.derivative^[n + 1] (rodriguesBase n)) := by
          rw [hmul]
      _ = (1 - X ^ 2) * (C (2 * ((n + 1 : ℕ) : ℝ)) * (C ((n + 1 : ℕ) : ℝ) * Polynomial.derivative^[n] (rodriguesBase n))) +
          C ((n + 1 : ℕ) : ℝ) * X * (C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n) -
            Polynomial.derivative^[n + 1] (rodriguesBase (n + 1))) := by rw [hElim]
      _ = C (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * Polynomial.derivative^[n] (rodriguesBase n) -
          C ((n + 1 : ℕ) : ℝ) * X * Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) := by
          simp only [map_mul]; ring
  -- Divide `hMain` by `2^{n+1} * (n+1)!`
  unfold legendrePoly
  rw [Polynomial.derivative_C_mul]
  have hd_succ : Polynomial.derivative (Polynomial.derivative^[n + 1] (rodriguesBase (n + 1))) =
      Polynomial.derivative^[n + 2] (rodriguesBase (n + 1)) := (Function.iterate_succ_apply' _ (n + 1) _).symm
  rw [hd_succ]
  have hden0 : ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 := two_pow_mul_fact_ne_zero n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hfact : ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) =
      (2 * ((n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hc : C (1 / ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ))) *
      C (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) =
      C ((n + 1 : ℕ) : ℝ) * C (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) := by
    rw [← map_mul, ← map_mul, hfact]
    congr 1; field_simp [hden0, hn1]
  calc (1 - X ^ 2) * (C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
          Polynomial.derivative^[n + 2] (rodriguesBase (n + 1)))
      = C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
          ((1 - X ^ 2) * Polynomial.derivative^[n + 2] (rodriguesBase (n + 1))) := by ring
    _ = C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
          (C (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * Polynomial.derivative^[n] (rodriguesBase n) -
           C ((n + 1 : ℕ) : ℝ) * X * Polynomial.derivative^[n + 1] (rodriguesBase (n + 1))) := by
          rw [hMain]
    _ = (C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
          C (2 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) * Polynomial.derivative^[n] (rodriguesBase n) -
        C ((n + 1 : ℕ) : ℝ) * (X * (C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
          Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)))) := by ring
    _ = (C ((n + 1 : ℕ) : ℝ) * C (1 / ((2 : ℝ) ^ n * ↑n.factorial))) * Polynomial.derivative^[n] (rodriguesBase n) -
        C ((n + 1 : ℕ) : ℝ) * (X * (C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
          Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)))) := by rw [hc]
    _ = C ((n + 1 : ℕ) : ℝ) *
          (C (1 / ((2 : ℝ) ^ n * ↑n.factorial)) * Polynomial.derivative^[n] (rodriguesBase n) -
           X * (C (1 / ((2 : ℝ) ^ (n + 1) * ↑(n + 1).factorial)) *
             Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)))) := by ring

/-- Spherical coordinate map `Φ_sph (R, u, θ) = ![R √(1 - u²) cos θ, R √(1 - u²) sin θ, R u]`. -/
noncomputable def sphChart (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![q 0 * Real.sqrt (1 - (q 1) ^ 2) * Real.cos (q 2),
    q 0 * Real.sqrt (1 - (q 1) ^ 2) * Real.sin (q 2),
    q 0 * q 1]

set_option maxHeartbeats 1600000 in
/-- **Unified 3D Resonance Shell Theorem (Shell 1 & Shell 2):**
    For any `d ≥ 2`, `M ≥ 3` with `d ≠ M`, and `σ₀ ∈ {-1, 1}`, the limiting 3D harmonic
    polynomial `H_lim x = σ₀ * solidZonal d e3 x + sectoralH M (x 0) (x 1) (x 2)` has
    `M * (d - 1)` pairwise distinct strictly nondegenerate critical points `p : Fin (M * (d - 1)) → ℝ³`
    bounded away from the origin (`0 < R_lo ≤ ‖p k‖ ≤ R_hi`)! -/
theorem resonance_shell_3d_nondeg (d M : ℕ) (hd : 2 ≤ d) (hM : 3 ≤ M) (hne : d ≠ M)
    (σ₀ : ℝ) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) :
    let H_lim : (Fin 3 → ℝ) → ℝ := fun x => σ₀ * solidZonal d e3 x + sectoralH M (x 0) (x 1) (x 2)
    ∃ (p : Fin (M * (d - 1)) → Fin 3 → ℝ) (R_lo R_hi : ℝ),
      0 < R_lo ∧ R_lo ≤ R_hi ∧
      Function.Injective p ∧
      (∀ k, R_lo ≤ Real.sqrt (sqNorm3 (p k)) ∧ Real.sqrt (sqNorm3 (p k)) ≤ R_hi) ∧
      (∀ k, ∀ i : Fin 3, grad3D H_lim (p k) i = 0) ∧
      (∀ k, Matrix.det (hess3D H_lim (p k)) ≠ 0) := by
  dsimp only
  let H_lim : (Fin 3 → ℝ) → ℝ := fun x => σ₀ * solidZonal d e3 x + sectoralH M (x 0) (x 1) (x 2)
  have hH_sm : IsSmoothC2 H_lim :=
    isSmoothC2_add (isSmoothC2_const_mul σ₀ (isSmoothC2_solidZonal d e3)) (isSmoothC2_sectoralH M)
  obtain ⟨u, σ, R, hu_mono, hu_Ioo, hσ_sgn, hR_pos, hF1, hF2, hJne⟩ :=
    resonance_shell_equilibria d M hd hM hne σ₀ hσ₀
  -- For each `j : Fin (d - 1)` and `k : Fin M`, pick half-plane index `ℓ(j, k) ∈ Fin (2*M)`:
  -- if `σ j = 1` use even `2 * k.val`; if `σ j = -1` use odd `2 * k.val + 1`!
  let halfIdx (j : Fin (d - 1)) (k : Fin M) : Fin (2 * M) :=
    if σ j = 1 then ⟨2 * k.val, by omega⟩ else ⟨2 * k.val + 1, by omega⟩
  let θ_of (j : Fin (d - 1)) (k : Fin M) : ℝ :=
    ((halfIdx j k).val : ℝ) * Real.pi / (M : ℝ)
  have hcos_θ : ∀ j k, Real.cos ((M : ℝ) * θ_of j k) = σ j := by
    intro j k
    have h := (reflection_halfplane_azimuthal M (by omega) (halfIdx j k) 1 zero_lt_one).2.1
    rw [h]
    dsimp only [halfIdx]
    rcases hσ_sgn j with hs | hs
    · simp only [hs, ↓reduceIte]
      have h2k : Even (2 * k.val) := ⟨k.val, by omega⟩
      exact h2k.neg_one_pow
    · simp only [hs, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]
      have h2k1 : Odd (2 * k.val + 1) := ⟨k.val, rfl⟩
      exact h2k1.neg_one_pow
  have hsin_θ : ∀ j k, Real.sin ((M : ℝ) * θ_of j k) = 0 := fun j k =>
    (reflection_halfplane_azimuthal M (by omega) (halfIdx j k) 1 zero_lt_one).1
  -- Index `Fin (M * (d - 1))` by `(j, k)` using `finProdFinEquiv.symm`:
  let idxToPair : Fin (M * (d - 1)) ≃ Fin M × Fin (d - 1) := finProdFinEquiv.symm
  let qPt (idx : Fin (M * (d - 1))) : Fin 3 → ℝ :=
    let pr := idxToPair idx
    ![R pr.2, u pr.2, θ_of pr.2 pr.1]
  let p : Fin (M * (d - 1)) → Fin 3 → ℝ := fun idx => sphChart (qPt idx)
  -- Norm of `p idx` is `R (idxToPair idx).2`!
  have hsqNorm_p : ∀ idx, sqNorm3 (p idx) = (R (idxToPair idx).2) ^ 2 := by
    intro idx
    dsimp only [p, qPt, sphChart]
    unfold sqNorm3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1u : 0 ≤ 1 - (u (idxToPair idx).2) ^ 2 := by
      have hu' := hu_Ioo (idxToPair idx).2; nlinarith [hu'.1, hu'.2]
    calc (R (idxToPair idx).2 * Real.sqrt (1 - u (idxToPair idx).2 ^ 2) * Real.cos (θ_of (idxToPair idx).2 (idxToPair idx).1)) ^ 2 +
         (R (idxToPair idx).2 * Real.sqrt (1 - u (idxToPair idx).2 ^ 2) * Real.sin (θ_of (idxToPair idx).2 (idxToPair idx).1)) ^ 2 +
         (R (idxToPair idx).2 * u (idxToPair idx).2) ^ 2
        = R (idxToPair idx).2 ^ 2 * (Real.sqrt (1 - u (idxToPair idx).2 ^ 2)) ^ 2 *
            (Real.cos (θ_of (idxToPair idx).2 (idxToPair idx).1) ^ 2 +
             Real.sin (θ_of (idxToPair idx).2 (idxToPair idx).1) ^ 2) +
          R (idxToPair idx).2 ^ 2 * u (idxToPair idx).2 ^ 2 := by ring
      _ = R (idxToPair idx).2 ^ 2 * (1 - u (idxToPair idx).2 ^ 2) * 1 +
          R (idxToPair idx).2 ^ 2 * u (idxToPair idx).2 ^ 2 := by
          rw [Real.sq_sqrt h1u, Real.cos_sq_add_sin_sq]
      _ = R (idxToPair idx).2 ^ 2 := by ring
  have hnorm_p : ∀ idx, Real.sqrt (sqNorm3 (p idx)) = R (idxToPair idx).2 := fun idx => by
    rw [hsqNorm_p idx, Real.sqrt_sq (le_of_lt (hR_pos _))]
  -- Prove injectivity of `p`:
  have hp_inj : Function.Injective p := by
    intro a b hab
    have hR_eq : R (idxToPair a).2 = R (idxToPair b).2 := by
      rw [← hnorm_p a, ← hnorm_p b, hab]
    have hz_eq := congrFun hab 2
    dsimp only [p, qPt, sphChart] at hz_eq
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz_eq
    rw [hR_eq] at hz_eq
    have hu_eq : u (idxToPair a).2 = u (idxToPair b).2 :=
      mul_left_cancel₀ (ne_of_gt (hR_pos _)) hz_eq
    have hj_eq : (idxToPair a).2 = (idxToPair b).2 := hu_mono.injective hu_eq
    -- Now compare `x 0` and `x 1` to get `cos θ_a = cos θ_b` and `sin θ_a = sin θ_b`!
    have hx0 := congrFun hab 0
    have hx1 := congrFun hab 1
    dsimp only [p, qPt, sphChart] at hx0 hx1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at hx0 hx1
    rw [hj_eq] at hx0 hx1
    have hrs_pos : 0 < R (idxToPair b).2 * Real.sqrt (1 - u (idxToPair b).2 ^ 2) :=
      mul_pos (hR_pos _) (Real.sqrt_pos.mpr (by have h := hu_Ioo (idxToPair b).2; nlinarith [h.1, h.2]))
    have hcos_eq : Real.cos (θ_of (idxToPair b).2 (idxToPair a).1) =
        Real.cos (θ_of (idxToPair b).2 (idxToPair b).1) :=
      mul_left_cancel₀ (ne_of_gt hrs_pos) (by simpa [mul_assoc] using hx0)
    have hsin_eq : Real.sin (θ_of (idxToPair b).2 (idxToPair a).1) =
        Real.sin (θ_of (idxToPair b).2 (idxToPair b).1) :=
      mul_left_cancel₀ (ne_of_gt hrs_pos) (by simpa [mul_assoc] using hx1)
    -- Both angles lie in `[0, 2π)`!
    have hθ_range : ∀ k : Fin M, θ_of (idxToPair b).2 k ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro k
      dsimp only [θ_of]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hM_pos]
      have hlt : ((halfIdx (idxToPair b).2 k).val : ℝ) < 2 * (M : ℝ) := by
        exact_mod_cast (halfIdx (idxToPair b).2 k).isLt
      nlinarith [Real.pi_pos]
    have hθ_eq : θ_of (idxToPair b).2 (idxToPair a).1 = θ_of (idxToPair b).2 (idxToPair b).1 := by
      have hexp : Complex.exp (↑(θ_of (idxToPair b).2 (idxToPair a).1) * Complex.I) =
          Complex.exp (↑(θ_of (idxToPair b).2 (idxToPair b).1) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨n, hn⟩
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hre : θ_of (idxToPair b).2 (idxToPair a).1 = θ_of (idxToPair b).2 (idxToPair b).1 + (n : ℝ) * (2 * Real.pi) := by
        have h1 : (↑(θ_of (idxToPair b).2 (idxToPair a).1) : ℂ) =
            (↑(θ_of (idxToPair b).2 (idxToPair b).1 + (n : ℝ) * (2 * Real.pi)) : ℂ) := by
          apply mul_right_cancel₀ hI
          push_cast; linear_combination hn
        exact Complex.ofReal_injective h1
      have ha_r := hθ_range (idxToPair a).1
      have hb_r := hθ_range (idxToPair b).1
      have hn0 : n = 0 := by
        by_contra hne0
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne0
        rcases le_or_gt (0 : ℤ) n with hpos | hneg
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
            have : (1 : ℤ) ≤ n := by omega
            exact_mod_cast this
          nlinarith [Real.pi_pos, ha_r.2, hb_r.1]
        · have hn1 : (n : ℝ) ≤ -1 := by
            have : n ≤ -1 := by omega
            exact_mod_cast this
          nlinarith [Real.pi_pos, ha_r.1, hb_r.2]
      subst hn0; simpa using hre
    have hidx_eq : (halfIdx (idxToPair b).2 (idxToPair a).1).val = (halfIdx (idxToPair b).2 (idxToPair b).1).val := by
      dsimp only [θ_of] at hθ_eq
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hcast : ((halfIdx (idxToPair b).2 (idxToPair a).1).val : ℝ) =
          ((halfIdx (idxToPair b).2 (idxToPair b).1).val : ℝ) := by
        field_simp [hM_ne, hpi] at hθ_eq; linarith
      exact_mod_cast hcast
    have hk_eq : (idxToPair a).1 = (idxToPair b).1 := by
      dsimp only [halfIdx] at hidx_eq
      split_ifs at hidx_eq <;> (dsimp only at hidx_eq; exact Fin.ext (by omega))
    exact idxToPair.injective (Prod.ext hk_eq hj_eq)
  -- Now prove every `p idx` is a strictly nondegenerate critical point of `H_lim` via `nondeg_of_smooth_chart`!
  let U : Set (Fin 3 → ℝ) := {q | 0 < q 0 ∧ q 1 ∈ Set.Ioo (-1 : ℝ) 1}
  have hU_open : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (continuous_apply 0)).inter
      ((isOpen_lt (continuous_const (y := (-1 : ℝ))) (continuous_apply 1)).inter
       (isOpen_lt (continuous_apply 1) (continuous_const (y := (1 : ℝ)))))
  -- Exact closed form of `G(q) := H_lim (sphChart q)` on `U`:
  have hG_formula : ∀ q ∈ U,
      H_lim (sphChart q) =
        σ₀ * (q 0) ^ d * (legendrePoly d).eval (q 1) +
        (q 0) ^ M * (Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.cos ((M : ℝ) * q 2) := by
    intro q hq
    dsimp only [H_lim, sphChart]
    have h1u : 0 ≤ 1 - (q 1) ^ 2 := by nlinarith [hq.2.1, hq.2.2]
    have hsq : sqNorm3 ![q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2),
        q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2), q 0 * q 1] = (q 0) ^ 2 := by
      unfold sqNorm3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      calc (q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2)) ^ 2 +
           (q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2)) ^ 2 + (q 0 * q 1) ^ 2
          = q 0 ^ 2 * (Real.sqrt (1 - q 1 ^ 2)) ^ 2 * (Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2) + q 0 ^ 2 * q 1 ^ 2 := by ring
        _ = q 0 ^ 2 * (1 - q 1 ^ 2) * 1 + q 0 ^ 2 * q 1 ^ 2 := by rw [Real.sq_sqrt h1u, Real.cos_sq_add_sin_sq]
        _ = q 0 ^ 2 := by ring
    have hz : (![q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2),
        q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2), q 0 * q 1] : Fin 3 → ℝ) 2 = q 0 * q 1 := by simp
    rw [solidZonal_e3_of_sqNorm d _ (q 0) (q 1) hz hsq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [sectoralH_polar, mul_pow]; ring
  -- Jacobian `JΦ` of `sphChart`:
  let JΦ (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2),
                  -(q 0 * q 1 / Real.sqrt (1 - q 1 ^ 2)) * Real.cos (q 2),
                  -(q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2))],
                ![Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2),
                  -(q 0 * q 1 / Real.sqrt (1 - q 1 ^ 2)) * Real.sin (q 2),
                  q 0 * Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2)],
                ![q 1, q 0, 0]]
  -- Prove `sphChart` has 1st derivatives `JΦ` on `U` and `JΦ` is differentiable on `U` and `det (JΦ q) = -(q 0)^2`:
  have hs_deriv : ∀ u0 : ℝ, u0 ∈ Set.Ioo (-1 : ℝ) 1 →
      HasDerivAt (fun t => Real.sqrt (1 - t ^ 2)) (-u0 / Real.sqrt (1 - u0 ^ 2)) u0 := by
    intro u0 hu0
    have hpos : 0 < 1 - u0 ^ 2 := by nlinarith [hu0.1, hu0.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (0 - 2 * u0 ^ (2 - 1)) u0 :=
      (hasDerivAt_const u0 (1 : ℝ)).sub (hasDerivAt_pow 2 u0)
    have h2 := h1.sqrt (ne_of_gt hpos)
    exact h2.congr_deriv (by ring)
  have hΦ_d1 : ∀ q ∈ U, ∀ m i : Fin 3,
      HasDerivAt (fun s => sphChart (Function.update q i s) m) (JΦ q m i) (q i) := by
    intro q hq m i
    have hs := hs_deriv (q 1) hq.2
    match m, i with
    | 0, 0 =>
      have hfn : (fun s => sphChart (Function.update q 0 s) 0) =
          (fun s => s * (Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2))) := by
        ext s; simp [sphChart, Function.update, mul_assoc]
      rw [hfn]; simpa [JΦ] using (hasDerivAt_id (q 0)).mul_const (Real.sqrt (1 - q 1 ^ 2) * Real.cos (q 2))
    | 0, 1 =>
      have hfn : (fun s => sphChart (Function.update q 1 s) 0) =
          (fun s => q 0 * Real.sqrt (1 - s ^ 2) * Real.cos (q 2)) := by ext s; simp [sphChart, Function.update]
      rw [hfn]
      exact ((hs.const_mul (q 0)).mul_const (Real.cos (q 2))).congr_deriv (by simp [JΦ]; ring)
    | 0, 2 =>
      have hfn : (fun s => sphChart (Function.update q 2 s) 0) =
          (fun s => (q 0 * Real.sqrt (1 - q 1 ^ 2)) * Real.cos s) := by ext s; simp [sphChart, Function.update]
      rw [hfn]
      exact ((Real.hasDerivAt_cos (q 2)).const_mul _).congr_deriv (by simp [JΦ])
    | 1, 0 =>
      have hfn : (fun s => sphChart (Function.update q 0 s) 1) =
          (fun s => s * (Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2))) := by
        ext s; simp [sphChart, Function.update, mul_assoc]
      rw [hfn]; simpa [JΦ] using (hasDerivAt_id (q 0)).mul_const (Real.sqrt (1 - q 1 ^ 2) * Real.sin (q 2))
    | 1, 1 =>
      have hfn : (fun s => sphChart (Function.update q 1 s) 1) =
          (fun s => q 0 * Real.sqrt (1 - s ^ 2) * Real.sin (q 2)) := by ext s; simp [sphChart, Function.update]
      rw [hfn]
      exact ((hs.const_mul (q 0)).mul_const (Real.sin (q 2))).congr_deriv (by simp [JΦ]; ring)
    | 1, 2 =>
      have hfn : (fun s => sphChart (Function.update q 2 s) 1) =
          (fun s => (q 0 * Real.sqrt (1 - q 1 ^ 2)) * Real.sin s) := by ext s; simp [sphChart, Function.update]
      rw [hfn]
      exact ((Real.hasDerivAt_sin (q 2)).const_mul _).congr_deriv (by simp [JΦ])
    | 2, 0 =>
      have hfn : (fun s => sphChart (Function.update q 0 s) 2) = (fun s => s * q 1) := by
        ext s; simp [sphChart, Function.update]
      rw [hfn]; simpa [JΦ] using (hasDerivAt_id (q 0)).mul_const (q 1)
    | 2, 1 =>
      have hfn : (fun s => sphChart (Function.update q 1 s) 2) = (fun s => q 0 * s) := by
        ext s; simp [sphChart, Function.update]
      rw [hfn]; simpa [JΦ] using (hasDerivAt_id (q 1)).const_mul (q 0)
    | 2, 2 =>
      have hfn : (fun s => sphChart (Function.update q 2 s) 2) = (fun _ => q 0 * q 1) := by
        ext s; simp [sphChart, Function.update]
      rw [hfn]; simpa [JΦ] using hasDerivAt_const (q 2) (q 0 * q 1)
  have hΦ_d2_ex : ∀ q ∈ U, ∃ HΦ : Fin 3 → Fin 3 → Fin 3 → ℝ,
      ∀ m i k : Fin 3, HasDerivAt (fun s => JΦ (Function.update q k s) m i) (HΦ m i k) (q k) := by
    intro q hq
    suffices h : ∀ m i k : Fin 3, DifferentiableAt ℝ (fun s => JΦ (Function.update q k s) m i) (q k) by
      exact ⟨fun m i k => deriv (fun s => JΦ (Function.update q k s) m i) (q k),
        fun m i k => (h m i k).hasDerivAt⟩
    intro m i k
    have hs := (hs_deriv (q 1) hq.2).differentiableAt
    have hsq_ne : Real.sqrt (1 - q 1 ^ 2) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by nlinarith [hq.2.1, hq.2.2]))
    match m, i, k with
    | 0, 0, 0 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 0, 0, 1 => simpa [JΦ, Function.update] using hs.mul_const (Real.cos (q 2))
    | 0, 0, 2 => simpa [JΦ, Function.update] using (Real.differentiableAt_cos (q 2)).const_mul _
    | 0, 1, 0 => simpa [JΦ, Function.update] using (((differentiableAt_id.mul_const (q 1)).div_const _).neg).mul_const _
    | 0, 1, 1 => simpa [JΦ, Function.update] using (((differentiableAt_id.const_mul (q 0)).div hs hsq_ne).neg).mul_const _
    | 0, 1, 2 => simpa [JΦ, Function.update] using (Real.differentiableAt_cos (q 2)).const_mul _
    | 0, 2, 0 => simpa [JΦ, Function.update] using ((differentiableAt_id.mul_const _).mul_const _).neg
    | 0, 2, 1 => simpa [JΦ, Function.update] using ((hs.const_mul (q 0)).mul_const _).neg
    | 0, 2, 2 => simpa [JΦ, Function.update] using ((Real.differentiableAt_sin (q 2)).const_mul _).neg
    | 1, 0, 0 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 1, 0, 1 => simpa [JΦ, Function.update] using hs.mul_const (Real.sin (q 2))
    | 1, 0, 2 => simpa [JΦ, Function.update] using (Real.differentiableAt_sin (q 2)).const_mul _
    | 1, 1, 0 => simpa [JΦ, Function.update] using (((differentiableAt_id.mul_const (q 1)).div_const _).neg).mul_const _
    | 1, 1, 1 => simpa [JΦ, Function.update] using (((differentiableAt_id.const_mul (q 0)).div hs hsq_ne).neg).mul_const _
    | 1, 1, 2 => simpa [JΦ, Function.update] using (Real.differentiableAt_sin (q 2)).const_mul _
    | 1, 2, 0 => simpa [JΦ, Function.update] using (differentiableAt_id.mul_const _).mul_const _
    | 1, 2, 1 => simpa [JΦ, Function.update] using (hs.const_mul (q 0)).mul_const _
    | 1, 2, 2 => simpa [JΦ, Function.update] using (Real.differentiableAt_cos (q 2)).const_mul _
    | 2, 0, 0 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 2, 0, 1 => simpa [JΦ, Function.update] using differentiableAt_id
    | 2, 0, 2 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 2, 1, 0 => simpa [JΦ, Function.update] using differentiableAt_id
    | 2, 1, 1 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 2, 1, 2 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 2, 2, 0 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 2, 2, 1 => simpa [JΦ, Function.update] using differentiableAt_const _
    | 2, 2, 2 => simpa [JΦ, Function.update] using differentiableAt_const _
  have hdetΦ : ∀ q ∈ U, Matrix.det (JΦ q) = -(q 0) ^ 2 := by
    intro q hq
    have h1u : 0 < 1 - q 1 ^ 2 := by nlinarith [hq.2.1, hq.2.2]
    have hsq_pos : 0 < Real.sqrt (1 - q 1 ^ 2) := Real.sqrt_pos.mpr h1u
    have hsq_sq : Real.sqrt (1 - q 1 ^ 2) ^ 2 = 1 - q 1 ^ 2 := Real.sq_sqrt (le_of_lt h1u)
    have hcs : Real.cos (q 2) ^ 2 + Real.sin (q 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (q 2)
    rw [Matrix.det_fin_three]
    dsimp only [JΦ]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hsq_ne : Real.sqrt (1 - q 1 ^ 2) ≠ 0 := ne_of_gt hsq_pos
    field_simp [hsq_ne]
    rw [hsq_sq, show Real.sin (q 2) ^ 2 = 1 - Real.cos (q 2) ^ 2 by linarith [hcs]]
    ring
  -- Verify `grad3D (H_lim ∘ sphChart) (qPt idx) = 0` and `det (hess3D (H_lim ∘ sphChart) (qPt idx)) ≠ 0`!
  have hnondeg_all : ∀ idx : Fin (M * (d - 1)),
      (∀ i : Fin 3, grad3D H_lim (p idx) i = 0) ∧ Matrix.det (hess3D H_lim (p idx)) ≠ 0 := by
    intro idx
    set pr := idxToPair idx
    set j : Fin (d - 1) := pr.2
    set k : Fin M := pr.1
    have hq_val : qPt idx = ![R j, u j, θ_of j k] := rfl
    have hq_mem : qPt idx ∈ U := ⟨hR_pos j, hu_Ioo j⟩
    obtain ⟨HΦ, hHΦ⟩ := hΦ_d2_ex (qPt idx) hq_mem
    have hdet_ne : Matrix.det (JΦ (qPt idx)) ≠ 0 := by
      rw [hdetΦ (qPt idx) hq_mem]
      exact neg_ne_zero.mpr (pow_ne_zero 2 (ne_of_gt (hR_pos j)))
    -- Explicit formulas for `G = H_lim ∘ sphChart` and its first partials on `U`!
    let G : (Fin 3 → ℝ) → ℝ := fun q => H_lim (sphChart q)
    let G_formula : (Fin 3 → ℝ) → ℝ := fun q =>
      σ₀ * (q 0) ^ d * (legendrePoly d).eval (q 1) +
      (q 0) ^ M * (Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.cos ((M : ℝ) * q 2)
    have hG_dR : ∀ q ∈ U, HasDerivAt (fun r => G_formula (Function.update q 0 r))
        (σ₀ * (d : ℝ) * (q 0) ^ (d - 1) * (legendrePoly d).eval (q 1) +
         (M : ℝ) * (q 0) ^ (M - 1) * (Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.cos ((M : ℝ) * q 2)) (q 0) := by
      intro q _
      have hfn : (fun r => G_formula (Function.update q 0 r)) =
          (fun r => (σ₀ * (legendrePoly d).eval (q 1)) * r ^ d +
            ((Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.cos ((M : ℝ) * q 2)) * r ^ M) := by
        ext r; simp [G_formula, Function.update]; ring
      rw [hfn]
      exact (((hasDerivAt_pow d (q 0)).const_mul _).add ((hasDerivAt_pow M (q 0)).const_mul _)).congr_deriv (by ring)
    have hG_du : ∀ q ∈ U, HasDerivAt (fun v => G_formula (Function.update q 1 v))
        (σ₀ * (q 0) ^ d * (Polynomial.derivative (legendrePoly d)).eval (q 1) +
         (q 0) ^ M * ((M : ℝ) * (Real.sqrt (1 - (q 1) ^ 2)) ^ (M - 1) * (-q 1 / Real.sqrt (1 - (q 1) ^ 2))) *
           Real.cos ((M : ℝ) * q 2)) (q 1) := by
      intro q hq
      have hfn : (fun v => G_formula (Function.update q 1 v)) =
          (fun v => (σ₀ * (q 0) ^ d) * (legendrePoly d).eval v +
            ((q 0) ^ M * Real.cos ((M : ℝ) * q 2)) * (Real.sqrt (1 - v ^ 2)) ^ M) := by
        ext v; simp [G_formula, Function.update]; ring
      rw [hfn]
      have h1 := ((legendrePoly d).hasDerivAt (q 1)).const_mul (σ₀ * (q 0) ^ d)
      have h2 := ((hs_deriv (q 1) hq.2).pow M).const_mul ((q 0) ^ M * Real.cos ((M : ℝ) * q 2))
      exact (h1.add h2).congr_deriv (by ring)
    have hG_dθ : ∀ q ∈ U, HasDerivAt (fun t => G_formula (Function.update q 2 t))
        (-((M : ℝ) * (q 0) ^ M * (Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.sin ((M : ℝ) * q 2))) (q 2) := by
      intro q _
      have hfn : (fun t => G_formula (Function.update q 2 t)) =
          (fun t => σ₀ * (q 0) ^ d * (legendrePoly d).eval (q 1) +
            ((q 0) ^ M * (Real.sqrt (1 - (q 1) ^ 2)) ^ M) * Real.cos ((M : ℝ) * t)) := by
        ext t; simp [G_formula, Function.update]
      rw [hfn]
      have h2 := ((((hasDerivAt_id' (q 2)).const_mul (M : ℝ)).cos).const_mul
        ((q 0) ^ M * (Real.sqrt (1 - (q 1) ^ 2)) ^ M)).const_add
        (σ₀ * (q 0) ^ d * (legendrePoly d).eval (q 1))
      exact h2.congr_deriv (by ring)
    have hG_g0 : ∀ q ∈ U, grad3D G_formula q 0 =
        σ₀ * (d : ℝ) * (q 0) ^ (d - 1) * (legendrePoly d).eval (q 1) +
          (M : ℝ) * (q 0) ^ (M - 1) * (Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.cos ((M : ℝ) * q 2) :=
      fun q hq => (hG_dR q hq).deriv
    have hG_g1 : ∀ q ∈ U, grad3D G_formula q 1 =
        σ₀ * (q 0) ^ d * (Polynomial.derivative (legendrePoly d)).eval (q 1) +
          (q 0) ^ M * ((M : ℝ) * (Real.sqrt (1 - (q 1) ^ 2)) ^ (M - 1) * (-q 1 / Real.sqrt (1 - (q 1) ^ 2))) *
            Real.cos ((M : ℝ) * q 2) :=
      fun q hq => (hG_du q hq).deriv
    have hG_g2 : ∀ q ∈ U, grad3D G_formula q 2 =
        -((M : ℝ) * (q 0) ^ M * (Real.sqrt (1 - (q 1) ^ 2)) ^ M * Real.sin ((M : ℝ) * q 2)) :=
      fun q hq => (hG_dθ q hq).deriv
    have hgrad_G : ∀ q ∈ U, ∀ i : Fin 3, grad3D G q i = grad3D G_formula q i := by
      intro q hq i
      have hcont : Continuous (fun s : ℝ => Function.update q i s) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = i
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hmem : (fun s : ℝ => Function.update q i s) ⁻¹' U ∈ nhds (q i) := by
        apply IsOpen.mem_nhds (hU_open.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hq
      have hev : (fun s => G (Function.update q i s)) =ᶠ[nhds (q i)] (fun s => G_formula (Function.update q i s)) := by
        filter_upwards [hmem] with s hs; exact hG_formula _ hs
      exact Filter.EventuallyEq.deriv_eq hev
    have hhess_G : ∀ i l : Fin 3, hess3D G (qPt idx) i l = hess3D G_formula (qPt idx) i l := by
      intro i l
      have hcont : Continuous (fun s : ℝ => Function.update (qPt idx) l s) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = l
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hmem : (fun s : ℝ => Function.update (qPt idx) l s) ⁻¹' U ∈ nhds (qPt idx l) := by
        apply IsOpen.mem_nhds (hU_open.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hq_mem
      have hev : (fun s => grad3D G (Function.update (qPt idx) l s) i) =ᶠ[nhds (qPt idx l)]
          (fun s => grad3D G_formula (Function.update (qPt idx) l s) i) := by
        filter_upwards [hmem] with s hs; exact hgrad_G _ hs i
      exact Filter.EventuallyEq.deriv_eq hev
    -- Key algebraic identity for `grad3D G_formula q 1` on `U`:
    -- `(1 - u²) * G_u = σ₀ * d * R^d * P_{d-1}(u) - u * R * G_R`!
    have hGu_id : ∀ q ∈ U,
        grad3D G_formula q 1 =
          (σ₀ * (d : ℝ) * (q 0) ^ d * (legendrePoly (d - 1)).eval (q 1) -
            q 1 * q 0 * grad3D G_formula q 0) / (1 - (q 1) ^ 2) := by
      intro q hq
      rw [hG_g1 q hq, hG_g0 q hq]
      have h1u : 1 - (q 1) ^ 2 ≠ 0 := ne_of_gt (by nlinarith [hq.2.1, hq.2.2])
      have hsq_pos : 0 < Real.sqrt (1 - (q 1) ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hq.2.1, hq.2.2])
      have hsq_ne : Real.sqrt (1 - (q 1) ^ 2) ≠ 0 := ne_of_gt hsq_pos
      have hsq_sq : Real.sqrt (1 - (q 1) ^ 2) ^ 2 = 1 - (q 1) ^ 2 := Real.sq_sqrt (by nlinarith [hq.2.1, hq.2.2])
      have hid := congrArg (fun poly : ℝ[X] => poly.eval (q 1)) (legendrePoly_deriv_identity (d - 1))
      have hd_eq : d - 1 + 1 = d := by omega
      rw [hd_eq] at hid
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hid
      have hsm : Real.sqrt (1 - (q 1) ^ 2) ^ M = Real.sqrt (1 - (q 1) ^ 2) ^ (M - 1) * Real.sqrt (1 - (q 1) ^ 2) := by
        rw [← pow_succ]; congr 1; omega
      have hRd : q 0 ^ d = q 0 * q 0 ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      have hRM : q 0 ^ M = q 0 * q 0 ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
      rw [eq_div_iff h1u]
      calc (σ₀ * q 0 ^ d * (Polynomial.derivative (legendrePoly d)).eval (q 1) +
            q 0 ^ M * ((M : ℝ) * Real.sqrt (1 - q 1 ^ 2) ^ (M - 1) * (-q 1 / Real.sqrt (1 - q 1 ^ 2))) *
              Real.cos ((M : ℝ) * q 2)) * (1 - q 1 ^ 2)
          = σ₀ * q 0 ^ d * ((1 - q 1 ^ 2) * (Polynomial.derivative (legendrePoly d)).eval (q 1)) -
            q 1 * q 0 ^ M * (M : ℝ) * Real.sqrt (1 - q 1 ^ 2) ^ (M - 1) *
              (Real.sqrt (1 - q 1 ^ 2) ^ 2 / Real.sqrt (1 - q 1 ^ 2)) * Real.cos ((M : ℝ) * q 2) := by
              rw [hsq_sq]; ring
        _ = σ₀ * q 0 ^ d * ((d : ℝ) * ((legendrePoly (d - 1)).eval (q 1) - q 1 * (legendrePoly d).eval (q 1))) -
            q 1 * q 0 ^ M * (M : ℝ) * (Real.sqrt (1 - q 1 ^ 2) ^ (M - 1) * Real.sqrt (1 - q 1 ^ 2)) *
              Real.cos ((M : ℝ) * q 2) := by
              rw [hid]; field_simp [hsq_ne]
        _ = σ₀ * (d : ℝ) * q 0 ^ d * (legendrePoly (d - 1)).eval (q 1) -
            q 1 * q 0 * (σ₀ * (d : ℝ) * q 0 ^ (d - 1) * (legendrePoly d).eval (q 1) +
              (M : ℝ) * q 0 ^ (M - 1) * Real.sqrt (1 - q 1 ^ 2) ^ M * Real.cos ((M : ℝ) * q 2)) := by
              rw [← hsm, hRd, hRM]; ring
    -- Evaluate all 3 components of `grad3D G (qPt idx) = 0`:
    have hg0 : grad3D G_formula (qPt idx) 0 = 0 := by
      rw [hG_g0 (qPt idx) hq_mem]
      dsimp only [qPt, pr, j, k]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hcos_θ j k]
      have hs_pos : 0 < Real.sqrt (1 - (u j) ^ 2) := Real.sqrt_pos.mpr (by have h := hu_Ioo j; nlinarith [h.1, h.2])
      have hs_ne : Real.sqrt (1 - (u j) ^ 2) ≠ 0 := ne_of_gt hs_pos
      have hsm : Real.sqrt (1 - (u j) ^ 2) ^ M = Real.sqrt (1 - (u j) ^ 2) ^ (M - 1) * Real.sqrt (1 - (u j) ^ 2) := by
        rw [← pow_succ]; congr 1; omega
      have h1 := congrArg (fun t => Real.sqrt (1 - (u j) ^ 2) * t) (hF1 j)
      rw [mul_zero] at h1
      rw [hsm]; rw [← h1]; field_simp [hs_ne]; ring
    have hPd1_zero : (legendrePoly (d - 1)).eval (u j) = 0 := by
      have h2 := hF2 j
      have hσ₀_ne : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hR_ne : (R j) ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (hR_pos j))
      exact ((mul_eq_zero.mp h2).resolve_right hR_ne |> mul_eq_zero.mp).resolve_left (mul_ne_zero hσ₀_ne hd_ne)
    have hg1 : grad3D G_formula (qPt idx) 1 = 0 := by
      rw [hGu_id (qPt idx) hq_mem, hg0]
      dsimp only [qPt, pr, j]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      rw [hPd1_zero]; simp
    have hg2 : grad3D G_formula (qPt idx) 2 = 0 := by
      rw [hG_g2 (qPt idx) hq_mem]
      dsimp only [qPt, pr, j, k]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hsin_θ j k]; ring
    have hG_grad0 : ∀ i : Fin 3, grad3D G (qPt idx) i = 0 := by
      intro i; rw [hgrad_G (qPt idx) hq_mem i]
      match i with
      | 0 => exact hg0
      | 1 => exact hg1
      | 2 => exact hg2
    -- Compute the Hessian entries of `G_formula` at `qPt idx`:
    have hs_pos : 0 < Real.sqrt (1 - (u j) ^ 2) := Real.sqrt_pos.mpr (by have h := hu_Ioo j; nlinarith [h.1, h.2])
    have h1u_pos : 0 < 1 - (u j) ^ 2 := by have h := hu_Ioo j; nlinarith [h.1, h.2]
    have h1u_ne : 1 - (u j) ^ 2 ≠ 0 := ne_of_gt h1u_pos
    -- `H_{20} = H_{21} = H_{02} = H_{12} = 0` (since `sin(M θ_ℓ) = 0`) and `H_{22} ≠ 0`:
    have hh20 : hess3D G_formula (qPt idx) 2 0 = 0 := by
      change deriv (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 2) (qPt idx 0) = 0
      have hcont : Continuous (fun r : ℝ => Function.update (qPt idx) 0 r) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 0
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 2) =ᶠ[nhds (qPt idx 0)] (fun _ => 0) := by
        have hmem : (fun r => Function.update (qPt idx) 0 r) ⁻¹' U ∈ nhds (qPt idx 0) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with r hr
        rw [hG_g2 _ hr, hq_val]
        simp [Function.update, hsin_θ j k]
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
    have hh21 : hess3D G_formula (qPt idx) 2 1 = 0 := by
      change deriv (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 2) (qPt idx 1) = 0
      have hcont : Continuous (fun v : ℝ => Function.update (qPt idx) 1 v) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 1
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 2) =ᶠ[nhds (qPt idx 1)] (fun _ => 0) := by
        have hmem : (fun v => Function.update (qPt idx) 1 v) ⁻¹' U ∈ nhds (qPt idx 1) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with v hv
        rw [hG_g2 _ hv, hq_val]
        simp [Function.update, hsin_θ j k]
      rw [Filter.EventuallyEq.deriv_eq hev, deriv_const]
    have hh02 : hess3D G_formula (qPt idx) 0 2 = 0 := by
      change deriv (fun t => grad3D G_formula (Function.update (qPt idx) 2 t) 0) (qPt idx 2) = 0
      have hcont : Continuous (fun t : ℝ => Function.update (qPt idx) 2 t) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 2
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun t => grad3D G_formula (Function.update (qPt idx) 2 t) 0) =ᶠ[nhds (qPt idx 2)]
          (fun t => σ₀ * (d : ℝ) * (R j) ^ (d - 1) * (legendrePoly d).eval (u j) +
            (M : ℝ) * (R j) ^ (M - 1) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * Real.cos ((M : ℝ) * t)) := by
        have hmem : (fun t => Function.update (qPt idx) 2 t) ⁻¹' U ∈ nhds (qPt idx 2) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with t ht
        rw [hG_g0 _ ht, hq_val]; simp [Function.update]
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hd2 := ((((hasDerivAt_id' (qPt idx 2)).const_mul (M : ℝ)).cos).const_mul
        ((M : ℝ) * (R j) ^ (M - 1) * (Real.sqrt (1 - (u j) ^ 2)) ^ M)).const_add
        (σ₀ * (d : ℝ) * (R j) ^ (d - 1) * (legendrePoly d).eval (u j))
      rw [hd2.deriv, hq_val]; simp [hsin_θ j k]
    have hh12 : hess3D G_formula (qPt idx) 1 2 = 0 := by
      change deriv (fun t => grad3D G_formula (Function.update (qPt idx) 2 t) 1) (qPt idx 2) = 0
      have hcont : Continuous (fun t : ℝ => Function.update (qPt idx) 2 t) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 2
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun t => grad3D G_formula (Function.update (qPt idx) 2 t) 1) =ᶠ[nhds (qPt idx 2)]
          (fun t => σ₀ * (R j) ^ d * (Polynomial.derivative (legendrePoly d)).eval (u j) +
            (R j) ^ M * ((M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ (M - 1) * (-u j / Real.sqrt (1 - (u j) ^ 2))) *
              Real.cos ((M : ℝ) * t)) := by
        have hmem : (fun t => Function.update (qPt idx) 2 t) ⁻¹' U ∈ nhds (qPt idx 2) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with t ht
        rw [hG_g1 _ ht, hq_val]; simp [Function.update]
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hd2 := ((((hasDerivAt_id' (qPt idx 2)).const_mul (M : ℝ)).cos).const_mul
        ((R j) ^ M * ((M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ (M - 1) * (-u j / Real.sqrt (1 - (u j) ^ 2))))).const_add
        (σ₀ * (R j) ^ d * (Polynomial.derivative (legendrePoly d)).eval (u j))
      rw [hd2.deriv, hq_val]; simp [hsin_θ j k]
    have hh22 : hess3D G_formula (qPt idx) 2 2 =
        -((M : ℝ) ^ 2) * (R j) ^ M * (Real.sqrt (1 - (u j) ^ 2)) ^ M * σ j := by
      change deriv (fun t => grad3D G_formula (Function.update (qPt idx) 2 t) 2) (qPt idx 2) = _
      have hcont : Continuous (fun t : ℝ => Function.update (qPt idx) 2 t) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 2
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun t => grad3D G_formula (Function.update (qPt idx) 2 t) 2) =ᶠ[nhds (qPt idx 2)]
          (fun t => -((M : ℝ) * (R j) ^ M * (Real.sqrt (1 - (u j) ^ 2)) ^ M) * Real.sin ((M : ℝ) * t)) := by
        have hmem : (fun t => Function.update (qPt idx) 2 t) ⁻¹' U ∈ nhds (qPt idx 2) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with t ht
        rw [hG_g2 _ ht]; simp [qPt, pr, j, Function.update]
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hd2 := (((hasDerivAt_id' (qPt idx 2)).const_mul (M : ℝ)).sin).const_mul
        (-((M : ℝ) * (R j) ^ M * (Real.sqrt (1 - (u j) ^ 2)) ^ M))
      rw [hd2.deriv]
      dsimp only [qPt, pr, j, k]
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hcos_θ j k]; ring
    -- `H_{00} = σ_j * M * (M - d) * s_j^M * R_j^{M - 2}`:
    have hh00_hd : HasDerivAt (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 0)
        (σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * (R j) ^ (M - 2)) (qPt idx 0) := by
      have hcont : Continuous (fun r : ℝ => Function.update (qPt idx) 0 r) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 0
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 0) =ᶠ[nhds (qPt idx 0)]
          (fun r => (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j)) * r ^ (d - 1) +
            ((M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * σ j) * r ^ (M - 1)) := by
        have hmem : (fun r => Function.update (qPt idx) 0 r) ⁻¹' U ∈ nhds (qPt idx 0) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with r hr
        rw [hG_g0 _ hr]; simp [qPt, pr, j, k, Function.update, hcos_θ j k]; ring
      have hd_rhs := (((hasDerivAt_pow (d - 1) (R j)).const_mul (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j))).fun_add
        ((hasDerivAt_pow (M - 1) (R j)).const_mul ((M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * σ j)))
      have hd_eq : (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j)) * (((d - 1 : ℕ) : ℝ) * (R j) ^ (d - 1 - 1)) +
          ((M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * σ j) * (((M - 1 : ℕ) : ℝ) * (R j) ^ (M - 1 - 1)) =
          σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * (R j) ^ (M - 2) := by
        have hrel : σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) * (R j) ^ (d - 1) =
            -(σ j * (M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * (R j) ^ (M - 1)) := by
          have hg0' := hg0
          rw [hG_g0 (qPt idx) hq_mem] at hg0'
          dsimp only [qPt, pr, j, k] at hg0'
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] at hg0'
          rw [hcos_θ j k] at hg0'
          linarith
        have hR_ne : R j ≠ 0 := ne_of_gt (hR_pos j)
        have hpow_d : R j ^ (d - 1) = R j * R j ^ (d - 1 - 1) := by rw [← pow_succ']; congr 1; omega
        have hpow_M : R j ^ (M - 1) = R j * R j ^ (M - 1 - 1) := by rw [← pow_succ']; congr 1; omega
        have hsub_M : M - 1 - 1 = M - 2 := by omega
        have hc_d : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hc_M : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        apply mul_left_cancel₀ hR_ne
        rw [hc_d, hc_M, hsub_M]
        calc R j * (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) * (((d : ℝ) - 1) * R j ^ (d - 1 - 1)) +
              (M : ℝ) * Real.sqrt (1 - u j ^ 2) ^ M * σ j * (((M : ℝ) - 1) * R j ^ (M - 2)))
            = ((d : ℝ) - 1) * (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) * (R j * R j ^ (d - 1 - 1))) +
              ((M : ℝ) - 1) * (σ j * (M : ℝ) * Real.sqrt (1 - u j ^ 2) ^ M * (R j * R j ^ (M - 2))) := by ring
          _ = ((d : ℝ) - 1) * (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) * R j ^ (d - 1)) +
              ((M : ℝ) - 1) * (σ j * (M : ℝ) * Real.sqrt (1 - u j ^ 2) ^ M * R j ^ (M - 1)) := by
              rw [← hpow_d, ← hsub_M, ← hpow_M]
          _ = ((d : ℝ) - 1) * (-(σ j * (M : ℝ) * Real.sqrt (1 - u j ^ 2) ^ M * R j ^ (M - 1))) +
              ((M : ℝ) - 1) * (σ j * (M : ℝ) * Real.sqrt (1 - u j ^ 2) ^ M * R j ^ (M - 1)) := by rw [hrel]
          _ = R j * (σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * Real.sqrt (1 - u j ^ 2) ^ M * R j ^ (M - 2)) := by
              rw [hpow_M, hsub_M]; ring
      exact (hd_rhs.congr_deriv hd_eq).congr_of_eventuallyEq hev
    have hh00 : hess3D G_formula (qPt idx) 0 0 =
        σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * (R j) ^ (M - 2) :=
      hh00_hd.deriv
    -- Differentiate `hGu_id` wrt `R` and `u` at `qPt idx`:
    have hh10 : hess3D G_formula (qPt idx) 1 0 =
        -(u j * R j / (1 - (u j) ^ 2)) * hess3D G_formula (qPt idx) 0 0 := by
      change deriv (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 1) (qPt idx 0) = _
      have hcont : Continuous (fun r : ℝ => Function.update (qPt idx) 0 r) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 0
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 1) =ᶠ[nhds (qPt idx 0)]
          (fun r => (-(u j) / (1 - (u j) ^ 2)) * (r * grad3D G_formula (Function.update (qPt idx) 0 r) 0)) := by
        have hmem : (fun r => Function.update (qPt idx) 0 r) ⁻¹' U ∈ nhds (qPt idx 0) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with r hr
        rw [hGu_id _ hr, hq_val]
        simp [Function.update, hPd1_zero]; ring
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hh00_hd' : HasDerivAt (fun r => grad3D G_formula (Function.update (qPt idx) 0 r) 0)
          (hess3D G_formula (qPt idx) 0 0) (qPt idx 0) := by rw [hh00]; exact hh00_hd
      have hd := ((hasDerivAt_id' (qPt idx 0)).fun_mul hh00_hd').const_mul (-(u j) / (1 - (u j) ^ 2))
      rw [hd.deriv]
      simp only [Function.update_eq_self, hg0, one_mul, zero_add]
      dsimp only [qPt, pr, j]; simp only [Matrix.cons_val_zero, Matrix.head_cons]; ring
    have hh01_hd : HasDerivAt (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 0)
        (hess3D G_formula (qPt idx) 0 1) (qPt idx 1) := by
      -- `grad3D G_formula (q with u ↦ v) 0` is smooth in `v` near `u j`!
      have hcont : Continuous (fun v : ℝ => Function.update (qPt idx) 1 v) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 1
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 0) =ᶠ[nhds (qPt idx 1)]
          (fun v => (σ₀ * (d : ℝ) * (R j) ^ (d - 1)) * (legendrePoly d).eval v +
            ((M : ℝ) * (R j) ^ (M - 1) * σ j) * (Real.sqrt (1 - v ^ 2)) ^ M) := by
        have hmem : (fun v => Function.update (qPt idx) 1 v) ⁻¹' U ∈ nhds (qPt idx 1) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with v hv
        rw [hG_g0 _ hv, hq_val]; simp [Function.update, hcos_θ j k]; ring
      have hq1_eq : qPt idx 1 = u j := rfl
      have hd_rhs := (((legendrePoly d).hasDerivAt (u j)).const_mul (σ₀ * (d : ℝ) * (R j) ^ (d - 1))).fun_add
        (((hs_deriv (u j) (hu_Ioo j)).fun_pow M).const_mul ((M : ℝ) * (R j) ^ (M - 1) * σ j))
      rw [hq1_eq] at hev
      have hd := hd_rhs.congr_of_eventuallyEq hev
      change HasDerivAt _ (deriv _ _) _
      rw [hq1_eq, hd.deriv]; exact hd
    -- Compute `H_{11}` directly from `hGu_id` using `hh01_hd`!
    have hh11 : hess3D G_formula (qPt idx) 1 1 =
        (σ₀ * (d : ℝ) * (R j) ^ d * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j) -
          u j * R j * hess3D G_formula (qPt idx) 0 1) / (1 - (u j) ^ 2) := by
      change deriv (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 1) (qPt idx 1) = _
      have hcont : Continuous (fun v : ℝ => Function.update (qPt idx) 1 v) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 1
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 1) =ᶠ[nhds (qPt idx 1)]
          (fun v => (σ₀ * (d : ℝ) * (R j) ^ d * (legendrePoly (d - 1)).eval v -
            v * R j * grad3D G_formula (Function.update (qPt idx) 1 v) 0) / (1 - v ^ 2)) := by
        have hmem : (fun v => Function.update (qPt idx) 1 v) ⁻¹' U ∈ nhds (qPt idx 1) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with v hv
        rw [hGu_id _ hv, hq_val]; simp [Function.update]
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hq1_eq : qPt idx 1 = u j := rfl
      have hnum_d : HasDerivAt (fun v => σ₀ * (d : ℝ) * (R j) ^ d * (legendrePoly (d - 1)).eval v -
            v * R j * grad3D G_formula (Function.update (qPt idx) 1 v) 0)
          (σ₀ * (d : ℝ) * (R j) ^ d * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j) -
            (R j * grad3D G_formula (qPt idx) 0 + u j * R j * hess3D G_formula (qPt idx) 0 1)) (qPt idx 1) := by
        have h1 := ((legendrePoly (d - 1)).hasDerivAt (u j)).const_mul (σ₀ * (d : ℝ) * (R j) ^ d)
        have h2 := ((hasDerivAt_id' (u j)).mul_const (R j)).fun_mul (by rwa [hq1_eq] at hh01_hd)
        rw [hq1_eq]
        exact (h1.fun_sub h2).congr_deriv (by
          rw [← hq1_eq, Function.update_eq_self, hq1_eq]; ring)
      have hden_d : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * u j) (qPt idx 1) := by
        rw [hq1_eq]
        have h := (hasDerivAt_const (u j) (1 : ℝ)).fun_sub (hasDerivAt_pow 2 (u j))
        exact h.congr_deriv (by ring)
      have hq_d := hnum_d.fun_div hden_d (by rw [hq1_eq]; exact h1u_ne)
      rw [hq_d.deriv]
      rw [Function.update_eq_self, hq1_eq]
      simp only [hPd1_zero, hg0, mul_zero, sub_zero, zero_mul, zero_add]
      field_simp [h1u_ne]
    -- Also verify `H_{01} = H_{10}` by direct evaluation of `hh01_hd`:
    have hh01_eq_10 : hess3D G_formula (qPt idx) 0 1 = hess3D G_formula (qPt idx) 1 0 := by
      have hcont : Continuous (fun v : ℝ => Function.update (qPt idx) 1 v) := by
        rw [continuous_pi_iff]; intro m
        by_cases hm : m = 1
        · subst hm; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hm] using continuous_const
      have hev : (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 0) =ᶠ[nhds (qPt idx 1)]
          (fun v => (σ₀ * (d : ℝ) * (R j) ^ (d - 1)) * (legendrePoly d).eval v +
            ((M : ℝ) * (R j) ^ (M - 1) * σ j) * (Real.sqrt (1 - v ^ 2)) ^ M) := by
        have hmem : (fun v => Function.update (qPt idx) 1 v) ⁻¹' U ∈ nhds (qPt idx 1) :=
          IsOpen.mem_nhds (hU_open.preimage hcont) (by simpa [Function.update_eq_self] using hq_mem)
        filter_upwards [hmem] with v hv
        rw [hG_g0 _ hv]; simp [qPt, pr, j, k, Function.update, hcos_θ j k]; ring
      change deriv (fun v => grad3D G_formula (Function.update (qPt idx) 1 v) 0) (qPt idx 1) = _
      rw [Filter.EventuallyEq.deriv_eq hev]
      have hq1_eq : qPt idx 1 = u j := rfl
      have hd := (((legendrePoly d).hasDerivAt (u j)).const_mul (σ₀ * (d : ℝ) * (R j) ^ (d - 1))).fun_add
        (((hs_deriv (u j) (hu_Ioo j)).fun_pow M).const_mul ((M : ℝ) * (R j) ^ (M - 1) * σ j))
      rw [hq1_eq, hd.deriv, hh10, hh00]
      have hid := congrArg (fun poly : ℝ[X] => poly.eval (u j)) (legendrePoly_deriv_identity (d - 1))
      have hd_eq : d - 1 + 1 = d := by omega
      rw [hd_eq] at hid
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, hPd1_zero, zero_sub] at hid
      have hPd' : (Polynomial.derivative (legendrePoly d)).eval (u j) =
          -((d : ℝ) * u j * (legendrePoly d).eval (u j)) / (1 - (u j) ^ 2) := by
        rw [eq_div_iff h1u_ne]; linarith
      have hrel : σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) * (R j) ^ (d - 1) =
          -(σ j * (M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * (R j) ^ (M - 1)) := by
        have hg0' := hg0
        rw [hG_g0 (qPt idx) hq_mem] at hg0'
        dsimp only [qPt, pr, j, k] at hg0'
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] at hg0'
        rw [hcos_θ j k] at hg0'
        linarith
      have hsq_sq : Real.sqrt (1 - (u j) ^ 2) ^ 2 = 1 - (u j) ^ 2 := Real.sq_sqrt (le_of_lt h1u_pos)
      have hsm : Real.sqrt (1 - (u j) ^ 2) ^ M = Real.sqrt (1 - (u j) ^ 2) ^ (M - 1) * Real.sqrt (1 - (u j) ^ 2) := by
        rw [← pow_succ]; congr 1; omega
      have hRM : (R j) ^ (M - 1) = R j * (R j) ^ (M - 2) := by rw [← pow_succ']; congr 1; omega
      rw [hPd']
      have hs_ne : Real.sqrt (1 - (u j) ^ 2) ≠ 0 := ne_of_gt hs_pos
      field_simp [h1u_ne, hs_ne]
      have h1 : σ₀ * (d : ℝ) ^ 2 * R j ^ (d - 1) * (legendrePoly d).eval (u j) =
          (d : ℝ) * (σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) * R j ^ (d - 1)) := by ring
      rw [h1, hrel, hsm, hRM]
      linear_combination (u j * σ j * (M : ℝ) ^ 2 * R j * R j ^ (M - 2) *
        Real.sqrt (1 - (u j) ^ 2) ^ (M - 1)) * hsq_sq
    -- Compute `det (hess3D G (qPt idx)) ≠ 0`!
    have hG_det : Matrix.det (hess3D G (qPt idx)) ≠ 0 := by
      have hmat : hess3D G (qPt idx) = hess3D G_formula (qPt idx) := by
        ext i l; exact hhess_G i l
      rw [hmat, Matrix.det_fin_three, hh02, hh12, hh20, hh21]
      have hdet_simp :
          hess3D G_formula (qPt idx) 0 0 * hess3D G_formula (qPt idx) 1 1 * hess3D G_formula (qPt idx) 2 2 -
          hess3D G_formula (qPt idx) 0 0 * 0 * 0 -
          hess3D G_formula (qPt idx) 0 1 * hess3D G_formula (qPt idx) 1 0 * hess3D G_formula (qPt idx) 2 2 +
          hess3D G_formula (qPt idx) 0 1 * 0 * 0 + 0 * hess3D G_formula (qPt idx) 1 0 * 0 -
          0 * hess3D G_formula (qPt idx) 1 1 * 0 =
          (hess3D G_formula (qPt idx) 0 0 * hess3D G_formula (qPt idx) 1 1 -
            hess3D G_formula (qPt idx) 0 1 * hess3D G_formula (qPt idx) 1 0) *
          hess3D G_formula (qPt idx) 2 2 := by ring
      rw [hdet_simp, hh11, hh01_eq_10, hh10]
      have hcancel :
          hess3D G_formula (qPt idx) 0 0 *
            ((σ₀ * (d : ℝ) * (R j) ^ d * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j) -
              u j * R j * (-(u j * R j / (1 - (u j) ^ 2)) * hess3D G_formula (qPt idx) 0 0)) / (1 - (u j) ^ 2)) -
          (-(u j * R j / (1 - (u j) ^ 2)) * hess3D G_formula (qPt idx) 0 0) *
            (-(u j * R j / (1 - (u j) ^ 2)) * hess3D G_formula (qPt idx) 0 0) =
          hess3D G_formula (qPt idx) 0 0 *
            (σ₀ * (d : ℝ) * (R j) ^ d * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j)) /
            (1 - (u j) ^ 2) := by
        field_simp [h1u_ne]; ring
      rw [hcancel, hh00, hh22]
      have hJ_ne := hJne j
      have hsm : Real.sqrt (1 - (u j) ^ 2) ^ M = Real.sqrt (1 - (u j) ^ 2) ^ (M - 1) * Real.sqrt (1 - (u j) ^ 2) := by
        rw [← pow_succ]; congr 1; omega
      have hRd : (R j) ^ d = R j * (R j) ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      have hσj_ne : σ j ≠ 0 := by rcases hσ_sgn j with h | h <;> rw [h] <;> norm_num
      have h22_ne : -((M : ℝ) ^ 2) * (R j) ^ M * (Real.sqrt (1 - (u j) ^ 2)) ^ M * σ j ≠ 0 := by
        apply mul_ne_zero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · exact neg_ne_zero.mpr (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
            · exact pow_ne_zero M (ne_of_gt (hR_pos j))
          · exact pow_ne_zero M (ne_of_gt hs_pos)
        · exact hσj_ne
      apply mul_ne_zero _ h22_ne
      apply div_ne_zero _ h1u_ne
      have hfact :
          (σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * (Real.sqrt (1 - (u j) ^ 2)) ^ M * (R j) ^ (M - 2)) *
          (σ₀ * (d : ℝ) * (R j) ^ d * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j)) =
          (Real.sqrt (1 - (u j) ^ 2) * R j) *
          ((σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * (Real.sqrt (1 - (u j) ^ 2)) ^ (M - 1) * (R j) ^ (M - 2)) *
           (σ₀ * (d : ℝ) * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j) * (R j) ^ (d - 1))) := by
        rw [hsm, hRd]; ring
      rw [hfact]
      exact mul_ne_zero (mul_ne_zero (ne_of_gt hs_pos) (ne_of_gt (hR_pos j))) hJ_ne
    exact nondeg_of_smooth_chart (F := H_lim) (Φ := sphChart) (JΦ := JΦ) (HΦ := HΦ)
      hH_sm hU_open hq_mem hΦ_d1 hHΦ hdet_ne hG_grad0 hG_det
  -- Radial bounds `0 < R_lo ≤ R_hi`:
  have hne_fin : (Finset.univ : Finset (Fin (d - 1))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let R_lo : ℝ := Finset.inf' Finset.univ hne_fin R
  let R_hi : ℝ := Finset.sup' Finset.univ hne_fin R
  have hRlo_pos : 0 < R_lo := by
    rw [Finset.lt_inf'_iff]; intro j _; exact hR_pos j
  have hR_bnds : ∀ idx, R_lo ≤ Real.sqrt (sqNorm3 (p idx)) ∧ Real.sqrt (sqNorm3 (p idx)) ≤ R_hi := by
    intro idx; rw [hnorm_p idx]
    exact ⟨Finset.inf'_le R (Finset.mem_univ _), Finset.le_sup' R (Finset.mem_univ _)⟩
  have hlo_hi : R_lo ≤ R_hi :=
    le_trans (Finset.inf'_le R (Finset.mem_univ ⟨0, by omega⟩))
      (Finset.le_sup' R (Finset.mem_univ ⟨0, by omega⟩))
  exact ⟨p, R_lo, R_hi, hRlo_pos, hlo_hi, hp_inj, hR_bnds,
    fun k => (hnondeg_all k).1, fun k => (hnondeg_all k).2⟩

/-! ## Section 4: Cylindrical Monomial Expansion of `solidZonal (2m) e3` & ABK Limit -/

/-- Exact cylindrical expansion `solidZonal (2m) e3 x = ∑_{s=0}^m a s (x₀² + x₁²)^s (x₂²)^(m - s)`
    with explicit `a 0 = 1` and `a 1 = -m(2m - 1)/2` for every `m ≥ 1`! -/
theorem solidZonal_e3_cyl_coeffs (m : ℕ) (hm : 1 ≤ m) :
    ∃ a : ℕ → ℝ,
      a 0 = 1 ∧
      a 1 = -((m : ℝ) * (2 * (m : ℝ) - 1) / 2) ∧
      ∀ x : Fin 3 → ℝ,
        solidZonal (2 * m) e3 x =
          ∑ s ∈ Finset.range (m + 1), a s * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (m - s) := by
  -- Define `a` explicitly as in `solidZonal_e3_even_cyl`
  let a (s : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (m + 1),
      if s ≤ j then
        binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (2 * m - 2 * j)) * ((Nat.choose j s : ℕ) : ℝ)
      else 0
  have hrep : ∀ x : Fin 3 → ℝ,
      solidZonal (2 * m) e3 x =
        ∑ s ∈ Finset.range (m + 1), a s * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (m - s) := by
    intro x
    unfold solidZonal
    have hrange : 2 * m / 2 + 1 = m + 1 := by omega
    rw [hrange]
    have h1 : ∀ j ∈ Finset.range (m + 1),
        binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (2 * m - 2 * j)) * (dot3 e3 x) ^ (2 * m - 2 * j) * (sqNorm3 e3) ^ j * (sqNorm3 x) ^ j =
        ∑ s ∈ Finset.range (m + 1),
          (if s ≤ j then
            binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
              ((2 : ℝ) ^ (2 * m - 2 * j)) * ((Nat.choose j s : ℕ) : ℝ)
          else 0) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (m - s) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [dot3_e3, sqNorm3_e3, one_pow, mul_one]
      have hsq : sqNorm3 x = (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by unfold sqNorm3; ring
      rw [hsq, add_pow (x 0 ^ 2 + x 1 ^ 2) (x 2 ^ 2) j, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ m + 1))]
      · apply Finset.sum_congr rfl; intro s hs
        have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        simp only [hsj, ↓reduceIte]
        have hzpow : x 2 ^ (2 * m - 2 * j) * (x 2 ^ 2) ^ (j - s) = (x 2 ^ 2) ^ (m - s) := by
          rw [show 2 * m - 2 * j = 2 * (m - j) by omega, pow_mul, ← pow_add]
          congr 1; omega
        linear_combination
          (binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            ((2 : ℝ) ^ (2 * m - 2 * j)) * ((Nat.choose j s : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ s) * hzpow
      · intro s _ hs
        have hnot : ¬ (s ≤ j) := by rw [Finset.mem_range] at hs; omega
        simp [hnot]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    dsimp only [a]; rw [Finset.sum_mul, Finset.sum_mul]
  -- Evaluate at `x = e3 = ![0, 0, 1]` to get `a 0 = 1`:
  have ha0 : a 0 = 1 := by
    have h := hrep e3
    have hlhs : solidZonal (2 * m) e3 e3 = 1 := by
      simpa [e3] using solidZonal_e3_zaxis (2 * m) 1
    have hrhs : (∑ s ∈ Finset.range (m + 1), a s * (e3 0 ^ 2 + e3 1 ^ 2) ^ s * (e3 2 ^ 2) ^ (m - s)) = a 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [e3]
      · intro s _ hs0; simp [e3, zero_pow hs0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
    linarith
  -- Compute `a 1` from `laplacian3D (solidZonal (2m) e3) ![0, 0, 1] = 0`!
  have ha1 : a 1 = -((m : ℝ) * (2 * (m : ℝ) - 1) / 2) := by
    have h0 := solidZonal_harmonic_x (2 * m) e3 e3
    rw [show (fun z => solidZonal (2 * m) e3 z) =
        (fun z => ∑ s ∈ Finset.range (m + 1), a s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) from
        funext hrep] at h0
    -- Compute `hess3D (solidZonal (2m) e3) e3 i i` for `i = 0, 1, 2` directly!
    -- Even faster: `laplacian3D` at `e3 = ![0, 0, 1]` vanishes:
    -- `∂_{00}|_{e3} = 2 * a 1`, `∂_{11}|_{e3} = 2 * a 1`, `∂_{22}|_{e3} = (2m)(2m - 1) * a 0`!
    have h20 : hess3D (fun z => solidZonal (2 * m) e3 z) e3 0 0 = 2 * a 1 := by
      have hfn : (fun s => solidZonal (2 * m) e3 (Function.update e3 0 s)) =
          (fun s => ∑ t ∈ Finset.range (m + 1), a t * s ^ (2 * t)) := by
        ext s; rw [hrep]; apply Finset.sum_congr rfl; intro t _
        simp [e3, Function.update, ← pow_mul]
      have hgrad0 : ∀ s : ℝ, grad3D (fun z => solidZonal (2 * m) e3 z) (Function.update e3 0 s) 0 =
          ∑ t ∈ Finset.range (m + 1), a t * (((2 * t : ℕ) : ℝ) * s ^ (2 * t - 1)) := by
        intro s; unfold grad3D
        have hf : (fun r => solidZonal (2 * m) e3 (Function.update (Function.update e3 0 s) 0 r)) =
            (fun r => ∑ t ∈ Finset.range (m + 1), a t * r ^ (2 * t)) := by
          ext r; rw [Function.update_idem, hrep]; apply Finset.sum_congr rfl; intro t _
          simp [e3, Function.update, ← pow_mul]
        rw [hf]
        exact (HasDerivAt.fun_sum (fun t _ => (hasDerivAt_pow (2 * t) s).const_mul (a t))).deriv
      change deriv (fun s => grad3D (fun z => solidZonal (2 * m) e3 z) (Function.update e3 0 s) 0) (e3 0) = 2 * a 1
      simp_rw [hgrad0]
      have hd2 := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun t _ =>
        ((hasDerivAt_pow (2 * t - 1) (0 : ℝ)).const_mul ((2 * t : ℕ) : ℝ)).const_mul (a t))
      have h0e : e3 0 = 0 := rfl
      rw [h0e, hd2.deriv]
      rw [Finset.sum_eq_single 1]
      · simp; ring
      · intro t _ ht1
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · have hpos : 0 < 2 * t - 1 - 1 := by omega
          simp [zero_pow (Nat.ne_of_gt hpos)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have h21 : hess3D (fun z => solidZonal (2 * m) e3 z) e3 1 1 = 2 * a 1 := by
      have hgrad1 : ∀ s : ℝ, grad3D (fun z => solidZonal (2 * m) e3 z) (Function.update e3 1 s) 1 =
          ∑ t ∈ Finset.range (m + 1), a t * (((2 * t : ℕ) : ℝ) * s ^ (2 * t - 1)) := by
        intro s; unfold grad3D
        have hf : (fun r => solidZonal (2 * m) e3 (Function.update (Function.update e3 1 s) 1 r)) =
            (fun r => ∑ t ∈ Finset.range (m + 1), a t * r ^ (2 * t)) := by
          ext r; rw [Function.update_idem, hrep]; apply Finset.sum_congr rfl; intro t _
          simp [e3, Function.update, ← pow_mul]
        rw [hf]
        exact (HasDerivAt.fun_sum (fun t _ => (hasDerivAt_pow (2 * t) s).const_mul (a t))).deriv
      change deriv (fun s => grad3D (fun z => solidZonal (2 * m) e3 z) (Function.update e3 1 s) 1) (e3 1) = 2 * a 1
      simp_rw [hgrad1]
      have hd2 := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun t _ =>
        ((hasDerivAt_pow (2 * t - 1) (0 : ℝ)).const_mul ((2 * t : ℕ) : ℝ)).const_mul (a t))
      have h1e : e3 1 = 0 := rfl
      rw [h1e, hd2.deriv]
      rw [Finset.sum_eq_single 1]
      · simp; ring
      · intro t _ ht1
        rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · have hpos : 0 < 2 * t - 1 - 1 := by omega
          simp [zero_pow (Nat.ne_of_gt hpos)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have h22 : hess3D (fun z => solidZonal (2 * m) e3 z) e3 2 2 = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
      have hgrad2 : ∀ s : ℝ, grad3D (fun z => solidZonal (2 * m) e3 z) (Function.update e3 2 s) 2 =
          ((2 * m : ℕ) : ℝ) * s ^ (2 * m - 1) := by
        intro s; unfold grad3D
        have hf : (fun r => solidZonal (2 * m) e3 (Function.update (Function.update e3 2 s) 2 r)) =
            (fun r => r ^ (2 * m)) := by
          ext r; rw [Function.update_idem]
          have hup : Function.update e3 2 r = ![0, 0, r] := by ext i; fin_cases i <;> simp [e3, Function.update]
          rw [hup, solidZonal_e3_zaxis]
        rw [hf]; exact (hasDerivAt_pow (2 * m) s).deriv
      change deriv (fun s => grad3D (fun z => solidZonal (2 * m) e3 z) (Function.update e3 2 s) 2) (e3 2) = _
      simp_rw [hgrad2]
      have h2e : e3 2 = 1 := rfl
      rw [h2e, ((hasDerivAt_pow (2 * m - 1) (1 : ℝ)).const_mul ((2 * m : ℕ) : ℝ)).deriv, one_pow, mul_one]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
    have hlap : hess3D (fun z => solidZonal (2 * m) e3 z) e3 0 0 +
        hess3D (fun z => solidZonal (2 * m) e3 z) e3 1 1 +
        hess3D (fun z => solidZonal (2 * m) e3 z) e3 2 2 = 0 := by
      have h := solidZonal_harmonic_x (2 * m) e3 e3
      unfold laplacian3D at h; rwa [Fin.sum_univ_three] at h
    rw [h20, h21, h22] at hlap
    linarith
  exact ⟨a, ha0, ha1, hrep⟩

/-- **Limiting ABK 3D Potential Nondegeneracy (`M ≥ 3`):**
    `H_ABK u = -(1/2) * (u₀² + u₁²) + u₂² + (1 / M) * sectoralH M (u₀, u₁, u₂)`
    has `M` pairwise distinct strictly nondegenerate critical points `u_k = ![cos(2kπ/M), sin(2kπ/M), 0]`
    on the unit circle `u₀² + u₁² = 1`, `u₂ = 0`! -/
theorem abk_limit_3d_nondeg (M : ℕ) (hM : 3 ≤ M) :
    let H_ABK : (Fin 3 → ℝ) → ℝ := fun u =>
      -(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2 + (1 / (M : ℝ)) * sectoralH M (u 0) (u 1) (u 2)
    let uPt : Fin M → Fin 3 → ℝ := fun k =>
      ![Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ)),
        Real.sin (2 * Real.pi * (k.val : ℝ) / (M : ℝ)), 0]
    Function.Injective uPt ∧
    (∀ k : Fin M, ∀ i : Fin 3, grad3D H_ABK (uPt k) i = 0) ∧
    (∀ k : Fin M, Matrix.det (hess3D H_ABK (uPt k)) ≠ 0) := by
  dsimp only
  let H_ABK : (Fin 3 → ℝ) → ℝ := fun u =>
    -(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2 + (1 / (M : ℝ)) * sectoralH M (u 0) (u 1) (u 2)
  let uPt : Fin M → Fin 3 → ℝ := fun k =>
    ![Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ)),
      Real.sin (2 * Real.pi * (k.val : ℝ) / (M : ℝ)), 0]
  have hH_sm : IsSmoothC2 H_ABK :=
    isSmoothC2_add
      (isSmoothC2_add
        (isSmoothC2_const_mul _ (isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 0) 2)
          (isSmoothC2_pow (isSmoothC2_coord 1) 2)))
        (isSmoothC2_pow (isSmoothC2_coord 2) 2))
      (isSmoothC2_const_mul _ (isSmoothC2_sectoralH M))
  -- Injectivity of `uPt`:
  have hu_inj : Function.Injective uPt := by
    intro a b hab
    have hc : Real.cos (2 * Real.pi * (a.val : ℝ) / (M : ℝ)) = Real.cos (2 * Real.pi * (b.val : ℝ) / (M : ℝ)) := by
      simpa [uPt] using congrFun hab 0
    have hs : Real.sin (2 * Real.pi * (a.val : ℝ) / (M : ℝ)) = Real.sin (2 * Real.pi * (b.val : ℝ) / (M : ℝ)) := by
      simpa [uPt] using congrFun hab 1
    have hexp : Complex.exp (↑(2 * Real.pi * (a.val : ℝ) / (M : ℝ)) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * (b.val : ℝ) / (M : ℝ)) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨n, hn⟩
    have hre : 2 * Real.pi * (a.val : ℝ) / (M : ℝ) = 2 * Real.pi * (b.val : ℝ) / (M : ℝ) + (n : ℝ) * (2 * Real.pi) := by
      have h1 : (↑(2 * Real.pi * (a.val : ℝ) / (M : ℝ)) : ℂ) =
          (↑(2 * Real.pi * (b.val : ℝ) / (M : ℝ) + (n : ℝ) * (2 * Real.pi)) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination hn
      exact Complex.ofReal_injective h1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have ha_lt : (a.val : ℝ) < (M : ℝ) := by exact_mod_cast a.isLt
    have hb_lt : (b.val : ℝ) < (M : ℝ) := by exact_mod_cast b.isLt
    have hdiff : (a.val : ℝ) = (b.val : ℝ) + (n : ℝ) * (M : ℝ) := by
      field_simp [ne_of_gt hM_pos, Real.pi_ne_zero] at hre
      linarith
    have hint : (a.val : ℤ) = (b.val : ℤ) + n * (M : ℤ) := by exact_mod_cast hdiff
    have hn0 : n = 0 := by nlinarith [a.isLt, b.isLt]
    subst hn0; exact Fin.ext (by omega)
  -- Use cylindrical chart `cylChart (r, θ, z) = ![r cos θ, r sin θ, z]` at `q_k = ![1, 2kπ/M, 0]`!
  have hG_eq : ∀ q : Fin 3 → ℝ,
      H_ABK (cylChart q) = -(1 / 2 : ℝ) * (q 0) ^ 2 + (q 2) ^ 2 + (1 / (M : ℝ)) * (q 0) ^ M * Real.cos ((M : ℝ) * q 1) := by
    intro q
    dsimp only [H_ABK, cylChart]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [sectoralH_polar]
    have hcs := Real.cos_sq_add_sin_sq (q 1)
    linear_combination -(1 / 2 : ℝ) * (q 0) ^ 2 * hcs
  have hall : ∀ k : Fin M, (∀ i : Fin 3, grad3D H_ABK (uPt k) i = 0) ∧ Matrix.det (hess3D H_ABK (uPt k)) ≠ 0 := by
    intro k
    let θk : ℝ := 2 * Real.pi * (k.val : ℝ) / (M : ℝ)
    let qk : Fin 3 → ℝ := ![1, θk, 0]
    have hcyl_qk : cylChart qk = uPt k := by
      ext i; fin_cases i <;> simp [cylChart, qk, uPt, θk]
    rw [← hcyl_qk]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMθ : (M : ℝ) * θk = ((2 * k.val : ℕ) : ℝ) * Real.pi := by
      dsimp only [θk]; push_cast; field_simp [hM_ne]
    have hcos_k : Real.cos ((M : ℝ) * θk) = 1 := by
      rw [hMθ, Real.cos_nat_mul_pi]
      exact (show Even (2 * k.val) from ⟨k.val, by omega⟩).neg_one_pow
    have hsin_k : Real.sin ((M : ℝ) * θk) = 0 := by
      rw [hMθ, Real.sin_nat_mul_pi]
    obtain ⟨Hcyl, hHcyl⟩ := cylChart_hasDeriv2_exists qk
    have hdet_cyl : Matrix.det (Jcyl qk) ≠ 0 := by
      rw [det_Jcyl]; simp [qk]
    -- Explicit derivatives of `G q = H_ABK (cylChart q)`!
    let G : (Fin 3 → ℝ) → ℝ := fun q => H_ABK (cylChart q)
    have hG_g0 : ∀ q : Fin 3 → ℝ, grad3D G q 0 = -(q 0) + (q 0) ^ (M - 1) * Real.cos ((M : ℝ) * q 1) := by
      intro q; unfold grad3D
      have hfn : (fun r => G (Function.update q 0 r)) =
          (fun r => -(1 / 2 : ℝ) * r ^ 2 + (q 2) ^ 2 + ((1 / (M : ℝ)) * Real.cos ((M : ℝ) * q 1)) * r ^ M) := by
        ext r; simp only [G, hG_eq, Function.update_self,
          Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
          Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]; ring
      rw [hfn]
      have hd := (((hasDerivAt_pow 2 (q 0)).const_mul (-(1 / 2 : ℝ))).add_const ((q 2) ^ 2)).fun_add
        ((hasDerivAt_pow M (q 0)).const_mul ((1 / (M : ℝ)) * Real.cos ((M : ℝ) * q 1)))
      rw [hd.deriv]; field_simp [hM_ne]; ring
    have hG_g1 : ∀ q : Fin 3 → ℝ, grad3D G q 1 = -((q 0) ^ M * Real.sin ((M : ℝ) * q 1)) := by
      intro q; unfold grad3D
      have hfn : (fun t => G (Function.update q 1 t)) =
          (fun t => (-(1 / 2 : ℝ) * (q 0) ^ 2 + (q 2) ^ 2) + ((1 / (M : ℝ)) * (q 0) ^ M) * Real.cos ((M : ℝ) * t)) := by
        ext t; simp only [G, hG_eq, Function.update_self,
          Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
          Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
      rw [hfn]
      have hd := ((((hasDerivAt_id' (q 1)).const_mul (M : ℝ)).cos).const_mul
        ((1 / (M : ℝ)) * (q 0) ^ M)).const_add (-(1 / 2 : ℝ) * (q 0) ^ 2 + (q 2) ^ 2)
      rw [hd.deriv]; field_simp [hM_ne]
    have hG_g2 : ∀ q : Fin 3 → ℝ, grad3D G q 2 = 2 * q 2 := by
      intro q; unfold grad3D
      have hfn : (fun z => G (Function.update q 2 z)) =
          (fun z => (-(1 / 2 : ℝ) * (q 0) ^ 2 + (1 / (M : ℝ)) * (q 0) ^ M * Real.cos ((M : ℝ) * q 1)) + z ^ 2) := by
        ext z; simp only [G, hG_eq, Function.update_self,
          Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
          Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]; ring
      rw [hfn]
      have hd := (hasDerivAt_pow 2 (q 2)).const_add
        (-(1 / 2 : ℝ) * (q 0) ^ 2 + (1 / (M : ℝ)) * (q 0) ^ M * Real.cos ((M : ℝ) * q 1))
      rw [hd.deriv]; ring
    have hgrad0 : ∀ i : Fin 3, grad3D G qk i = 0 := by
      intro i
      match i with
      | 0 => rw [hG_g0]; simp [qk, hcos_k]
      | 1 => rw [hG_g1]; simp [qk, hsin_k]
      | 2 => rw [hG_g2]; simp [qk]
    have hhess_diag : hess3D G qk = Matrix.diagonal ![(M : ℝ) - 2, -(M : ℝ), 2] := by
      ext i l
      unfold hess3D; simp only [Matrix.of_apply]
      match i, l with
      | 0, 0 =>
        simp_rw [hG_g0]
        have hfn : (fun r => -(Function.update qk 0 r 0) + (Function.update qk 0 r 0) ^ (M - 1) *
            Real.cos ((M : ℝ) * Function.update qk 0 r 1)) = (fun r => -r + r ^ (M - 1)) := by
          ext r; simp [qk, Function.update, hcos_k]
        rw [hfn]; simp only [qk, Matrix.cons_val_zero, Matrix.head_cons, Matrix.diagonal_apply_eq]
        exact (abk_hyperbola_nondegenerate M hM).2.2.1
      | 0, 1 =>
        simp_rw [hG_g0]
        have hfn : (fun t => -(Function.update qk 1 t 0) + (Function.update qk 1 t 0) ^ (M - 1) *
            Real.cos ((M : ℝ) * Function.update qk 1 t 1)) = (fun t => -1 + Real.cos ((M : ℝ) * t)) := by
          ext t; simp [qk, Function.update]
        rw [hfn]
        have hd : HasDerivAt (fun t => -1 + Real.cos ((M : ℝ) * t)) (-(Real.sin ((M : ℝ) * θk) * (M : ℝ))) θk := by
          have h1 := ((hasDerivAt_id' θk).const_mul (M : ℝ)).cos.const_add (-1 : ℝ)
          exact h1.congr_deriv (by ring)
        have h1 : qk 1 = θk := rfl
        have hne01 : (0 : Fin 3) ≠ 1 := by decide
        rw [h1, hd.deriv, hsin_k, Matrix.diagonal_apply_ne _ hne01]; ring
      | 0, 2 =>
        simp_rw [hG_g0]
        have hfn : (fun z => -(Function.update qk 2 z 0) + (Function.update qk 2 z 0) ^ (M - 1) *
            Real.cos ((M : ℝ) * Function.update qk 2 z 1)) = (fun _ => 0) := by
          ext z; simp [qk, Function.update, hcos_k]
        rw [hfn, deriv_const]; simp
      | 1, 0 =>
        simp_rw [hG_g1]
        have hfn : (fun r => -((Function.update qk 0 r 0) ^ M * Real.sin ((M : ℝ) * Function.update qk 0 r 1))) =
            (fun _ => 0) := by ext r; simp [qk, Function.update, hsin_k]
        rw [hfn, deriv_const]; simp
      | 1, 1 =>
        simp_rw [hG_g1]
        have hfn : (fun t => -((Function.update qk 1 t 0) ^ M * Real.sin ((M : ℝ) * Function.update qk 1 t 1))) =
            (fun t => -Real.sin ((M : ℝ) * t)) := by ext t; simp [qk, Function.update]
        rw [hfn]
        have hd : HasDerivAt (fun t => -Real.sin ((M : ℝ) * t)) (-(Real.cos ((M : ℝ) * θk) * (M : ℝ))) θk := by
          have h1 := (((hasDerivAt_id' θk).const_mul (M : ℝ)).sin).fun_neg
          exact h1.congr_deriv (by ring)
        have h1 : qk 1 = θk := rfl
        rw [h1, hd.deriv, hcos_k, Matrix.diagonal_apply_eq]; simp
      | 1, 2 =>
        simp_rw [hG_g1]
        have hfn : (fun z => -((Function.update qk 2 z 0) ^ M * Real.sin ((M : ℝ) * Function.update qk 2 z 1))) =
            (fun _ => 0) := by ext z; simp [qk, Function.update, hsin_k]
        rw [hfn, deriv_const]; simp
      | 2, 0 =>
        simp_rw [hG_g2]
        have hfn : (fun r => 2 * Function.update qk 0 r 2) = (fun _ => 0) := by ext r; simp [qk, Function.update]
        rw [hfn, deriv_const]; simp
      | 2, 1 =>
        simp_rw [hG_g2]
        have hfn : (fun t => 2 * Function.update qk 1 t 2) = (fun _ => 0) := by ext t; simp [qk, Function.update]
        rw [hfn, deriv_const]; simp
      | 2, 2 =>
        simp_rw [hG_g2]
        have hfn : (fun z => 2 * Function.update qk 2 z 2) = (fun z => 2 * z) := by ext z; simp [qk, Function.update]
        rw [hfn]; simp only [qk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.diagonal_apply_eq]
        exact (abk_hyperbola_nondegenerate M hM).2.2.2.1
    have hdetG : Matrix.det (hess3D G qk) ≠ 0 := by
      rw [hhess_diag, Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hM2 : (M : ℝ) - 2 ≠ 0 := by
        have hM3' : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      exact mul_ne_zero (mul_ne_zero hM2 (neg_ne_zero.mpr hM_ne)) (by norm_num)
    exact nondeg_of_smooth_chart hH_sm isOpen_univ (Set.mem_univ qk) (fun q _ m i => cylChart_hasDeriv1 q m i) hHcyl hdet_cyl hgrad0 hdetG
  exact ⟨hu_inj, fun k => (hall k).1, fun k => (hall k).2⟩

/-! ## Section 5: Parameterized 3-Shell + ABK Harmonic Potential & All Five Families -/

/-- Parameterized even zonal coefficient vector `cParam M ε₀ R₂ : Fin ((M + 1) / 2) → ℝ`
    for odd `M ≥ 3` (`K = (M - 1) / 2`, `P = K + 1`):
    - `m < K`: `chebCoeff K m * ε₀^(M - 1 - 2*(m + 1))` (with `m = K - 1` equal to `-1`),
    - `m = K`: `1 / R₂ > 0`. -/
noncomputable def cParam (M : ℕ) (ε₀ R₂ : ℝ) : Fin ((M + 1) / 2) → ℝ :=
  fun m =>
    if h : m.val < (M - 1) / 2 then
      chebCoeff ((M - 1) / 2) ⟨m.val, h⟩ * ε₀ ^ (M - 1 - 2 * (m.val + 1))
    else
      1 / R₂

/-- Helper: any homogeneous degree-`d` polynomial (`d ≥ 3`) has zero gradient and zero Hessian at `0`. -/
private lemma grad_hess_zero_of_homog_ge_three {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f)
    {d : ℕ} (hd : 3 ≤ d) (hhom : ∀ (r : ℝ) (x : Fin 3 → ℝ), f (r • x) = r ^ d * f x) :
    (∀ i : Fin 3, grad3D f 0 i = 0) ∧ (∀ i k : Fin 3, hess3D f 0 i k = 0) := by
  have hg_hom : ∀ (r : ℝ) (x : Fin 3 → ℝ) (i : Fin 3), grad3D f (r • x) i = r ^ (d - 1) * grad3D f x i := by
    intro r x i
    by_cases hr : r = 0
    · subst hr
      rw [zero_smul, zero_pow (by omega), zero_mul]
      unfold grad3D
      have hfn : (fun s => f (Function.update 0 i s)) = (fun s => s ^ d * f (Function.update 0 i 1)) := by
        ext s
        have hup : Function.update (0 : Fin 3 → ℝ) i s = s • Function.update (0 : Fin 3 → ℝ) i 1 := by
          ext j; by_cases hj : j = i <;> simp [Function.update, hj]
        rw [hup, hhom]
      have h0i : (0 : Fin 3 → ℝ) i = 0 := rfl
      rw [hfn, h0i, ((hasDerivAt_pow d (0 : ℝ)).mul_const _).deriv, zero_pow (by omega)]
      ring
    · have h1 : HasDerivAt (fun s => f (r • Function.update x i s)) (r * grad3D f (r • x) i) (x i) := by
        have hfn : (fun s => f (r • Function.update x i s)) =
            (fun s => f (Function.update (r • x) i (r * s))) := by
          ext s; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
        rw [hfn]
        have hcomp := (hf.hasDeriv1 (r • x) i).comp (x i) ((hasDerivAt_id (x i)).const_mul r)
        simpa [Function.comp_def, mul_comm] using hcomp
      have h2 : HasDerivAt (fun s => r ^ d * f (Function.update x i s)) (r ^ d * grad3D f x i) (x i) :=
        (hf.hasDeriv1 x i).const_mul (r ^ d)
      have heq : (fun s => f (r • Function.update x i s)) = (fun s => r ^ d * f (Function.update x i s)) := by
        ext s; exact hhom r _
      rw [heq] at h1
      have hdv := h1.unique h2
      have hpow : r ^ d = r * r ^ (d - 1) := by rw [← pow_succ']; congr 1; omega
      rw [hpow, mul_assoc] at hdv
      exact mul_left_cancel₀ hr hdv
  have hg0 : ∀ i : Fin 3, grad3D f 0 i = 0 := by
    intro i
    have h := hg_hom 0 0 i
    simpa [zero_pow (by omega : d - 1 ≠ 0)] using h
  have hh0 : ∀ i k : Fin 3, hess3D f 0 i k = 0 := by
    intro i k
    unfold hess3D; simp only [Matrix.of_apply]
    have hfn : (fun s => grad3D f (Function.update 0 k s) i) =
        (fun s => s ^ (d - 1) * grad3D f (Function.update 0 k 1) i) := by
      ext s
      have hup : Function.update (0 : Fin 3 → ℝ) k s = s • Function.update (0 : Fin 3 → ℝ) k 1 := by
        ext j; by_cases hj : j = k <;> simp [Function.update, hj]
      rw [hup, hg_hom]
    rw [hfn]
    have h0k : (0 : Fin 3 → ℝ) k = 0 := rfl
    rw [h0k, ((hasDerivAt_pow (d - 1) (0 : ℝ)).mul_const _).deriv, zero_pow (by omega)]
    ring
  exact ⟨hg0, hh0⟩

/-- Helper: `sectoralH M` is homogeneous of degree `M`. -/
private lemma sectoralH_homog (M : ℕ) (r : ℝ) (x : Fin 3 → ℝ) :
    sectoralH M ((r • x) 0) ((r • x) 1) ((r • x) 2) = r ^ M * sectoralH M (x 0) (x 1) (x 2) := by
  unfold sectoralH
  simp only [Pi.smul_apply, smul_eq_mul]
  have h : ((r * x 0 : ℝ) : ℂ) + Complex.I * ((r * x 1 : ℝ) : ℂ) =
      (r : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) := by push_cast; ring
  rw [h, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Family A (Origin, `1` equilibrium at `x = 0`):**
    For every odd `M ≥ 3`, `ε₀ > 0`, `R₂ > 0`, `x = 0` is a strictly nondegenerate
    critical point of `targetHarmonic M (cParam M ε₀ R₂)`! -/
theorem family_origin_nondeg (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) {ε₀ R₂ : ℝ} (hε₀ : 0 < ε₀) :
    let H := targetHarmonic M (cParam M ε₀ R₂)
    (∀ i : Fin 3, grad3D H 0 i = 0) ∧ Matrix.det (hess3D H 0) ≠ 0 := by
  dsimp only
  let P := (M + 1) / 2
  let K := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have hP : 1 ≤ P := by rcases hodd with ⟨t, rfl⟩; dsimp only [P]; omega
  let c := cParam M ε₀ R₂
  let H := targetHarmonic M c
  -- Explicit formula for `solidZonal 2 e3 x = x 2 ^ 2 - (1/2) * (x 0 ^ 2 + x 1 ^ 2)`!
  have hsz2 : ∀ x : Fin 3 → ℝ, solidZonal 2 e3 x = x 2 ^ 2 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
    intro x
    obtain ⟨a, ha0, ha1, hrep⟩ := solidZonal_e3_cyl_coeffs 1 (le_refl 1)
    rw [hrep x, Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1]
    norm_num; ring
  have hsz2_g : ∀ x : Fin 3 → ℝ, ∀ i : Fin 3,
      grad3D (fun w => solidZonal 2 e3 w) x i = if i = 2 then 2 * x 2 else -x i := by
    intro x i; unfold grad3D
    simp_rw [hsz2]
    match i with
    | 0 =>
      have hfn : (fun s => Function.update x 0 s 2 ^ 2 - (1 / 2 : ℝ) * (Function.update x 0 s 0 ^ 2 + Function.update x 0 s 1 ^ 2)) =
          (fun s => (x 2 ^ 2 - (1 / 2 : ℝ) * x 1 ^ 2) + (-(1 / 2 : ℝ)) * s ^ 2) := by
        ext s; simp [Function.update]; ring
      rw [hfn]; rw [(((hasDerivAt_pow 2 (x 0)).const_mul _).const_add _).deriv]; simp
    | 1 =>
      have hfn : (fun s => Function.update x 1 s 2 ^ 2 - (1 / 2 : ℝ) * (Function.update x 1 s 0 ^ 2 + Function.update x 1 s 1 ^ 2)) =
          (fun s => (x 2 ^ 2 - (1 / 2 : ℝ) * x 0 ^ 2) + (-(1 / 2 : ℝ)) * s ^ 2) := by
        ext s; simp [Function.update]; ring
      rw [hfn]; rw [(((hasDerivAt_pow 2 (x 1)).const_mul _).const_add _).deriv]; simp
    | 2 =>
      have hfn : (fun s => Function.update x 2 s 2 ^ 2 - (1 / 2 : ℝ) * (Function.update x 2 s 0 ^ 2 + Function.update x 2 s 1 ^ 2)) =
          (fun s => s ^ 2 - (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2)) := by
        ext s; simp [Function.update]
      rw [hfn]; rw [((hasDerivAt_pow 2 (x 2)).sub_const _).deriv]; simp
  have hsz2_h : hess3D (fun w => solidZonal 2 e3 w) 0 = Matrix.diagonal ![-1, -1, 2] := by
    ext i k; unfold hess3D; simp only [Matrix.of_apply]
    simp_rw [hsz2_g]
    match i, k with
    | 0, 0 =>
      have hfn : (fun s => -Function.update (0 : Fin 3 → ℝ) 0 s 0) = (fun s => -s) := by ext s; simp [Function.update]
      simp [hfn, (hasDerivAt_id (0 : ℝ)).fun_neg.deriv]
    | 0, 1 =>
      have hfn : (fun s => -Function.update (0 : Fin 3 → ℝ) 1 s 0) = (fun _ => 0) := by ext s; simp [Function.update]
      simp [hfn, deriv_const]
    | 0, 2 =>
      have hfn : (fun s => -Function.update (0 : Fin 3 → ℝ) 2 s 0) = (fun _ => 0) := by ext s; simp [Function.update]
      simp [hfn, deriv_const]
    | 1, 0 =>
      have hfn : (fun s => -Function.update (0 : Fin 3 → ℝ) 0 s 1) = (fun _ => 0) := by ext s; simp [Function.update]
      simp [hfn, deriv_const]
    | 1, 1 =>
      have hfn : (fun s => -Function.update (0 : Fin 3 → ℝ) 1 s 1) = (fun s => -s) := by ext s; simp [Function.update]
      simp [hfn, (hasDerivAt_id (0 : ℝ)).fun_neg.deriv]
    | 1, 2 =>
      have hfn : (fun s => -Function.update (0 : Fin 3 → ℝ) 2 s 1) = (fun _ => 0) := by ext s; simp [Function.update]
      simp [hfn, deriv_const]
    | 2, 0 =>
      have hfn : (fun s => 2 * Function.update (0 : Fin 3 → ℝ) 0 s 2) = (fun _ => 0) := by ext s; simp [Function.update]
      simp [hfn, deriv_const]
    | 2, 1 =>
      have hfn : (fun s => 2 * Function.update (0 : Fin 3 → ℝ) 1 s 2) = (fun _ => 0) := by ext s; simp [Function.update]
      simp [hfn, deriv_const]
    | 2, 2 =>
      have hfn : (fun s => 2 * Function.update (0 : Fin 3 → ℝ) 2 s 2) = (fun s => 2 * s) := by ext s; simp [Function.update]
      simp [hfn, ((hasDerivAt_id (0 : ℝ)).const_mul 2).deriv]
  -- Split `H` into `c 0 * solidZonal 2 e3` + higher-degree terms (all degree `≥ 3`, zero grad & hess at `0`!)
  have hH_g : ∀ x : Fin 3 → ℝ, ∀ i : Fin 3,
      grad3D H x i = (∑ m : Fin P, c m * grad3D (fun w => solidZonal (2 * (m.val + 1)) e3 w) x i) +
        grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) x i := by
    intro x i
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (m : Fin P) _ =>
      ((isSmoothC2_solidZonal (2 * (m.val + 1)) e3).hasDeriv1 x i).const_mul (c m))
    have hd2 := (isSmoothC2_sectoralH M).hasDeriv1 x i
    exact (hd1.add hd2).deriv
  have hH_h : ∀ i k : Fin 3,
      hess3D H 0 i k = (∑ m : Fin P, c m * hess3D (fun w => solidZonal (2 * (m.val + 1)) e3 w) 0 i k) +
        hess3D (fun w => sectoralH M (w 0) (w 1) (w 2)) 0 i k := by
    intro i k
    unfold hess3D; simp only [Matrix.of_apply]
    simp_rw [hH_g]
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (m : Fin P) _ =>
      ((isSmoothC2_solidZonal (2 * (m.val + 1)) e3).hasDeriv2 0 i k).const_mul (c m))
    have hd2 := (isSmoothC2_sectoralH M).hasDeriv2 0 i k
    exact (hd1.add hd2).deriv
  have hsec0 := grad_hess_zero_of_homog_ge_three (isSmoothC2_sectoralH M) hM (sectoralH_homog M)
  have hhi0 : ∀ m : Fin P, m.val ≠ 0 →
      (∀ i : Fin 3, grad3D (fun w => solidZonal (2 * (m.val + 1)) e3 w) 0 i = 0) ∧
      (∀ i k : Fin 3, hess3D (fun w => solidZonal (2 * (m.val + 1)) e3 w) 0 i k = 0) := by
    intro m hm
    exact grad_hess_zero_of_homog_ge_three (isSmoothC2_solidZonal _ e3) (by omega)
      (fun r x => solidZonal_homog_x _ e3 x r)
  let h0_fin : Fin P := ⟨0, by omega⟩
  refine ⟨?_, ?_⟩
  · intro i
    rw [hH_g 0 i, hsec0.1 i, add_zero]
    rw [Finset.sum_eq_single h0_fin]
    · rw [show 2 * (h0_fin.val + 1) = 2 by rfl, hsz2_g 0 i]; split_ifs <;> simp
    · intro m _ hm
      have hne : m.val ≠ 0 := fun h => hm (Fin.ext h)
      rw [(hhi0 m hne).1 i, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ h0_fin) hnot
  · have hmat : hess3D H 0 = c h0_fin • Matrix.diagonal ![-1, -1, 2] := by
      ext i k
      rw [hH_h i k, hsec0.2 i k, add_zero]
      rw [Finset.sum_eq_single h0_fin]
      · rw [show 2 * (h0_fin.val + 1) = 2 by rfl]
        have h := congrFun (congrFun hsz2_h i) k
        simpa [Matrix.smul_apply] using congrArg (c h0_fin * ·) h
      · intro m _ hm
        have hne : m.val ≠ 0 := fun h => hm (Fin.ext h)
        rw [(hhi0 m hne).2 i k, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ h0_fin) hnot
    rw [hmat, Matrix.det_smul, Matrix.det_diagonal, Fin.prod_univ_three, Fintype.card_fin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hc0_ne : c h0_fin ≠ 0 := by
      dsimp only [c, cParam, h0_fin]
      have hlt : 0 < (M - 1) / 2 := by omega
      simp only [hlt, ↓reduceDIte]
      exact mul_ne_zero (chebCoeff_zero_ne ((M - 1) / 2) hK) (pow_ne_zero _ (ne_of_gt hε₀))
    exact mul_ne_zero (pow_ne_zero 3 hc0_ne) (by norm_num)

set_option maxHeartbeats 1200000 in
/-- **Family B (Shell 0, `M * (M - 3)` equilibria at `0 < ‖x‖ < ε₀`):**
    There exists `ε_max > 0` such that for ALL `0 < ε₀ ≤ ε_max` and ALL `R₂ ≥ 1`,
    `targetHarmonic M (cParam M ε₀ R₂)` has `M * (M - 3)` pairwise distinct strictly
    nondegenerate critical points in `{x | 0 < √(sqNorm3 x) < ε₀}`! -/
theorem family_shell0_nondeg (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ (ε₀ R₂ : ℝ), 0 < ε₀ → ε₀ ≤ ε_max → 1 ≤ R₂ →
        let H := targetHarmonic M (cParam M ε₀ R₂)
        ∃ p : Fin (M * (M - 3)) → Fin 3 → ℝ,
          Function.Injective p ∧
          (∀ idx, 0 < Real.sqrt (sqNorm3 (p idx)) ∧ Real.sqrt (sqNorm3 (p idx)) < ε₀) ∧
          (∀ idx, ∀ i : Fin 3, grad3D H (p idx) i = 0) ∧
          (∀ idx, Matrix.det (hess3D H (p idx)) ≠ 0) := by
  let K : ℕ := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have h2K : 2 * K = M - 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have hcard_eq : M * (M - 3) = (2 * M) * (K - 1) := by
    rcases hodd with ⟨t, rfl⟩; dsimp only [K]
    have h1 : (2 * t + 1 - 1) / 2 = t := by omega
    have h2 : 2 * t + 1 - 3 = 2 * (t - 1) := by omega
    rw [h1, h2]; ring
  -- Trivial case `M = 3` (`K = 1`): `M * (M - 3) = 0`!
  by_cases hM3 : M = 3
  · subst hM3
    refine ⟨1, zero_lt_one, fun ε₀ R₂ _ _ _ => ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0, fun a => a.elim0⟩⟩
  have hK2 : 2 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  -- For `K ≥ 2`, `K - 1 ≥ 1`: grab the `K - 1` Chebyshev critical radii `r_j ∈ (0, 1)`!
  obtain ⟨hr_inj, hr_Ioo, hr_d1, hr_d2⟩ := shell0_chebyshev_critical_circles K hK
  let r : Fin (K - 1) → ℝ := fun j => Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((2 * K : ℕ) : ℝ))
  let T2K : ℝ[X] := Polynomial.Chebyshev.T ℝ (2 * K : ℤ)
  -- `T2K.eval x = cos(2K arccos x)` for all `x ∈ [-1, 1]`!
  have hT_eq_cos : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      T2K.eval x = Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x) := by
    intro x hx
    have hc := Polynomial.Chebyshev.T_real_cos (n := (2 * K : ℤ)) (θ := Real.arccos x)
    rw [Real.cos_arccos hx.1 hx.2] at hc
    simpa [T2K] using hc
  -- Therefore at every `r j`, `T2K' (r j) = 0` and `T2K'' (r j) ≠ 0`!
  have hT_d1 : ∀ j : Fin (K - 1), (Polynomial.derivative T2K).eval (r j) = 0 := by
    intro j
    have hmem : r j ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(hr_Ioo j).1], (hr_Ioo j).2⟩
    have hev : (fun x => T2K.eval x) =ᶠ[nhds (r j)] (fun x => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hmem] with x hx
      exact hT_eq_cos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    rw [← Polynomial.deriv, Filter.EventuallyEq.deriv_eq hev]
    exact hr_d1 j
  have hT_d2 : ∀ j : Fin (K - 1), (Polynomial.derivative (Polynomial.derivative T2K)).eval (r j) ≠ 0 := by
    intro j
    have hmem : r j ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(hr_Ioo j).1], (hr_Ioo j).2⟩
    have hev : (fun y => (Polynomial.derivative T2K).eval y) =ᶠ[nhds (r j)]
        (fun y => deriv (fun x => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x)) y) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hmem] with y hy
      have hev2 : (fun x => T2K.eval x) =ᶠ[nhds y] (fun x => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x)) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with x hx
        exact hT_eq_cos x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      rw [← Polynomial.deriv, Filter.EventuallyEq.deriv_eq hev2]
    rw [← Polynomial.deriv, Filter.EventuallyEq.deriv_eq hev]
    exact hr_d2 j
  -- For each `j`, pick a tiny interval `[r j - δ j, r j + δ j] ⊂ (0, 1)` strictly disjoint from all other `r j'`,
  -- on which `|chebScale K * T2K''(x)| ≥ m_j > 0` and `chebScale K * T2K'(r j ± δ j)` have opposite signs!
  let cS := chebScale K
  have hcS_ne : cS ≠ 0 := chebScale_ne_zero K hK
  have hint_ex : ∀ j : Fin (K - 1), ∃ (δ m : ℝ), 0 < δ ∧ 0 < m ∧
      0 < r j - δ ∧ r j + δ < 1 ∧
      (∀ j' : Fin (K - 1), j' ≠ j → δ < |r j - r j'| / 2) ∧
      (∀ x ∈ Set.Icc (r j - δ) (r j + δ), m ≤ |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x|) ∧
      ((cS * (Polynomial.derivative T2K).eval (r j - δ) ≤ -m * δ ∧
        m * δ ≤ cS * (Polynomial.derivative T2K).eval (r j + δ)) ∨
       (m * δ ≤ cS * (Polynomial.derivative T2K).eval (r j - δ) ∧
        cS * (Polynomial.derivative T2K).eval (r j + δ) ≤ -m * δ)) := by
    intro j
    let s2 : ℝ := cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval (r j)
    have hs2_ne : s2 ≠ 0 := mul_ne_zero hcS_ne (hT_d2 j)
    let m : ℝ := |s2| / 2
    have hm_pos : 0 < m := half_pos (abs_pos.mpr hs2_ne)
    -- Continuity of `x ↦ cS * T2K''(x)` at `r j`
    have hcont2 : ContinuousAt (fun x => cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x) (r j) :=
      continuousAt_const.mul (Polynomial.derivative (Polynomial.derivative T2K)).continuous.continuousAt
    have hev2 : ∀ᶠ x in nhds (r j), |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x - s2| < m := by
      have h0 : |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval (r j) - s2| < m := by
        dsimp only [s2]; simp [hm_pos]
      exact ((hcont2.sub continuousAt_const).abs).eventually (Iio_mem_nhds h0)
    rw [Metric.eventually_nhds_iff] at hev2
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := hev2
    -- Minimum separation from other `r j'` and from `{0, 1}`:
    let sep_other : ℝ :=
      if h : (Finset.univ.erase j).Nonempty then
        Finset.inf' (Finset.univ.erase j) h (fun j' => |r j - r j'| / 3)
      else 1
    have hsep_pos : 0 < sep_other := by
      dsimp only [sep_other]
      split_ifs with h
      · rw [Finset.lt_inf'_iff]; intro j' hj'
        have hne : j' ≠ j := (Finset.mem_erase.mp hj').1
        exact div_pos (abs_pos.mpr (sub_ne_zero.mpr (fun heq => hne (hr_inj heq.symm)))) (by norm_num)
      · norm_num
    let δ : ℝ := min (min (δ1 / 2) sep_other) (min (r j / 2) ((1 - r j) / 2))
    have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hδ1_pos) hsep_pos)
      (lt_min (half_pos (hr_Ioo j).1) (half_pos (by linarith [(hr_Ioo j).2])))
    have hδ_lt_δ1 : δ < δ1 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (half_lt_self hδ1_pos)
    have hlo_pos : 0 < r j - δ := by
      have h1 : δ ≤ r j / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith [(hr_Ioo j).1]
    have hhi_lt1 : r j + δ < 1 := by
      have h1 : δ ≤ (1 - r j) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
      linarith [(hr_Ioo j).2]
    have hdisj : ∀ j' : Fin (K - 1), j' ≠ j → δ < |r j - r j'| / 2 := by
      intro j' hj'
      have hmem : j' ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hj', Finset.mem_univ j'⟩
      have hne : (Finset.univ.erase j).Nonempty := ⟨j', hmem⟩
      have h1 : δ ≤ sep_other := le_trans (min_le_left _ _) (min_le_right _ _)
      have h2 : sep_other ≤ |r j - r j'| / 3 := by
        dsimp only [sep_other]; simp only [hne, ↓reduceDIte]
        exact Finset.inf'_le (fun a => |r j - r a| / 3) hmem
      have hpos_d : 0 < |r j - r j'| := abs_pos.mpr (sub_ne_zero.mpr (fun heq => hj' (hr_inj heq.symm)))
      linarith
    have hclose : ∀ x ∈ Set.Icc (r j - δ) (r j + δ),
        |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x - s2| ≤ m := by
      intro x hx
      have hdist : dist x (r j) < δ1 := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]
      exact le_of_lt (hδ1 hdist)
    have hge_m : ∀ x ∈ Set.Icc (r j - δ) (r j + δ),
        m ≤ |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x| := by
      intro x hx
      have hc := hclose x hx
      have hrev : |s2| - |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x| ≤
          |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x - s2| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      dsimp only [m] at hc ⊢; linarith
    -- MVT on `[r j - δ, r j]` and `[r j, r j + δ]` for `g(x) = cS * T2K'(x)` (which vanishes at `r j`!):
    have hmvt_sgn : ∀ (a b : ℝ) (hab : a < b), Set.Icc a b ⊆ Set.Icc (r j - δ) (r j + δ) →
        ∃ ξ ∈ Set.Ioo a b,
          cS * (Polynomial.derivative T2K).eval b - cS * (Polynomial.derivative T2K).eval a =
            (cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval ξ) * (b - a) := by
      intro a b hab _
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => cS * (Polynomial.derivative T2K).eval x)
        (fun x => cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x) hab
        (fun x _ => (continuousAt_const.mul (Polynomial.derivative T2K).continuous.continuousAt).continuousWithinAt)
        (fun x _ => ((Polynomial.derivative T2K).hasDerivAt x).const_mul cS)
      refine ⟨ξ, hξ, ?_⟩
      have hne : b - a ≠ 0 := by linarith
      rw [eq_div_iff hne] at hslope; exact hslope.symm
    obtain ⟨ξ1, hξ1, hsl1⟩ := hmvt_sgn (r j - δ) (r j) (by linarith) (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
    obtain ⟨ξ2, hξ2, hsl2⟩ := hmvt_sgn (r j) (r j + δ) (by linarith) (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
    rw [hT_d1 j, mul_zero] at hsl1 hsl2
    have hξ1_mem : ξ1 ∈ Set.Icc (r j - δ) (r j + δ) := ⟨le_of_lt hξ1.1, by linarith [hξ1.2]⟩
    have hξ2_mem : ξ2 ∈ Set.Icc (r j - δ) (r j + δ) := ⟨by linarith [hξ2.1], le_of_lt hξ2.2⟩
    refine ⟨δ, m, hδ_pos, hm_pos, hlo_pos, hhi_lt1, hdisj, hge_m, ?_⟩
    rcases lt_or_gt_of_ne hs2_ne with hneg | hpos
    · right
      have hm_eq : m = -s2 / 2 := by dsimp only [m]; rw [abs_of_neg hneg]
      have h1 : cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval ξ1 ≤ -m := by
        have := (abs_le.mp (hclose ξ1 hξ1_mem)).2; linarith
      have h2 : cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval ξ2 ≤ -m := by
        have := (abs_le.mp (hclose ξ2 hξ2_mem)).2; linarith
      constructor
      · nlinarith [hδ_pos]
      · nlinarith [hδ_pos]
    · left
      have hm_eq : m = s2 / 2 := by dsimp only [m]; rw [abs_of_pos hpos]
      have h1 : m ≤ cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval ξ1 := by
        have := (abs_le.mp (hclose ξ1 hξ1_mem)).1; linarith
      have h2 : m ≤ cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval ξ2 := by
        have := (abs_le.mp (hclose ξ2 hξ2_mem)).1; linarith
      constructor
      · nlinarith [hδ_pos]
      · nlinarith [hδ_pos]
  choose δ m hδ_pos hm_pos hlo_pos hhi_lt1 hdisj hge_m hsigns using hint_ex
  -- Global smallness bound `ε_max > 0` across all `j : Fin (K - 1)`:
  have hne_K : (Finset.univ : Finset (Fin (K - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m_min : ℝ := Finset.inf' Finset.univ hne_K m
  let δ_min : ℝ := Finset.inf' Finset.univ hne_K δ
  have hm_min_pos : 0 < m_min := by rw [Finset.lt_inf'_iff]; intro j _; exact hm_pos j
  have hδ_min_pos : 0 < δ_min := by rw [Finset.lt_inf'_iff]; intro j _; exact hδ_pos j
  -- Perturbation constants for `ε₀ * r^M * cos(M θ)` and `(ε₀^2 / R₂) * P_{2K+2}(0) * r^{2K+2}` on `r ∈ (0, 1)`:
  let B_pert : ℝ := (M : ℝ) ^ 2 + (2 * (K : ℝ) + 2) ^ 2 * |(legendrePoly (2 * (K + 1))).eval 0| + 1
  have hB_pos : 0 < B_pert := by dsimp only [B_pert]; positivity
  let ε_max : ℝ := min (min 1 (m_min * δ_min / (4 * B_pert))) (m_min / (4 * B_pert))
  have hεmax_pos : 0 < ε_max := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨ε_max, hεmax_pos, fun ε₀ R₂ hε₀ hε₀_le hR₂ => ?_⟩
  have hε₀_le1 : ε₀ ≤ 1 := le_trans hε₀_le (le_trans (min_le_left _ _) (min_le_left _ _))
  -- Work with rescaled harmonic polynomial `H0 u := H(ε₀ • u) / ε₀^(2K)`:
  let H := targetHarmonic M (cParam M ε₀ R₂)
  let Z_in : (Fin 3 → ℝ) → ℝ := fun u =>
    ∑ k : Fin K, chebCoeff K k * solidZonal (2 * (k.val + 1)) e3 u
  let H0 : (Fin 3 → ℝ) → ℝ := fun u =>
    Z_in u + ε₀ * sectoralH M (u 0) (u 1) (u 2) + (ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 u
  have hH0_eq : ∀ u : Fin 3 → ℝ, H (ε₀ • u) = ε₀ ^ (2 * K) * H0 u := by
    intro u
    dsimp only [H, targetHarmonic, H0, Z_in]
    rw [sectoralH_homog, mul_add, mul_add]
    have hP_eq : (M + 1) / 2 = K + 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
    -- Split `∑ m : Fin ((M + 1) / 2)` into `m < K` and `m = K`:
    have hsum_split : (∑ m : Fin ((M + 1) / 2), cParam M ε₀ R₂ m * solidZonal (2 * (m.val + 1)) e3 (ε₀ • u)) =
        ε₀ ^ (2 * K) * (∑ k : Fin K, chebCoeff K k * solidZonal (2 * (k.val + 1)) e3 u) +
        ε₀ ^ (2 * K) * ((ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 u) := by
      have hK_lt : K < (M + 1) / 2 := by omega
      let last : Fin ((M + 1) / 2) := ⟨K, hK_lt⟩
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ last)]
      have hlast : cParam M ε₀ R₂ last * solidZonal (2 * (last.val + 1)) e3 (ε₀ • u) =
          ε₀ ^ (2 * K) * ((ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 u) := by
        dsimp only [cParam, last]
        have hnot : ¬ (K < (M - 1) / 2) := by omega
        simp only [hnot, ↓reduceDIte]
        rw [show 2 * (K + 1) = M + 1 by omega, solidZonal_homog_x]
        have hpow : ε₀ ^ (M + 1) = ε₀ ^ (2 * K) * ε₀ ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      rw [hlast, add_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun m => if h : m.val < K then ⟨m.val, h⟩ else ⟨0, by omega⟩)
        (fun k => ⟨k.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro m _; exact Finset.mem_univ _
      · intro k _; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro heq; have := congrArg Fin.val heq; dsimp only [last] at this; omega
      · intro m hm
        simp only [Finset.mem_erase] at hm
        have hlt : m.val < K := by
          have hne : m.val ≠ K := fun h => hm.1 (Fin.ext h)
          have := m.isLt; omega
        apply Fin.ext; simp [hlt]
      · intro k _; apply Fin.ext; simp [k.isLt]
      · intro m hm
        simp only [Finset.mem_erase] at hm
        have hlt : m.val < K := by
          have hne : m.val ≠ K := fun h => hm.1 (Fin.ext h)
          have := m.isLt; omega
        have hlt' : m.val < (M - 1) / 2 := hlt
        simp only [hlt, hlt', ↓reduceDIte, cParam]
        rw [solidZonal_homog_x]
        have hpow : ε₀ ^ (M - 1 - 2 * (m.val + 1)) * ε₀ ^ (2 * (m.val + 1)) = ε₀ ^ (2 * K) := by
          rw [← pow_add]; congr 1; omega
        have hch : chebCoeff ((M - 1) / 2) ⟨m.val, hlt'⟩ = chebCoeff K ⟨m.val, hlt⟩ := rfl
        rw [hch]
        calc chebCoeff K ⟨m.val, hlt⟩ * ε₀ ^ (M - 1 - 2 * (m.val + 1)) *
              (ε₀ ^ (2 * (m.val + 1)) * solidZonal (2 * (m.val + 1)) e3 u)
            = (ε₀ ^ (M - 1 - 2 * (m.val + 1)) * ε₀ ^ (2 * (m.val + 1))) *
                (chebCoeff K ⟨m.val, hlt⟩ * solidZonal (2 * (m.val + 1)) e3 u) := by ring
          _ = ε₀ ^ (2 * K) * (chebCoeff K ⟨m.val, hlt⟩ * solidZonal (2 * (m.val + 1)) e3 u) := by rw [hpow]
    rw [hsum_split]
    have hpowM : ε₀ ^ M = ε₀ ^ (2 * K) * ε₀ := by rw [← pow_succ]; congr 1; omega
    rw [hpowM]; ring
  have hH0_sm : IsSmoothC2 H0 :=
    isSmoothC2_add
      (isSmoothC2_add
        (isSmoothC2_sum _ _ (fun k _ => isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3)))
        (isSmoothC2_const_mul _ (isSmoothC2_sectoralH M)))
      (isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
  have hH0_harm : ∀ u : Fin 3 → ℝ, laplacian3D H0 u = 0 := by
    intro u
    dsimp only [H0, Z_in]
    have hsmZ : IsSmoothC2 (fun w => ∑ k : Fin K, chebCoeff K k * solidZonal (2 * (k.val + 1)) e3 w) :=
      isSmoothC2_sum _ _ (fun k _ => isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
    rw [laplacian3D_add (isSmoothC2_add hsmZ (isSmoothC2_const_mul _ (isSmoothC2_sectoralH M)))
          (isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3)),
        laplacian3D_add hsmZ (isSmoothC2_const_mul _ (isSmoothC2_sectoralH M)),
        laplacian3D_sum _ _ (fun k _ => isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3)),
        laplacian3D_const_mul _ (isSmoothC2_sectoralH M),
        laplacian3D_const_mul _ (isSmoothC2_solidZonal _ e3), solidZonal_harmonic_x]
    have hsec_lap : laplacian3D (fun w => sectoralH M (w 0) (w 1) (w 2)) u = 0 := by
      unfold laplacian3D; rw [Fin.sum_univ_three]
      have h0 : hess3D (fun w => sectoralH M (w 0) (w 1) (w 2)) u 0 0 =
          deriv (fun t => deriv (fun s => sectoralH M s (u 1) (u 2)) t) (u 0) := by
        unfold hess3D grad3D; simp only [Matrix.of_apply]
        refine congrArg (fun f => deriv f (u 0)) ?_
        ext t
        have hfn : (fun s => sectoralH M (Function.update (Function.update u 0 t) 0 s 0)
            (Function.update (Function.update u 0 t) 0 s 1) (Function.update (Function.update u 0 t) 0 s 2)) =
            (fun s => sectoralH M s (u 1) (u 2)) := by
          ext s; simp only [Function.update_self,
            Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
            Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
        rw [hfn, Function.update_self]
      have h1 : hess3D (fun w => sectoralH M (w 0) (w 1) (w 2)) u 1 1 =
          deriv (fun t => deriv (fun s => sectoralH M (u 0) s (u 2)) t) (u 1) := by
        unfold hess3D grad3D; simp only [Matrix.of_apply]
        refine congrArg (fun f => deriv f (u 1)) ?_
        ext t
        have hfn : (fun s => sectoralH M (Function.update (Function.update u 1 t) 1 s 0)
            (Function.update (Function.update u 1 t) 1 s 1) (Function.update (Function.update u 1 t) 1 s 2)) =
            (fun s => sectoralH M (u 0) s (u 2)) := by
          ext s; simp only [Function.update_self,
            Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
            Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
        rw [hfn, Function.update_self]
      have h2 : hess3D (fun w => sectoralH M (w 0) (w 1) (w 2)) u 2 2 =
          deriv (fun t => deriv (fun s => sectoralH M (u 0) (u 1) s) t) (u 2) := by
        unfold hess3D grad3D; simp only [Matrix.of_apply]
        refine congrArg (fun f => deriv f (u 2)) ?_
        ext t
        have hfn : (fun s => sectoralH M (Function.update (Function.update u 2 t) 2 s 0)
            (Function.update (Function.update u 2 t) 2 s 1) (Function.update (Function.update u 2 t) 2 s 2)) =
            (fun s => sectoralH M (u 0) (u 1) s) := by
          ext s; simp only [Function.update_self,
            Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide),
            Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
        rw [hfn, Function.update_self]
      rw [h0, h1, h2]
      exact sectoralH_harmonic_3d M (u 0) (u 1) (u 2)
    have hZ0 : (∑ k : Fin K, laplacian3D (fun w => chebCoeff K k * solidZonal (2 * (k.val + 1)) e3 w) u) = 0 := by
      apply Finset.sum_eq_zero; intro k _
      rw [laplacian3D_const_mul _ (isSmoothC2_solidZonal _ e3), solidZonal_harmonic_x, mul_zero]
    rw [hZ0, hsec_lap]; ring
  -- Cylindrical representation `G0(r, θ, z) := H0 ![r cos θ, r sin θ, z]`:
  let G0 : (Fin 3 → ℝ) → ℝ := fun q => H0 (cylChart q)
  -- Express `H0` in cylindrical `(r, θ, z)` using `solidZonal_e3_cyl_coeffs`:
  have hcyl_even : ∀ (m : ℕ) (hm : 1 ≤ m), ∃ a : ℕ → ℝ,
      ∀ q : Fin 3 → ℝ, solidZonal (2 * m) e3 (cylChart q) =
        ∑ s ∈ Finset.range (m + 1), a s * (q 0 ^ 2) ^ s * (q 2 ^ 2) ^ (m - s) := by
    intro m hm
    obtain ⟨a, _, _, hrep⟩ := solidZonal_e3_cyl_coeffs m hm
    refine ⟨a, fun q => ?_⟩
    rw [hrep (cylChart q)]
    apply Finset.sum_congr rfl; intro s _
    have hsq : (cylChart q 0) ^ 2 + (cylChart q 1) ^ 2 = (q 0) ^ 2 := by
      dsimp only [cylChart]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (q 0) ^ 2 * Real.cos_sq_add_sin_sq (q 1)
    rw [hsq]; rfl
  -- In particular, `G0 (r, θ, 0)` has an exact closed form:
  have hG0_eq0 : ∀ r θ : ℝ,
      G0 ![r, θ, 0] =
        cS * (T2K.eval r - T2K.coeff 0) +
        ε₀ * r ^ M * Real.cos ((M : ℝ) * θ) +
        (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * r ^ (2 * (K + 1)) := by
    intro r θ
    dsimp only [G0, H0, Z_in, cylChart]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [chebZonal_equator K hK r θ, sectoralH_polar, show M + 1 = 2 * (K + 1) by omega, solidZonal_e3_equator]
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hsq, ← pow_mul]; ring
  -- Radial profile along reflection half-plane `θ_ℓ = ℓ π / M` on `z = 0`:
  -- By IVT on `[r j - δ j, r j + δ j]`, find `r*` with `∂_r G0 ![r*, θ_ℓ, 0] = 0` and `|∂_{rr} G0| ≥ m j / 2`!
  have hroot_ex : ∀ (ℓ : Fin (2 * M)) (j : Fin (K - 1)),
      let θℓ : ℝ := (ℓ.val : ℝ) * Real.pi / (M : ℝ)
      ∃ r_star ∈ Set.Icc (r j - δ j) (r j + δ j),
        grad3D G0 ![r_star, θℓ, 0] 0 = 0 ∧
        m j / 2 ≤ |hess3D G0 ![r_star, θℓ, 0] 0 0| := by
    intro ℓ j
    dsimp only
    let θℓ : ℝ := (ℓ.val : ℝ) * Real.pi / (M : ℝ)
    have hcos_ℓ : Real.cos ((M : ℝ) * θℓ) = (-1 : ℝ) ^ ℓ.val :=
      (reflection_halfplane_azimuthal M (by omega) ℓ 1 zero_lt_one).2.1
    let φ : ℝ → ℝ := fun x => G0 ![x, θℓ, 0]
    let φ1 : ℝ → ℝ := fun x =>
      cS * (Polynomial.derivative T2K).eval x +
      ε₀ * ((-1 : ℝ) ^ ℓ.val) * (M : ℝ) * x ^ (M - 1) +
      (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * x ^ (2 * (K + 1) - 1)
    let φ2 : ℝ → ℝ := fun x =>
      cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x +
      ε₀ * ((-1 : ℝ) ^ ℓ.val) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * x ^ (M - 2) +
      (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) *
        ((2 * (K + 1) - 1 : ℕ) : ℝ) * x ^ (2 * (K + 1) - 2)
    have hφ_d1 : ∀ x : ℝ, grad3D G0 ![x, θℓ, 0] 0 = φ1 x := by
      intro x; unfold grad3D
      have hfn : (fun s => G0 (Function.update ![x, θℓ, 0] 0 s)) =
          (fun s => cS * (T2K.eval s - T2K.coeff 0) +
            (ε₀ * (-1 : ℝ) ^ ℓ.val) * s ^ M +
            ((ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0) * s ^ (2 * (K + 1))) := by
        ext s
        have hup : Function.update (![x, θℓ, 0] : Fin 3 → ℝ) 0 s = ![s, θℓ, 0] := by
          ext i; fin_cases i <;> simp [Function.update]
        rw [hup, hG0_eq0 s θℓ, hcos_ℓ]; ring
      rw [hfn]
      have hd := ((((T2K.hasDerivAt x).sub_const (T2K.coeff 0)).const_mul cS).fun_add
        ((hasDerivAt_pow M x).const_mul (ε₀ * (-1 : ℝ) ^ ℓ.val))).fun_add
        ((hasDerivAt_pow (2 * (K + 1)) x).const_mul
          ((ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0))
      simp only [Matrix.cons_val_zero]
      rw [hd.deriv]; dsimp only [φ1]; ring
    have hφ_d2 : ∀ x : ℝ, hess3D G0 ![x, θℓ, 0] 0 0 = φ2 x := by
      intro x; unfold hess3D; simp only [Matrix.of_apply]
      have hfn : (fun s => grad3D G0 (Function.update ![x, θℓ, 0] 0 s) 0) = φ1 := by
        ext s
        have hup : Function.update (![x, θℓ, 0] : Fin 3 → ℝ) 0 s = ![s, θℓ, 0] := by
          ext i; fin_cases i <;> simp [Function.update]
        rw [hup, hφ_d1 s]
      rw [hfn]
      have hd := ((((Polynomial.derivative T2K).hasDerivAt x).const_mul cS).fun_add
        ((hasDerivAt_pow (M - 1) x).const_mul (ε₀ * (-1 : ℝ) ^ ℓ.val * (M : ℝ)))).fun_add
        ((hasDerivAt_pow (2 * (K + 1) - 1) x).const_mul
          ((ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ)))
      have hfn1 : φ1 = (fun s => cS * (Polynomial.derivative T2K).eval s +
          (ε₀ * (-1 : ℝ) ^ ℓ.val * (M : ℝ)) * s ^ (M - 1) +
          ((ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ)) * s ^ (2 * (K + 1) - 1)) := by
        ext s; dsimp only [φ1]
      simp only [Matrix.cons_val_zero]
      rw [hfn1, hd.deriv]; dsimp only [φ2]
      have h1 : M - 1 - 1 = M - 2 := by omega
      have h2 : 2 * (K + 1) - 1 - 1 = 2 * (K + 1) - 2 := by omega
      rw [h1, h2]; ring
    -- Bound perturbation in `φ1` and `φ2` on `x ∈ [0, 1]`:
    have hpert1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, |φ1 x - cS * (Polynomial.derivative T2K).eval x| ≤ ε₀ * B_pert := by
      intro x hx
      have hsub : φ1 x - cS * (Polynomial.derivative T2K).eval x =
          ε₀ * ((-1 : ℝ) ^ ℓ.val) * (M : ℝ) * x ^ (M - 1) +
          (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * x ^ (2 * (K + 1) - 1) := by
        dsimp only [φ1]; ring
      rw [hsub]
      have hx1 : |x ^ (M - 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2
      have hx2 : |x ^ (2 * (K + 1) - 1)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2
      have hb1 : |ε₀ * ((-1 : ℝ) ^ ℓ.val) * (M : ℝ) * x ^ (M - 1)| ≤ ε₀ * (M : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε₀, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg (Nat.cast_nonneg M)]
        have hM_le : (M : ℝ) ≤ (M : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
          nlinarith
        have h1 : ε₀ * (M : ℝ) * |x ^ (M - 1)| ≤ ε₀ * (M : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hx1 (by positivity)
        nlinarith
      have hb2 : |(ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * x ^ (2 * (K + 1) - 1)| ≤
          ε₀ * ((2 * (K : ℝ) + 2) ^ 2 * |(legendrePoly (2 * (K + 1))).eval 0|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε₀), abs_of_pos (by linarith : 0 < R₂),
            show |((2 * (K + 1) : ℕ) : ℝ)| = ((2 * (K + 1) : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
        have hεR : ε₀ ^ 2 / R₂ ≤ ε₀ := by
          rw [div_le_iff₀ (by linarith : 0 < R₂)]; nlinarith [hε₀_le1]
        have h2K_le : ((2 * (K + 1) : ℕ) : ℝ) ≤ (2 * (K : ℝ) + 2) ^ 2 := by
          have h1 : ((2 * (K + 1) : ℕ) : ℝ) = 2 * (K : ℝ) + 2 := by push_cast; ring
          rw [h1]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
        have hnn : 0 ≤ |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) := by positivity
        have h1 : ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) * |x ^ (2 * (K + 1) - 1)| ≤
            ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
        have h2 : ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) ≤
            ε₀ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right hεR hnn; linarith
        have h3 : ε₀ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) ≤
            ε₀ * |(legendrePoly (2 * (K + 1))).eval 0| * (2 * (K : ℝ) + 2) ^ 2 :=
          mul_le_mul_of_nonneg_left h2K_le (by positivity)
        linarith
      calc |ε₀ * (-1 : ℝ) ^ ℓ.val * (M : ℝ) * x ^ (M - 1) +
            ε₀ ^ 2 / R₂ * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * x ^ (2 * (K + 1) - 1)|
          ≤ |ε₀ * (-1 : ℝ) ^ ℓ.val * (M : ℝ) * x ^ (M - 1)| +
            |ε₀ ^ 2 / R₂ * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * x ^ (2 * (K + 1) - 1)| :=
            abs_add_le _ _
        _ ≤ ε₀ * (M : ℝ) ^ 2 + ε₀ * ((2 * (K : ℝ) + 2) ^ 2 * |(legendrePoly (2 * (K + 1))).eval 0|) :=
            add_le_add hb1 hb2
        _ ≤ ε₀ * B_pert := by dsimp only [B_pert]; nlinarith [hε₀]
    have hpert2 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |φ2 x - cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x| ≤ ε₀ * B_pert := by
      intro x hx
      have hsub : φ2 x - cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval x =
          ε₀ * ((-1 : ℝ) ^ ℓ.val) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * x ^ (M - 2) +
          (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) *
            ((2 * (K + 1) - 1 : ℕ) : ℝ) * x ^ (2 * (K + 1) - 2) := by
        dsimp only [φ2]; ring
      rw [hsub]
      have hx1 : |x ^ (M - 2)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2
      have hx2 : |x ^ (2 * (K + 1) - 2)| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2
      have hb1 : |ε₀ * ((-1 : ℝ) ^ ℓ.val) * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * x ^ (M - 2)| ≤ ε₀ * (M : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hε₀, abs_pow, abs_neg, abs_one, one_pow, mul_one,
            abs_of_nonneg (Nat.cast_nonneg M), abs_of_nonneg (Nat.cast_nonneg (M - 1))]
        have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        have h1 : ε₀ * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * |x ^ (M - 2)| ≤ ε₀ * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hx1 (by positivity)
        have h2 : ε₀ * (M : ℝ) * ((M - 1 : ℕ) : ℝ) ≤ ε₀ * (M : ℝ) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hM1 (by positivity)
        nlinarith
      have hb2 : |(ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) *
            ((2 * (K + 1) - 1 : ℕ) : ℝ) * x ^ (2 * (K + 1) - 2)| ≤
          ε₀ * ((2 * (K : ℝ) + 2) ^ 2 * |(legendrePoly (2 * (K + 1))).eval 0|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hε₀),
            abs_of_pos (by linarith : 0 < R₂),
            show |((2 * (K + 1) : ℕ) : ℝ)| = ((2 * (K + 1) : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _),
            show |((2 * (K + 1) - 1 : ℕ) : ℝ)| = ((2 * (K + 1) - 1 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
        have hεR : ε₀ ^ 2 / R₂ ≤ ε₀ := by rw [div_le_iff₀ (by linarith : 0 < R₂)]; nlinarith [hε₀_le1]
        have h2K1 : ((2 * (K + 1) - 1 : ℕ) : ℝ) ≤ ((2 * (K + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.sub_le (2 * (K + 1)) 1
        have h2K_eq : ((2 * (K + 1) : ℕ) : ℝ) = 2 * (K : ℝ) + 2 := by push_cast; ring
        have h1 : ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) *
            ((2 * (K + 1) - 1 : ℕ) : ℝ) * |x ^ (2 * (K + 1) - 2)| ≤
            ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) *
            ((2 * (K + 1) - 1 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hx2 (by positivity)
        have h2 : ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) *
            ((2 * (K + 1) - 1 : ℕ) : ℝ) ≤
            ε₀ * |(legendrePoly (2 * (K + 1))).eval 0| * ((2 * (K + 1) : ℕ) : ℝ) * ((2 * (K + 1) : ℕ) : ℝ) := by
          have ha : ε₀ ^ 2 / R₂ * |(legendrePoly (2 * (K + 1))).eval 0| ≤
              ε₀ * |(legendrePoly (2 * (K + 1))).eval 0| :=
            mul_le_mul_of_nonneg_right hεR (abs_nonneg _)
          have hb : ((2 * (K + 1) : ℕ) : ℝ) * ((2 * (K + 1) - 1 : ℕ) : ℝ) ≤
              ((2 * (K + 1) : ℕ) : ℝ) * ((2 * (K + 1) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h2K1 (Nat.cast_nonneg _)
          have hmul := mul_le_mul ha hb (by positivity) (by positivity)
          linarith
        rw [h2K_eq] at h1 h2 ⊢; linarith
      calc |ε₀ * (-1 : ℝ) ^ ℓ.val * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * x ^ (M - 2) +
            ε₀ ^ 2 / R₂ * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) *
              ((2 * (K + 1) - 1 : ℕ) : ℝ) * x ^ (2 * (K + 1) - 2)|
          ≤ |ε₀ * (-1 : ℝ) ^ ℓ.val * (M : ℝ) * ((M - 1 : ℕ) : ℝ) * x ^ (M - 2)| +
            |ε₀ ^ 2 / R₂ * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) *
              ((2 * (K + 1) - 1 : ℕ) : ℝ) * x ^ (2 * (K + 1) - 2)| := abs_add_le _ _
        _ ≤ ε₀ * (M : ℝ) ^ 2 + ε₀ * ((2 * (K : ℝ) + 2) ^ 2 * |(legendrePoly (2 * (K + 1))).eval 0|) :=
            add_le_add hb1 hb2
        _ ≤ ε₀ * B_pert := by dsimp only [B_pert]; nlinarith [hε₀]
    -- Since `ε₀ * B_pert ≤ m j * δ j / 4` and `ε₀ * B_pert ≤ m j / 4`, `φ1` changes sign on `[r j - δ j, r j + δ j]`!
    have hεB_md : ε₀ * B_pert ≤ m j * δ j / 4 := by
      have h1 : ε₀ ≤ m_min * δ_min / (4 * B_pert) := le_trans hε₀_le (le_trans (min_le_left _ _) (min_le_right _ _))
      have h2 : ε₀ * B_pert ≤ m_min * δ_min / 4 := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * B_pert)] at h1; linarith
      have hm_le : m_min ≤ m j := Finset.inf'_le m (Finset.mem_univ j)
      have hδ_le : δ_min ≤ δ j := Finset.inf'_le δ (Finset.mem_univ j)
      have hprod : m_min * δ_min ≤ m j * δ j :=
        mul_le_mul hm_le hδ_le (le_of_lt hδ_min_pos) (le_of_lt (hm_pos j))
      linarith
    have hεB_m : ε₀ * B_pert ≤ m j / 4 := by
      have h1 : ε₀ ≤ m_min / (4 * B_pert) := le_trans hε₀_le (min_le_right _ _)
      have h2 : ε₀ * B_pert ≤ m_min / 4 := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * B_pert)] at h1; linarith
      have hm_le : m_min ≤ m j := Finset.inf'_le m (Finset.mem_univ j)
      linarith
    have hφ1_cont : ContinuousOn φ1 (Set.Icc (r j - δ j) (r j + δ j)) := by
      dsimp only [φ1]
      exact ((continuous_const.mul (Polynomial.derivative T2K).continuous).add
        (continuous_const.mul (continuous_pow _))).add
        (continuous_const.mul (continuous_pow _)) |>.continuousOn
    have hlo_01 : r j - δ j ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt (hlo_pos j), by linarith [hhi_lt1 j, hδ_pos j]⟩
    have hhi_01 : r j + δ j ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hlo_pos j, hδ_pos j], le_of_lt (hhi_lt1 j)⟩
    have hzero_ex : ∃ r_star ∈ Set.Icc (r j - δ j) (r j + δ j), φ1 r_star = 0 := by
      have hp_lo := abs_le.mp (hpert1 (r j - δ j) hlo_01)
      have hp_hi := abs_le.mp (hpert1 (r j + δ j) hhi_01)
      rcases hsigns j with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hle0 : φ1 (r j - δ j) ≤ 0 := by nlinarith [hm_pos j, hδ_pos j]
        have hge0 : 0 ≤ φ1 (r j + δ j) := by nlinarith [hm_pos j, hδ_pos j]
        exact intermediate_value_Icc (by linarith [hδ_pos j]) hφ1_cont ⟨hle0, hge0⟩
      · have hge0 : 0 ≤ φ1 (r j - δ j) := by nlinarith [hm_pos j, hδ_pos j]
        have hle0 : φ1 (r j + δ j) ≤ 0 := by nlinarith [hm_pos j, hδ_pos j]
        exact intermediate_value_Icc' (by linarith [hδ_pos j]) hφ1_cont ⟨hle0, hge0⟩
    obtain ⟨r_star, hr_mem, hr_zero⟩ := hzero_ex
    refine ⟨r_star, hr_mem, by rw [hφ_d1]; exact hr_zero, ?_⟩
    rw [hφ_d2]
    have hr_01 : r_star ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hlo_pos j, hr_mem.1], by linarith [hhi_lt1 j, hr_mem.2]⟩
    have hp2 := hpert2 r_star hr_01
    have hbase := hge_m j r_star hr_mem
    have hrev : |cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval r_star| - |φ2 r_star| ≤
        |φ2 r_star - cS * (Polynomial.derivative (Polynomial.derivative T2K)).eval r_star| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith [hm_pos j]
  choose r_star hr_mem hr_g0 hr_h0 using hroot_ex
  -- Assemble the `(2 * M) * (K - 1) = M * (M - 3)` points `p idx = ε₀ • ![r_star ℓ j * cos θ_ℓ, r_star ℓ j * sin θ_ℓ, 0]`!
  let idxToPair : Fin (M * (M - 3)) ≃ Fin (2 * M) × Fin (K - 1) :=
    (finCongr hcard_eq).trans finProdFinEquiv.symm
  let θ_of (ℓ : Fin (2 * M)) : ℝ := (ℓ.val : ℝ) * Real.pi / (M : ℝ)
  let qPt (idx : Fin (M * (M - 3))) : Fin 3 → ℝ :=
    let pr := idxToPair idx
    ![r_star pr.1 pr.2, θ_of pr.1, 0]
  let uPt (idx : Fin (M * (M - 3))) : Fin 3 → ℝ := cylChart (qPt idx)
  let p (idx : Fin (M * (M - 3))) : Fin 3 → ℝ := ε₀ • uPt idx
  -- Check norm `0 < √(sqNorm3 (p idx)) < ε₀`:
  have hnorm_u : ∀ idx, Real.sqrt (sqNorm3 (uPt idx)) = r_star (idxToPair idx).1 (idxToPair idx).2 := by
    intro idx
    have hr_pos : 0 < r_star (idxToPair idx).1 (idxToPair idx).2 :=
      lt_of_lt_of_le (hlo_pos _) (hr_mem _ _).1
    have hsq : sqNorm3 (uPt idx) = (r_star (idxToPair idx).1 (idxToPair idx).2) ^ 2 := by
      dsimp only [uPt, qPt, cylChart]
      unfold sqNorm3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (r_star (idxToPair idx).1 (idxToPair idx).2) ^ 2 * Real.cos_sq_add_sin_sq (θ_of (idxToPair idx).1)
    rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
  have hnorm_p : ∀ idx, Real.sqrt (sqNorm3 (p idx)) = ε₀ * r_star (idxToPair idx).1 (idxToPair idx).2 := by
    intro idx
    have hsq : sqNorm3 (p idx) = ε₀ ^ 2 * sqNorm3 (uPt idx) := by
      dsimp only [p]; unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg ε₀), Real.sqrt_sq (le_of_lt hε₀), hnorm_u idx]
  have hnorm_bnds : ∀ idx, 0 < Real.sqrt (sqNorm3 (p idx)) ∧ Real.sqrt (sqNorm3 (p idx)) < ε₀ := by
    intro idx
    rw [hnorm_p idx]
    have hlo' : 0 < r_star (idxToPair idx).1 (idxToPair idx).2 := lt_of_lt_of_le (hlo_pos _) (hr_mem _ _).1
    have hhi' : r_star (idxToPair idx).1 (idxToPair idx).2 < 1 := lt_of_le_of_lt (hr_mem _ _).2 (hhi_lt1 _)
    exact ⟨mul_pos hε₀ hlo', by nlinarith⟩
  -- Injectivity of `p`: distinct `ℓ` have distinct angles in `[0, 2π)`; same `ℓ`, distinct `j` have disjoint `r_star` intervals!
  have hp_inj : Function.Injective p := by
    intro a b hab
    have hu_eq : uPt a = uPt b := by
      ext i
      have hi := congrFun hab i
      dsimp only [p] at hi; simp only [Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (ne_of_gt hε₀) hi
    have hr_eq : r_star (idxToPair a).1 (idxToPair a).2 = r_star (idxToPair b).1 (idxToPair b).2 := by
      rw [← hnorm_u a, ← hnorm_u b, hu_eq]
    have hr_pos : 0 < r_star (idxToPair a).1 (idxToPair a).2 := lt_of_lt_of_le (hlo_pos _) (hr_mem _ _).1
    have hcos_eq : Real.cos (θ_of (idxToPair a).1) = Real.cos (θ_of (idxToPair b).1) := by
      have h0 := congrFun hu_eq 0
      dsimp only [uPt, qPt, cylChart] at h0
      simp only [Matrix.cons_val_zero, Matrix.head_cons] at h0
      rw [← hr_eq] at h0; exact mul_left_cancel₀ (ne_of_gt hr_pos) h0
    have hsin_eq : Real.sin (θ_of (idxToPair a).1) = Real.sin (θ_of (idxToPair b).1) := by
      have h1 := congrFun hu_eq 1
      dsimp only [uPt, qPt, cylChart] at h1
      simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons] at h1
      rw [← hr_eq] at h1; exact mul_left_cancel₀ (ne_of_gt hr_pos) h1
    have hθ_range : ∀ ℓ : Fin (2 * M), θ_of ℓ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      intro ℓ; dsimp only [θ_of]
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hM_pos]
      have hlt : (ℓ.val : ℝ) < 2 * (M : ℝ) := by exact_mod_cast ℓ.isLt
      nlinarith [Real.pi_pos]
    have hℓ_eq : (idxToPair a).1 = (idxToPair b).1 := by
      have hexp : Complex.exp (↑(θ_of (idxToPair a).1) * Complex.I) =
          Complex.exp (↑(θ_of (idxToPair b).1) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos_eq, hsin_eq]
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      rcases hexp with ⟨n, hn⟩
      have hre : θ_of (idxToPair a).1 = θ_of (idxToPair b).1 + (n : ℝ) * (2 * Real.pi) := by
        have h1 : (↑(θ_of (idxToPair a).1) : ℂ) = (↑(θ_of (idxToPair b).1 + (n : ℝ) * (2 * Real.pi)) : ℂ) := by
          apply mul_right_cancel₀ Complex.I_ne_zero; push_cast; linear_combination hn
        exact Complex.ofReal_injective h1
      have ha_r := hθ_range (idxToPair a).1; have hb_r := hθ_range (idxToPair b).1
      have hn0 : n = 0 := by
        by_contra hne0
        rcases le_or_gt (0 : ℤ) n with hpos | hneg
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
          nlinarith [Real.pi_pos, ha_r.2, hb_r.1]
        · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
          nlinarith [Real.pi_pos, ha_r.1, hb_r.2]
      subst hn0; simp only [Int.cast_zero, zero_mul, add_zero] at hre
      dsimp only [θ_of] at hre
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcast : ((idxToPair a).1.val : ℝ) = ((idxToPair b).1.val : ℝ) := by
        field_simp [hM_ne, Real.pi_ne_zero] at hre; linarith
      exact Fin.ext (by exact_mod_cast hcast)
    have hj_eq : (idxToPair a).2 = (idxToPair b).2 := by
      by_contra hne
      have ha_m := hr_mem (idxToPair a).1 (idxToPair a).2
      have hb_m := hr_mem (idxToPair b).1 (idxToPair b).2
      have h1 : |r (idxToPair a).2 - r_star (idxToPair a).1 (idxToPair a).2| ≤ δ (idxToPair a).2 := by
        rw [abs_le]; constructor <;> linarith [ha_m.1, ha_m.2]
      have h2 : |r_star (idxToPair b).1 (idxToPair b).2 - r (idxToPair b).2| ≤ δ (idxToPair b).2 := by
        rw [abs_le]; constructor <;> linarith [hb_m.1, hb_m.2]
      have htri : |r (idxToPair a).2 - r (idxToPair b).2| ≤ δ (idxToPair a).2 + δ (idxToPair b).2 := by
        rw [← hr_eq] at h2
        calc |r (idxToPair a).2 - r (idxToPair b).2|
            = |(r (idxToPair a).2 - r_star (idxToPair a).1 (idxToPair a).2) +
               (r_star (idxToPair a).1 (idxToPair a).2 - r (idxToPair b).2)| := by ring_nf
          _ ≤ |r (idxToPair a).2 - r_star (idxToPair a).1 (idxToPair a).2| +
              |r_star (idxToPair a).1 (idxToPair a).2 - r (idxToPair b).2| := abs_add_le _ _
          _ ≤ δ (idxToPair a).2 + δ (idxToPair b).2 := add_le_add h1 h2
      have hd1 := hdisj (idxToPair a).2 (idxToPair b).2 (Ne.symm hne)
      have hd2 := hdisj (idxToPair b).2 (idxToPair a).2 hne
      rw [abs_sub_comm] at hd2
      linarith
    exact idxToPair.injective (Prod.ext hℓ_eq hj_eq)
  -- Prove nondegeneracy of every `p idx` on `H` via cylindrical chart on `H0` + `nondeg_of_affine_rescaled`!
  -- Key symmetries of `G0(r, θ, z)`:
  -- 1. `G0` is even in `z` (`G0 ![r, θ, -z] = G0 ![r, θ, z]`), so `∂_z G0 ![r, θ, 0] = 0` for ALL `r, θ`!
  -- 2. `G0(r, θ, z) = f_axi(r, z) + ε₀ * r^M * cos(M θ)` so `∂_θ G0 ![r, θ, z] = -ε₀ M r^M sin(M θ)`!
  have hG0_even_z : ∀ r θ z : ℝ, G0 ![r, θ, -z] = G0 ![r, θ, z] := by
    intro r θ z
    dsimp only [G0, H0, Z_in, cylChart]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hsz_even : ∀ (m : ℕ) (hm : 1 ≤ m),
        solidZonal (2 * m) e3 ![r * Real.cos θ, r * Real.sin θ, -z] =
        solidZonal (2 * m) e3 ![r * Real.cos θ, r * Real.sin θ, z] := by
      intro m hm
      obtain ⟨a, _, _, hrep⟩ := solidZonal_e3_cyl_coeffs m hm
      rw [hrep, hrep]
      apply Finset.sum_congr rfl; intro s _; simp
    congr 1
    · congr 1
      apply Finset.sum_congr rfl; intro k _
      rw [hsz_even (k.val + 1) (by omega)]
    · rw [show M + 1 = 2 * (K + 1) by omega, hsz_even (K + 1) (by omega)]
  have hG0_g1 : ∀ q : Fin 3 → ℝ, grad3D G0 q 1 = -(ε₀ * (M : ℝ) * (q 0) ^ M * Real.sin ((M : ℝ) * q 1)) := by
    intro q; unfold grad3D
    -- Split `G0 (Function.update q 1 t)` into `t`-independent axisymmetric part + `ε₀ * (q 0)^M * cos(M t)`!
    have haxi_indep : ∀ t : ℝ,
        Z_in (cylChart (Function.update q 1 t)) + (ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 (cylChart (Function.update q 1 t)) =
        Z_in (cylChart q) + (ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 (cylChart q) := by
      intro t
      have hsz_ind : ∀ (m : ℕ) (hm : 1 ≤ m),
          solidZonal (2 * m) e3 (cylChart (Function.update q 1 t)) = solidZonal (2 * m) e3 (cylChart q) := by
        intro m hm
        obtain ⟨a, hrep⟩ := hcyl_even m hm
        rw [hrep, hrep]
        apply Finset.sum_congr rfl; intro s _
        simp [Function.update]
      dsimp only [Z_in]
      refine congrArg₂ (· + ·) ?_ ?_
      · apply Finset.sum_congr rfl; intro k _
        exact congrArg (chebCoeff K k * ·) (hsz_ind (k.val + 1) (by omega))
      · rw [show M + 1 = 2 * (K + 1) by omega]
        exact congrArg ((ε₀ ^ 2 / R₂) * ·) (hsz_ind (K + 1) (by omega))
    have hfn : (fun t => G0 (Function.update q 1 t)) =
        (fun t => (Z_in (cylChart q) + (ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 (cylChart q)) +
          (ε₀ * (q 0) ^ M) * Real.cos ((M : ℝ) * t)) := by
      ext t
      have h1 := haxi_indep t
      have hsec : sectoralH M (cylChart (Function.update q 1 t) 0) (cylChart (Function.update q 1 t) 1)
          (cylChart (Function.update q 1 t) 2) = (q 0) ^ M * Real.cos ((M : ℝ) * t) := by
        dsimp only [cylChart]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
          Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
        exact sectoralH_polar M (q 0) t (q 2)
      dsimp only [G0, H0]; rw [hsec]; linarith
    rw [hfn]
    have hd := ((((hasDerivAt_id' (q 1)).const_mul (M : ℝ)).cos).const_mul (ε₀ * (q 0) ^ M)).const_add
      (Z_in (cylChart q) + (ε₀ ^ 2 / R₂) * solidZonal (M + 1) e3 (cylChart q))
    rw [hd.deriv]; ring
  have hG0_g2_zero : ∀ r θ : ℝ, grad3D G0 ![r, θ, 0] 2 = 0 := by
    intro r θ; unfold grad3D
    have heven : ∀ s : ℝ, G0 (Function.update ![r, θ, 0] 2 (-s)) = G0 (Function.update ![r, θ, 0] 2 s) := by
      intro s
      have h1 : Function.update (![r, θ, 0] : Fin 3 → ℝ) 2 (-s) = ![r, θ, -s] := by
        ext i; fin_cases i <;> simp [Function.update]
      have h2 : Function.update (![r, θ, 0] : Fin 3 → ℝ) 2 s = ![r, θ, s] := by
        ext i; fin_cases i <;> simp [Function.update]
      rw [h1, h2, hG0_even_z]
    -- Differentiability of `s ↦ G0 (Function.update ![r, θ, 0] 2 s)` at `0`:
    have hd : HasDerivAt (fun s => G0 (Function.update ![r, θ, 0] 2 s))
        (grad3D H0 (cylChart ![r, θ, 0]) 2) 0 := by
      have hfn : (fun s => G0 (Function.update ![r, θ, 0] 2 s)) =
          (fun s => H0 (Function.update (cylChart ![r, θ, 0]) 2 s)) := by
        ext s; dsimp only [G0]; congr 1; ext i; fin_cases i <;> simp [cylChart, Function.update]
      rw [hfn]
      simpa [cylChart] using hH0_sm.hasDeriv1 (cylChart ![r, θ, 0]) 2
    have hd_neg : HasDerivAt (fun s => G0 (Function.update ![r, θ, 0] 2 (-s)))
        (-(grad3D H0 (cylChart ![r, θ, 0]) 2)) 0 := by
      have h := hd.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using h
    have hfun_eq : (fun s => G0 (Function.update ![r, θ, 0] 2 (-s))) =
        (fun s => G0 (Function.update ![r, θ, 0] 2 s)) := funext heven
    rw [hfun_eq] at hd_neg
    have hval := hd.unique hd_neg
    have h0' : grad3D H0 (cylChart ![r, θ, 0]) 2 = 0 := by linarith
    simpa [h0'] using hd.deriv
  have hnondeg_all : ∀ idx : Fin (M * (M - 3)),
      (∀ i : Fin 3, grad3D H (p idx) i = 0) ∧ Matrix.det (hess3D H (p idx)) ≠ 0 := by
    intro idx
    set pr := idxToPair idx
    set ℓ : Fin (2 * M) := pr.1
    set j : Fin (K - 1) := pr.2
    set r0 : ℝ := r_star ℓ j
    set θ0 : ℝ := θ_of ℓ
    have hr0_pos : 0 < r0 := lt_of_lt_of_le (hlo_pos j) (hr_mem ℓ j).1
    have hr0_lt1 : r0 < 1 := lt_of_le_of_lt (hr_mem ℓ j).2 (hhi_lt1 j)
    have hsin0 : Real.sin ((M : ℝ) * θ0) = 0 :=
      (reflection_halfplane_azimuthal M (by omega) ℓ 1 zero_lt_one).1
    have hcos0 : Real.cos ((M : ℝ) * θ0) = (-1 : ℝ) ^ ℓ.val :=
      (reflection_halfplane_azimuthal M (by omega) ℓ 1 zero_lt_one).2.1
    have hq_val : qPt idx = ![r0, θ0, 0] := rfl
    -- Prove `grad3D H0 (uPt idx) = 0` and `det (hess3D H0 (uPt idx)) ≠ 0` via `nondeg_of_smooth_chart`!
    have hH0_nondeg : (∀ i : Fin 3, grad3D H0 (uPt idx) i = 0) ∧ Matrix.det (hess3D H0 (uPt idx)) ≠ 0 := by
      obtain ⟨Hcyl, hHcyl⟩ := cylChart_hasDeriv2_exists (qPt idx)
      have hdet_cyl : Matrix.det (Jcyl (qPt idx)) ≠ 0 := by
        rw [det_Jcyl]; exact ne_of_gt hr0_pos
      have hG0_grad : ∀ i : Fin 3, grad3D G0 (qPt idx) i = 0 := by
        intro i
        match i with
        | 0 => exact hr_g0 ℓ j
        | 1 => rw [hG0_g1, hq_val]; simp [hsin0]
        | 2 => exact hG0_g2_zero r0 θ0
      -- Show `hess3D G0 (qPt idx)` is DIAGONAL with all 3 diagonal entries nonzero!
      -- Off-diagonal entries:
      have hh10 : hess3D G0 (qPt idx) 1 0 = 0 := by
        unfold hess3D; simp only [Matrix.of_apply]; simp_rw [hG0_g1]
        have hfn : (fun s => -(ε₀ * (M : ℝ) * (Function.update (qPt idx) 0 s 0) ^ M *
            Real.sin ((M : ℝ) * Function.update (qPt idx) 0 s 1))) = (fun _ => 0) := by
          ext s; rw [hq_val]; simp [Function.update, hsin0]
        rw [hfn, deriv_const]
      have hh12 : hess3D G0 (qPt idx) 1 2 = 0 := by
        unfold hess3D; simp only [Matrix.of_apply]; simp_rw [hG0_g1]
        have hfn : (fun s => -(ε₀ * (M : ℝ) * (Function.update (qPt idx) 2 s 0) ^ M *
            Real.sin ((M : ℝ) * Function.update (qPt idx) 2 s 1))) = (fun _ => 0) := by
          ext s; rw [hq_val]; simp [Function.update, hsin0]
        rw [hfn, deriv_const]
      have hh20 : hess3D G0 (qPt idx) 2 0 = 0 := by
        unfold hess3D; simp only [Matrix.of_apply]
        have hfn : (fun s => grad3D G0 (Function.update (qPt idx) 0 s) 2) = (fun _ => 0) := by
          ext s
          have hup : Function.update (qPt idx) 0 s = ![s, θ0, 0] := by
            rw [hq_val]; ext i; fin_cases i <;> simp [Function.update]
          rw [hup, hG0_g2_zero]
        rw [hfn, deriv_const]
      have hh21 : hess3D G0 (qPt idx) 2 1 = 0 := by
        unfold hess3D; simp only [Matrix.of_apply]
        have hfn : (fun s => grad3D G0 (Function.update (qPt idx) 1 s) 2) = (fun _ => 0) := by
          ext s
          have hup : Function.update (qPt idx) 1 s = ![r0, s, 0] := by
            rw [hq_val]; ext i; fin_cases i <;> simp [Function.update]
          rw [hup, hG0_g2_zero]
        rw [hfn, deriv_const]
      -- Compute `hh01 = 0` directly from `hG0_eq0`:
      have hh01 : hess3D G0 (qPt idx) 0 1 = 0 := by
        unfold hess3D; simp only [Matrix.of_apply]
        have hfn : (fun t => grad3D G0 (Function.update (qPt idx) 1 t) 0) =
            (fun t => (cS * (Polynomial.derivative T2K).eval r0 +
              (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * r0 ^ (2 * (K + 1) - 1)) +
              (ε₀ * (M : ℝ) * r0 ^ (M - 1)) * Real.cos ((M : ℝ) * t)) := by
          ext t; unfold grad3D
          have hfn2 : (fun s => G0 (Function.update (Function.update (qPt idx) 1 t) 0 s)) =
              (fun s => cS * (T2K.eval s - T2K.coeff 0) + (ε₀ * Real.cos ((M : ℝ) * t)) * s ^ M +
                ((ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0) * s ^ (2 * (K + 1))) := by
            ext s
            have hup : Function.update (Function.update (qPt idx) 1 t) 0 s = ![s, t, 0] := by
              rw [hq_val]; ext i; fin_cases i <;> simp [Function.update]
            rw [hup, hG0_eq0]; ring
          rw [hfn2]
          have hd := ((((T2K.hasDerivAt r0).sub_const (T2K.coeff 0)).const_mul cS).fun_add
            ((hasDerivAt_pow M r0).const_mul (ε₀ * Real.cos ((M : ℝ) * t)))).fun_add
            ((hasDerivAt_pow (2 * (K + 1)) r0).const_mul
              ((ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0))
          have h0_eq : Function.update (qPt idx) 1 t 0 = r0 := by rw [hq_val]; simp [Function.update]
          rw [h0_eq, hd.deriv]; ring
        rw [hfn]
        have hd := ((((hasDerivAt_id' θ0).const_mul (M : ℝ)).cos).const_mul
          (ε₀ * (M : ℝ) * r0 ^ (M - 1))).const_add
          (cS * (Polynomial.derivative T2K).eval r0 +
            (ε₀ ^ 2 / R₂) * (legendrePoly (2 * (K + 1))).eval 0 * ((2 * (K + 1) : ℕ) : ℝ) * r0 ^ (2 * (K + 1) - 1))
        have h1_eq : qPt idx 1 = θ0 := rfl
        rw [h1_eq, hd.deriv, hsin0]; ring
      -- For `hh02 = 0`: `grad3D G0 ![r0, θ0, z] 0` is EVEN in `z`:
      have hh02 : hess3D G0 (qPt idx) 0 2 = 0 := by
        unfold hess3D; simp only [Matrix.of_apply]
        have hfn_even : ∀ z : ℝ, grad3D G0 (Function.update (qPt idx) 2 (-z)) 0 =
            grad3D G0 (Function.update (qPt idx) 2 z) 0 := by
          intro z; unfold grad3D
          have heq : (fun s => G0 (Function.update (Function.update (qPt idx) 2 (-z)) 0 s)) =
              (fun s => G0 (Function.update (Function.update (qPt idx) 2 z) 0 s)) := by
            ext s
            have h1 : Function.update (Function.update (qPt idx) 2 (-z)) 0 s = ![s, θ0, -z] := by
              rw [hq_val]; ext i; fin_cases i <;> simp [Function.update]
            have h2 : Function.update (Function.update (qPt idx) 2 z) 0 s = ![s, θ0, z] := by
              rw [hq_val]; ext i; fin_cases i <;> simp [Function.update]
            rw [h1, h2, hG0_even_z]
          have h0a : Function.update (qPt idx) 2 (-z) 0 = r0 := by rw [hq_val]; simp [Function.update]
          have h0b : Function.update (qPt idx) 2 z 0 = r0 := by rw [hq_val]; simp [Function.update]
          rw [h0a, h0b, heq]
        have hg0_expr : ∀ z : ℝ, grad3D G0 (Function.update (qPt idx) 2 z) 0 =
            Real.cos θ0 * grad3D H0 (Function.update (uPt idx) 2 z) 0 +
            Real.sin θ0 * grad3D H0 (Function.update (uPt idx) 2 z) 1 := by
          intro z
          have hF_fd : HasFDerivAt H0
              (∑ m : Fin 3, (grad3D H0 (cylChart (Function.update (qPt idx) 2 z)) m) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) m)
              (cylChart (Function.update (Function.update (qPt idx) 2 z) 0 (Function.update (qPt idx) 2 z 0))) := by
            rw [Function.update_eq_self]
            exact hasFDerivAt_of_partial_derivs (df := fun x m => grad3D H0 x m)
              (fun x m => hH0_sm.hasDeriv1 x m) (fun m => (hH0_sm.cont1 m).continuousAt)
          have hΦ_pi : HasDerivAt (fun s => cylChart (Function.update (Function.update (qPt idx) 2 z) 0 s))
              (fun m => Jcyl (Function.update (qPt idx) 2 z) m 0) (Function.update (qPt idx) 2 z 0) :=
            hasDerivAt_pi.mpr (fun m => cylChart_hasDeriv1 _ m 0)
          have hcomp := hF_fd.comp_hasDerivAt _ hΦ_pi
          have hderiv := hcomp.deriv
          have hup : cylChart (Function.update (qPt idx) 2 z) = Function.update (uPt idx) 2 z := by
            ext i; fin_cases i <;> simp [uPt, hq_val, cylChart, Function.update]
          rw [hup] at hderiv
          have hderiv' : grad3D G0 (Function.update (qPt idx) 2 z) 0 =
              ∑ m : Fin 3, grad3D H0 (Function.update (uPt idx) 2 z) m * Jcyl (Function.update (qPt idx) 2 z) m 0 := by
            change deriv (fun s => H0 (cylChart (Function.update (Function.update (qPt idx) 2 z) 0 s)))
              (Function.update (qPt idx) 2 z 0) = _
            simpa [Function.comp_def] using hderiv
          rw [hderiv', Fin.sum_univ_three, hq_val]
          simp [Jcyl, Function.update]; ring
        have hd : HasDerivAt (fun z => grad3D G0 (Function.update (qPt idx) 2 z) 0)
            (Real.cos θ0 * hess3D H0 (uPt idx) 0 2 + Real.sin θ0 * hess3D H0 (uPt idx) 1 2) 0 := by
          simp_rw [hg0_expr]
          have h2u : uPt idx 2 = 0 := rfl
          exact ((hH0_sm.hasDeriv2 (uPt idx) 0 2).const_mul (Real.cos θ0) |>.fun_add
            ((hH0_sm.hasDeriv2 (uPt idx) 1 2).const_mul (Real.sin θ0))) |> fun h => by rwa [h2u] at h
        have hd_neg := hd.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
        have hfun_eq : (fun z => grad3D G0 (Function.update (qPt idx) 2 (-z)) 0) =
            (fun z => grad3D G0 (Function.update (qPt idx) 2 z) 0) := funext hfn_even
        have hcomp_eq : ((fun z => grad3D G0 (Function.update (qPt idx) 2 z) 0) ∘ Neg.neg) =
            (fun z => grad3D G0 (Function.update (qPt idx) 2 z) 0) := hfun_eq
        rw [hcomp_eq] at hd_neg
        have hval := hd.unique hd_neg
        have h0_v : Real.cos θ0 * hess3D H0 (uPt idx) 0 2 + Real.sin θ0 * hess3D H0 (uPt idx) 1 2 = 0 := by linarith
        have h2q : qPt idx 2 = 0 := rfl
        rw [h2q, hd.deriv, h0_v]
      -- Diagonal entries `H_{00}, H_{11}, H_{22}`:
      have hh00_ge : m j / 2 ≤ |hess3D G0 (qPt idx) 0 0| := hr_h0 ℓ j
      have hh00_ne : hess3D G0 (qPt idx) 0 0 ≠ 0 := by
        intro h0; rw [h0, abs_zero] at hh00_ge; linarith [hm_pos j]
      have hh11 : hess3D G0 (qPt idx) 1 1 = -(ε₀ * (M : ℝ) ^ 2 * r0 ^ M * (-1 : ℝ) ^ ℓ.val) := by
        unfold hess3D; simp only [Matrix.of_apply]; simp_rw [hG0_g1]
        have hfn : (fun t => -(ε₀ * (M : ℝ) * (Function.update (qPt idx) 1 t 0) ^ M *
            Real.sin ((M : ℝ) * Function.update (qPt idx) 1 t 1))) =
            (fun t => -(ε₀ * (M : ℝ) * r0 ^ M) * Real.sin ((M : ℝ) * t)) := by
          ext t; rw [hq_val]; simp [Function.update]
        rw [hfn]
        have hd := (((hasDerivAt_id' θ0).const_mul (M : ℝ)).sin).const_mul (-(ε₀ * (M : ℝ) * r0 ^ M))
        have h1q : qPt idx 1 = θ0 := rfl
        rw [h1q, hd.deriv, hcos0]; ring
      have hh11_ne : hess3D G0 (qPt idx) 1 1 ≠ 0 := by
        rw [hh11]
        apply neg_ne_zero.mpr
        apply mul_ne_zero
        · apply mul_ne_zero
          · exact mul_ne_zero (ne_of_gt hε₀) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
          · exact pow_ne_zero M (ne_of_gt hr0_pos)
        · exact pow_ne_zero ℓ.val (by norm_num)
      -- Deduce `grad3D H0 (uPt idx) = 0` AND `hess3D G0 (qPt idx) = (Jcyl (qPt idx))ᵀ * hess3D H0 (uPt idx) * Jcyl (qPt idx)`
      -- in one call via `smooth_chart_grad_hess`!
      obtain ⟨hH0_g0, hG0_h_mat⟩ := smooth_chart_grad_hess (F := H0) (Φ := cylChart) (JΦ := Jcyl) (HΦ := Hcyl)
        hH0_sm isOpen_univ (Set.mem_univ (qPt idx))
        (fun q _ m i => cylChart_hasDeriv1 q m i) hHcyl hdet_cyl hG0_grad
      -- Extract `G0_00 + G0_11 / r0^2 + G0_22 = laplacian3D H0 (uPt idx) = 0`:
      have hlap_cyl : hess3D G0 (qPt idx) 0 0 + hess3D G0 (qPt idx) 1 1 / r0 ^ 2 + hess3D G0 (qPt idx) 2 2 = 0 := by
        have h00 := congrFun (congrFun hG0_h_mat 0) 0
        have h11 := congrFun (congrFun hG0_h_mat 1) 1
        have h22 := congrFun (congrFun hG0_h_mat 2) 2
        rw [hq_val] at h00 h11 h22
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Jcyl,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at h00 h11 h22
        change hess3D (fun w => H0 (cylChart w)) ![r0, θ0, 0] 0 0 = _ at h00
        change hess3D (fun w => H0 (cylChart w)) ![r0, θ0, 0] 1 1 = _ at h11
        change hess3D (fun w => H0 (cylChart w)) ![r0, θ0, 0] 2 2 = _ at h22
        have hu_eq : cylChart ![r0, θ0, 0] = uPt idx := rfl
        rw [hu_eq] at h00 h11 h22
        have hq00 : hess3D G0 (qPt idx) 0 0 = hess3D (fun w => H0 (cylChart w)) ![r0, θ0, 0] 0 0 := by rw [hq_val]
        have hq11 : hess3D G0 (qPt idx) 1 1 = hess3D (fun w => H0 (cylChart w)) ![r0, θ0, 0] 1 1 := by rw [hq_val]
        have hq22 : hess3D G0 (qPt idx) 2 2 = hess3D (fun w => H0 (cylChart w)) ![r0, θ0, 0] 2 2 := by rw [hq_val]
        rw [hq00, hq11, hq22, h00, h11, h22]
        have hlap0 : hess3D H0 (uPt idx) 0 0 + hess3D H0 (uPt idx) 1 1 + hess3D H0 (uPt idx) 2 2 = 0 := by
          have h := hH0_harm (uPt idx); unfold laplacian3D at h; rwa [Fin.sum_univ_three] at h
        have hr0_ne : r0 ≠ 0 := ne_of_gt hr0_pos
        have hcs := Real.cos_sq_add_sin_sq θ0
        field_simp [hr0_ne]
        linear_combination (r0 ^ 2) * hlap0 +
          (r0 ^ 2 * hess3D H0 (uPt idx) 0 0 + r0 ^ 2 * hess3D H0 (uPt idx) 1 1) * hcs
      have hh22_ne : hess3D G0 (qPt idx) 2 2 ≠ 0 := by
        -- `|H_{11} / r0^2| = ε₀ * M^2 * r0^(M - 2) ≤ ε₀ * B_pert ≤ m j / 4`, while `|H_{00}| ≥ m j / 2`!
        have h11_bnd : |hess3D G0 (qPt idx) 1 1 / r0 ^ 2| ≤ m j / 4 := by
          rw [hh11]
          have hpow : r0 ^ M = r0 ^ 2 * r0 ^ (M - 2) := by rw [← pow_add]; congr 1; omega
          have heq : -(ε₀ * (M : ℝ) ^ 2 * r0 ^ M * (-1 : ℝ) ^ ℓ.val) / r0 ^ 2 =
              -(ε₀ * (M : ℝ) ^ 2 * r0 ^ (M - 2) * (-1 : ℝ) ^ ℓ.val) := by
            rw [hpow]; field_simp [ne_of_gt hr0_pos]
          rw [heq, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hε₀, abs_of_nonneg (sq_nonneg (M : ℝ)),
              abs_of_nonneg (pow_nonneg (le_of_lt hr0_pos) _), abs_pow, abs_neg, abs_one, one_pow, mul_one]
          have hr_le1 : r0 ^ (M - 2) ≤ 1 := pow_le_one₀ (le_of_lt hr0_pos) (le_of_lt hr0_lt1)
          have h1 : ε₀ * (M : ℝ) ^ 2 * r0 ^ (M - 2) ≤ ε₀ * (M : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hr_le1 (by positivity : 0 ≤ ε₀ * (M : ℝ) ^ 2); linarith
          have h2 : ε₀ * (M : ℝ) ^ 2 ≤ ε₀ * B_pert := by
            apply mul_le_mul_of_nonneg_left _ (le_of_lt hε₀)
            dsimp only [B_pert]
            have hnn : 0 ≤ (2 * (K : ℝ) + 2) ^ 2 * |(legendrePoly (2 * (K + 1))).eval 0| := by positivity
            linarith
          have h3 : ε₀ * B_pert ≤ m j / 4 := by
            have hle := le_trans hε₀_le (min_le_right _ _)
            rw [le_div_iff₀ (by positivity : 0 < 4 * B_pert)] at hle
            have hm_le : m_min ≤ m j := Finset.inf'_le m (Finset.mem_univ j)
            linarith
          linarith
        intro h22_0
        rw [h22_0, add_zero] at hlap_cyl
        have habs_eq : |hess3D G0 (qPt idx) 0 0| = |hess3D G0 (qPt idx) 1 1 / r0 ^ 2| := by
          rw [show hess3D G0 (qPt idx) 0 0 = -(hess3D G0 (qPt idx) 1 1 / r0 ^ 2) by linarith, abs_neg]
        linarith [hm_pos j]
      have hG0_det : Matrix.det (hess3D G0 (qPt idx)) ≠ 0 := by
        rw [Matrix.det_fin_three, hh01, hh02, hh10, hh12, hh20, hh21]
        have hsimp : hess3D G0 (qPt idx) 0 0 * hess3D G0 (qPt idx) 1 1 * hess3D G0 (qPt idx) 2 2 -
            hess3D G0 (qPt idx) 0 0 * 0 * 0 - 0 * 0 * hess3D G0 (qPt idx) 2 2 + 0 * 0 * 0 + 0 * 0 * 0 -
            0 * hess3D G0 (qPt idx) 1 1 * 0 =
            hess3D G0 (qPt idx) 0 0 * hess3D G0 (qPt idx) 1 1 * hess3D G0 (qPt idx) 2 2 := by ring
        rw [hsimp]
        exact mul_ne_zero (mul_ne_zero hh00_ne hh11_ne) hh22_ne
      refine ⟨hH0_g0, ?_⟩
      intro h0
      rw [hG0_h_mat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, zero_mul] at hG0_det
      exact hG0_det rfl
    -- Transfer from `H0` at `uPt idx` to `H` at `p idx = ε₀ • uPt idx` via `nondeg_of_affine_rescaled`!
    have hH0_eq' : (fun u => (H (0 + ε₀ • u) - 0) / ε₀ ^ (2 * K)) = H0 := by
      ext u; simp only [zero_add, sub_zero, hH0_eq u]
      have hne : ε₀ ^ (2 * K) ≠ 0 := pow_ne_zero _ (ne_of_gt hε₀)
      field_simp [hne]
    have hres := nondeg_of_affine_rescaled (isSmoothC2_targetHarmonic M (cParam M ε₀ R₂))
      (x₀ := 0) (u₀ := uPt idx) (r := ε₀) (c₀ := 0) (lam := ε₀ ^ (2 * K))
      (ne_of_gt hε₀) (pow_ne_zero _ (ne_of_gt hε₀))
      (by rw [hH0_eq']; exact hH0_nondeg.1) (by rw [hH0_eq']; exact hH0_nondeg.2)
    simpa [p] using hres
  exact ⟨p, hp_inj, hnorm_bnds, fun idx => (hnondeg_all idx).1, fun idx => (hnondeg_all idx).2⟩

end MaxwellSigned

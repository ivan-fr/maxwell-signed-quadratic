import Mathlib
import MaxwellSigned.Coulomb3D
import MaxwellSigned.LegendreHarmonics
import MaxwellSigned.FourFamilies
import MaxwellSigned.RealizationAndStability
import MaxwellSigned.AsymptoticBound

/-!
# Exact 3D Signed Coulomb Multipole Expansion and Harmonic Approximation

Connects the literal 3D Coulomb potential
`coulombPotential a q x = ∑ j, q j / ‖x - a j‖`
for the `n = 2M + 1` signed point-charge configuration (`M` equal charges on an
equatorial regular `M`-gon plus `P = (M + 1) / 2` symmetric axial charge pairs)
directly to the target harmonic polynomial
`targetHarmonic M c x = ∑ m : Fin P, c m * solidZonal (2 * (m + 1)) e₃ x + sectoralH M (x 0) (x 1) (x 2)`.

Main theorems:
1. `invSqrtPoly_eq_solidZonal_add_tail`: exact degree-by-degree decomposition of the
   truncated binomial expansion of `1 / ‖x - a‖` into solid zonal harmonics plus higher-degree tail.
2. `solidZonal_harmonic_a` / `solidZonal_harmonic_x`: exact 3D harmonicity of `solidZonal k`.
3. `solidZonal_e3_of_sqNorm`: exact algebraic match `solidZonal n e₃ x = R^n * P_n(u)`
   connecting `solidZonal` to the Rodrigues Legendre polynomial `legendrePoly n`.
4. `ring_sum_solidZonal_odd`, `ring_sum_solidZonal_M`, `ring_sum_solidZonal_even`:
   exact multipole projection of the regular `M`-gon (`M ≥ 3` odd) for all degrees `≤ M + 1`.
5. `signed_coulomb_approx_harmonic`: for every odd `M ≥ 3`, arbitrary target even zonal
   coefficients `c : Fin ((M + 1) / 2) → ℝ`, radius `B > 0`, and tolerance `ε > 0`, there
   exist `2M + 1` signed point charges outside `closedBall 0 (B + 1)` whose literal 3D
   Coulomb potential approximates `targetHarmonic M c` to within `ε` in both `C¹` and `C²`
   on `closedBall 0 B`.
-/

namespace MaxwellSigned

open Real Complex Polynomial Matrix BigOperators

/-! ## Section 1: Symmetric Solid Zonal Harmonics & Exact `invSqrtPoly` Split -/

/-- Exact symmetric degree-`k` solid zonal harmonic in `(a, x) ∈ ℝ³ × ℝ³`:
    on `‖a‖² = 1`, `solidZonal k a x` is the homogeneous degree-`k` part in `x` of `1 / ‖x - a‖`. -/
noncomputable def solidZonal (k : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j

/-- Standard unit vector along the `z`-axis. -/
def e3 : Fin 3 → ℝ := ![0, 0, 1]

lemma sqNorm3_e3 : sqNorm3 e3 = 1 := by
  unfold sqNorm3 e3; norm_num

lemma sqNorm3_neg (a : Fin 3 → ℝ) : sqNorm3 (-a) = sqNorm3 a := by
  unfold sqNorm3; simp only [Pi.neg_apply]; ring

lemma dot3_e3 (x : Fin 3 → ℝ) : dot3 e3 x = x 2 := by
  unfold dot3 e3; simp

lemma solidZonal_zero (a x : Fin 3 → ℝ) : solidZonal 0 a x = 1 := by
  unfold solidZonal; simp [binomHalf_zero]

lemma solidZonal_homog_x (k : ℕ) (a x : Fin 3 → ℝ) (r : ℝ) :
    solidZonal k a (r • x) = r ^ k * solidZonal k a x := by
  unfold solidZonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
  have hdot : dot3 a (r • x) = r * dot3 a x := by
    unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsq : sqNorm3 (r • x) = r ^ 2 * sqNorm3 x := by
    unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdot, hsq, mul_pow, mul_pow, ← pow_mul]
  have hexp : r ^ (k - 2 * j) * r ^ (2 * j) = r ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj2]
  linear_combination
    (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j) * hexp

lemma solidZonal_homog_a (k : ℕ) (a x : Fin 3 → ℝ) (r : ℝ) :
    solidZonal k (r • a) x = r ^ k * solidZonal k a x := by
  unfold solidZonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
  have hdot : dot3 (r • a) x = r * dot3 a x := by
    unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hsq : sqNorm3 (r • a) = r ^ 2 * sqNorm3 a := by
    unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hdot, hsq, mul_pow, mul_pow, ← pow_mul]
  have hexp : r ^ (k - 2 * j) * r ^ (2 * j) = r ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hj2]
  linear_combination
    (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (k - 2 * j)) * (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ j) * hexp

lemma solidZonal_neg_a (k : ℕ) (a x : Fin 3 → ℝ) :
    solidZonal k (-a) x = (-1 : ℝ) ^ k * solidZonal k a x := by
  have h : (-a : Fin 3 → ℝ) = (-1 : ℝ) • a := by ext i; simp
  rw [h, solidZonal_homog_a]

lemma solidZonal_symm (k : ℕ) (a x : Fin 3 → ℝ) : solidZonal k a x = solidZonal k x a := by
  unfold solidZonal
  apply Finset.sum_congr rfl; intro j _
  have hdot : dot3 a x = dot3 x a := by unfold dot3; ring
  rw [hdot]; ring

lemma isSmoothC2_dot3 (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => dot3 a x) := by
  have h : (fun x => dot3 a x) = (fun x => a 0 * x 0 + (a 1 * x 1 + a 2 * x 2)) := by
    ext x; unfold dot3; ring
  rw [h]
  exact isSmoothC2_add (isSmoothC2_const_mul _ (isSmoothC2_coord 0))
    (isSmoothC2_add (isSmoothC2_const_mul _ (isSmoothC2_coord 1))
      (isSmoothC2_const_mul _ (isSmoothC2_coord 2)))

lemma isSmoothC2_sqNorm3 : IsSmoothC2 sqNorm3 := by
  have h : sqNorm3 = (fun x => x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2)) := by
    ext x; unfold sqNorm3; ring
  rw [h]
  exact isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 0) 2)
    (isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 1) 2)
      (isSmoothC2_pow (isSmoothC2_coord 2) 2))

lemma isSmoothC2_solidZonal (k : ℕ) (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => solidZonal k a x) := by
  unfold solidZonal
  apply isSmoothC2_sum; intro j _
  exact isSmoothC2_mul
    (isSmoothC2_mul (isSmoothC2_const_mul _ (isSmoothC2_pow (isSmoothC2_dot3 a) _))
      (isSmoothC2_const _))
    (isSmoothC2_pow isSmoothC2_sqNorm3 j)

/-- Homogeneous degree-`m` (`D + 1 ≤ m ≤ 2D`) part of `invSqrtPoly D (kernelArg a x)`. -/
noncomputable def highDegTerm (D m : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m / 2 + 1),
    if m - j ≤ D then
      binomHalf (m - j) * ((Nat.choose (m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (m - 2 * j)) * (dot3 a x) ^ (m - 2 * j) * (sqNorm3 x) ^ j
    else 0

/-- Total higher-degree (`D + 1 .. 2D`) polynomial tail of `invSqrtPoly D (kernelArg a x)`. -/
noncomputable def highDegTail (D : ℕ) (a x : Fin 3 → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc (D + 1) (2 * D), highDegTerm D m a x

lemma highDegTerm_homog_x (D m : ℕ) (a x : Fin 3 → ℝ) (r : ℝ) :
    highDegTerm D m a (r • x) = r ^ m * highDegTerm D m a x := by
  unfold highDegTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj2 : 2 * j ≤ m := by rw [Finset.mem_range] at hj; omega
  split_ifs
  · have hdot : dot3 a (r • x) = r * dot3 a x := by
      unfold dot3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    have hsq : sqNorm3 (r • x) = r ^ 2 * sqNorm3 x := by
      unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hdot, hsq, mul_pow, mul_pow, ← pow_mul]
    have hexp : r ^ (m - 2 * j) * r ^ (2 * j) = r ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hj2]
    linear_combination
      (binomHalf (m - j) * ((Nat.choose (m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (m - 2 * j)) * (dot3 a x) ^ (m - 2 * j) * (sqNorm3 x) ^ j) * hexp
  · ring

lemma isSmoothC2_highDegTerm (D m : ℕ) (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => highDegTerm D m a x) := by
  unfold highDegTerm
  apply isSmoothC2_sum; intro j _
  split_ifs
  · exact isSmoothC2_mul (isSmoothC2_const_mul _ (isSmoothC2_pow (isSmoothC2_dot3 a) _))
      (isSmoothC2_pow isSmoothC2_sqNorm3 j)
  · exact isSmoothC2_const 0

lemma isSmoothC2_highDegTail (D : ℕ) (a : Fin 3 → ℝ) : IsSmoothC2 (fun x => highDegTail D a x) := by
  unfold highDegTail
  exact isSmoothC2_sum _ _ (fun m _ => isSmoothC2_highDegTerm D m a)

/-- Exact `invSqrtPoly` split on `S²`:
    for `sqNorm3 a = 1`, `invSqrtPoly D (kernelArg a x) = (∑_{k=0}^D solidZonal k a x) + highDegTail D a x`. -/
theorem invSqrtPoly_eq_solidZonal_add_tail (D : ℕ) {a : Fin 3 → ℝ} (ha : sqNorm3 a = 1)
    (x : Fin 3 → ℝ) :
    invSqrtPoly D (kernelArg a x) =
      (∑ k ∈ Finset.range (D + 1), solidZonal k a x) + highDegTail D a x := by
  let term (p j : ℕ) : ℝ :=
    binomHalf p * ((Nat.choose p j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (p - j)) * (dot3 a x) ^ (p - j) * (sqNorm3 x) ^ j
  have hLHS : invSqrtPoly D (kernelArg a x) =
      ∑ p ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (p + 1), term p j := by
    unfold invSqrtPoly kernelArg
    apply Finset.sum_congr rfl; intro p _
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    rw [← Finset.sum_flip]
    apply Finset.sum_congr rfl; intro j hj
    have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdot : dot3 x a = dot3 a x := by unfold dot3; ring
    rw [Nat.choose_symm hjp, Nat.sub_sub_self hjp, hdot, neg_eq_neg_one_mul, mul_pow, mul_pow]
    dsimp only [term]; ring
  have hRHS : (∑ k ∈ Finset.range (D + 1), solidZonal k a x) + highDegTail D a x =
      ∑ m ∈ Finset.range (2 * D + 1), ∑ j ∈ Finset.range (m / 2 + 1),
        if m - j ≤ D then term (m - j) j else 0 := by
    have hsplit : Finset.range (2 * D + 1) = Finset.range (D + 1) ∪ Finset.Icc (D + 1) (2 * D) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (D + 1)) (Finset.Icc (D + 1) (2 * D)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    · apply Finset.sum_congr rfl; intro k hk
      have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold solidZonal
      apply Finset.sum_congr rfl; intro j _
      have hkj : k - j ≤ D := by omega
      have hsub : k - j - j = k - 2 * j := by omega
      simp only [hkj, ↓reduceIte, term, hsub, ha, one_pow, mul_one]
    · unfold highDegTail highDegTerm
      apply Finset.sum_congr rfl; intro m _
      apply Finset.sum_congr rfl; intro j _
      have hsub : m - j - j = m - 2 * j := by omega
      simp only [term, hsub]
  rw [hLHS, hRHS]
  have hS1 : (∑ p ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (p + 1), term p j) =
      ∑ q ∈ (Finset.range (D + 1)).sigma (fun p => Finset.range (p + 1)), term q.1 q.2 :=
    Finset.sum_sigma' _ _ _
  have hS2 : (∑ m ∈ Finset.range (2 * D + 1), ∑ j ∈ Finset.range (m / 2 + 1),
      if m - j ≤ D then term (m - j) j else 0) =
      ∑ q ∈ ((Finset.range (2 * D + 1)).sigma (fun m => Finset.range (m / 2 + 1))).filter
          (fun q => q.1 - q.2 ≤ D),
        term (q.1 - q.2) q.2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_sigma' (Finset.range (2 * D + 1)) (fun m => Finset.range (m / 2 + 1))
      (fun m j => if m - j ≤ D then term (m - j) j else 0)
  rw [hS1, hS2]
  refine Finset.sum_nbij'
    (fun ⟨p, j⟩ => (⟨p + j, j⟩ : Σ m : ℕ, ℕ))
    (fun ⟨m, j⟩ => (⟨m - j, j⟩ : Σ p : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨m, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h ⊢; omega
  · rintro ⟨p, j⟩ _
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
  · rintro ⟨m, j⟩ h
    simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h
    simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]; omega
  · rintro ⟨p, j⟩ _
    dsimp only; congr 1; omega

/-! ## Section 2: 3D Laplacian & Harmonicity of `solidZonal` -/

/-- The 3D Laplacian `Δ f(a) = ∑_{i=0}^2 ∂_i² f(a)`. -/
noncomputable def laplacian3D (f : (Fin 3 → ℝ) → ℝ) (a : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, hess3D f a i i

lemma laplacian3D_add {f g : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (hg : IsSmoothC2 g) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => f z + g z) a = laplacian3D f a + laplacian3D g a := by
  unfold laplacian3D
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  have hgrad : ∀ w, grad3D (fun z => f z + g z) w i = grad3D f w i + grad3D g w i := fun w =>
    ((hf.hasDeriv1 w i).add (hg.hasDeriv1 w i)).deriv
  have h2 : HasDerivAt (fun s => grad3D (fun z => f z + g z) (Function.update a i s) i)
      (hess3D f a i i + hess3D g a i i) (a i) := by
    simp_rw [hgrad]
    exact (hf.hasDeriv2 a i i).add (hg.hasDeriv2 a i i)
  unfold hess3D; simp only [Matrix.of_apply]; exact h2.deriv

lemma laplacian3D_const_mul (c : ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => c * f z) a = c * laplacian3D f a := by
  unfold laplacian3D
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hgrad : ∀ w, grad3D (fun z => c * f z) w i = c * grad3D f w i := fun w =>
    ((hf.hasDeriv1 w i).const_mul c).deriv
  have h2 : HasDerivAt (fun s => grad3D (fun z => c * f z) (Function.update a i s) i)
      (c * hess3D f a i i) (a i) := by
    simp_rw [hgrad]
    exact (hf.hasDeriv2 a i i).const_mul c
  unfold hess3D; simp only [Matrix.of_apply]; exact h2.deriv

lemma laplacian3D_sub {f g : (Fin 3 → ℝ) → ℝ} (hf : IsSmoothC2 f) (hg : IsSmoothC2 g) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => f z - g z) a = laplacian3D f a - laplacian3D g a := by
  have hfun : (fun z => f z - g z) = (fun z => f z + (-1 : ℝ) * g z) := by ext z; ring
  rw [hfun, laplacian3D_add hf (isSmoothC2_const_mul _ hg), laplacian3D_const_mul (-1 : ℝ) hg]; ring

lemma laplacian3D_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ b ∈ s, IsSmoothC2 (f b)) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => ∑ b ∈ s, f b z) a = ∑ b ∈ s, laplacian3D (f b) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold laplacian3D hess3D grad3D
    simp [deriv_const]
  | @insert b t hb ih =>
    have hfun : (fun z => ∑ c ∈ insert b t, f c z) = (fun z => f b z + ∑ c ∈ t, f c z) := by
      ext z; exact Finset.sum_insert hb
    rw [hfun, laplacian3D_add (hf b (Finset.mem_insert_self b t))
      (isSmoothC2_sum t f (fun c hc => hf c (Finset.mem_insert_of_mem hc))),
      ih (fun c hc => hf c (Finset.mem_insert_of_mem hc)), Finset.sum_insert hb]

lemma laplacian3D_dot_pow_sqNorm_pow (x : Fin 3 → ℝ) (p j : ℕ) (a : Fin 3 → ℝ) :
    laplacian3D (fun z => (dot3 z x) ^ p * (sqNorm3 z) ^ j) a =
      (p : ℝ) * ((p : ℝ) - 1) * sqNorm3 x * (dot3 a x) ^ (p - 2) * (sqNorm3 a) ^ j +
      (2 * (j : ℝ)) * (2 * (p : ℝ) + 2 * (j : ℝ) + 1) * (dot3 a x) ^ p * (sqNorm3 a) ^ (j - 1) := by
  have hdu : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      HasDerivAt (fun s => dot3 (Function.update w i s) x) (x i) (w i) := by
    intro w i; unfold dot3
    fin_cases i
    · change HasDerivAt (fun s => Function.update w 0 s 0 * x 0 + Function.update w 0 s 1 * x 1 + Function.update w 0 s 2 * x 2) (x 0) (w 0)
      have hfn : (fun s => Function.update w 0 s 0 * x 0 + Function.update w 0 s 1 * x 1 + Function.update w 0 s 2 * x 2) =
          (fun s => s * x 0 + w 1 * x 1 + w 2 * x 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact ((((hasDerivAt_id (w 0)).mul_const (x 0)).add (hasDerivAt_const (w 0) (w 1 * x 1))).add
        (hasDerivAt_const (w 0) (w 2 * x 2))).congr_deriv (by ring)
    · change HasDerivAt (fun s => Function.update w 1 s 0 * x 0 + Function.update w 1 s 1 * x 1 + Function.update w 1 s 2 * x 2) (x 1) (w 1)
      have hfn : (fun s => Function.update w 1 s 0 * x 0 + Function.update w 1 s 1 * x 1 + Function.update w 1 s 2 * x 2) =
          (fun s => w 0 * x 0 + s * x 1 + w 2 * x 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_const (w 1) (w 0 * x 0)).add ((hasDerivAt_id (w 1)).mul_const (x 1))).add
        (hasDerivAt_const (w 1) (w 2 * x 2))).congr_deriv (by ring)
    · change HasDerivAt (fun s => Function.update w 2 s 0 * x 0 + Function.update w 2 s 1 * x 1 + Function.update w 2 s 2 * x 2) (x 2) (w 2)
      have hfn : (fun s => Function.update w 2 s 0 * x 0 + Function.update w 2 s 1 * x 1 + Function.update w 2 s 2 * x 2) =
          (fun s => w 0 * x 0 + w 1 * x 1 + s * x 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_const (w 2) (w 0 * x 0)).add (hasDerivAt_const (w 2) (w 1 * x 1))).add
        ((hasDerivAt_id (w 2)).mul_const (x 2))).congr_deriv (by ring)
  have hdv : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      HasDerivAt (fun s => sqNorm3 (Function.update w i s)) (2 * w i) (w i) := by
    intro w i; unfold sqNorm3
    fin_cases i
    · change HasDerivAt (fun s => Function.update w 0 s 0 ^ 2 + Function.update w 0 s 1 ^ 2 + Function.update w 0 s 2 ^ 2) (2 * w 0) (w 0)
      have hfn : (fun s => Function.update w 0 s 0 ^ 2 + Function.update w 0 s 1 ^ 2 + Function.update w 0 s 2 ^ 2) =
          (fun s => s ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_pow 2 (w 0)).add (hasDerivAt_const (w 0) (w 1 ^ 2))).add
        (hasDerivAt_const (w 0) (w 2 ^ 2))).congr_deriv (by simp)
    · change HasDerivAt (fun s => Function.update w 1 s 0 ^ 2 + Function.update w 1 s 1 ^ 2 + Function.update w 1 s 2 ^ 2) (2 * w 1) (w 1)
      have hfn : (fun s => Function.update w 1 s 0 ^ 2 + Function.update w 1 s 1 ^ 2 + Function.update w 1 s 2 ^ 2) =
          (fun s => w 0 ^ 2 + s ^ 2 + w 2 ^ 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_const (w 1) (w 0 ^ 2)).add (hasDerivAt_pow 2 (w 1))).add
        (hasDerivAt_const (w 1) (w 2 ^ 2))).congr_deriv (by simp)
    · change HasDerivAt (fun s => Function.update w 2 s 0 ^ 2 + Function.update w 2 s 1 ^ 2 + Function.update w 2 s 2 ^ 2) (2 * w 2) (w 2)
      have hfn : (fun s => Function.update w 2 s 0 ^ 2 + Function.update w 2 s 1 ^ 2 + Function.update w 2 s 2 ^ 2) =
          (fun s => w 0 ^ 2 + w 1 ^ 2 + s ^ 2) := by ext s; simp [Function.update]
      rw [hfn]
      exact (((hasDerivAt_const (w 2) (w 0 ^ 2)).add (hasDerivAt_const (w 2) (w 1 ^ 2))).add
        (hasDerivAt_pow 2 (w 2))).congr_deriv (by simp)
  have hd_pow : ∀ (f : ℝ → ℝ) (f' t : ℝ) (n : ℕ), HasDerivAt f f' t →
      HasDerivAt (fun s => (f s) ^ n) ((n : ℝ) * (f t) ^ (n - 1) * f') t := fun f f' t n hf =>
    (hf.pow n).congr_deriv (by ring)
  have hgrad : ∀ (w : Fin 3 → ℝ) (i : Fin 3),
      grad3D (fun z => (dot3 z x) ^ p * (sqNorm3 z) ^ j) w i =
        (p : ℝ) * (dot3 w x) ^ (p - 1) * x i * (sqNorm3 w) ^ j +
        (dot3 w x) ^ p * ((j : ℝ) * (sqNorm3 w) ^ (j - 1) * (2 * w i)) := by
    intro w i
    have h1 := hd_pow (fun s => dot3 (Function.update w i s) x) (x i) (w i) p (hdu w i)
    have h2 := hd_pow (fun s => sqNorm3 (Function.update w i s)) (2 * w i) (w i) j (hdv w i)
    have hmul := h1.mul h2
    simp only [Function.update_eq_self] at hmul
    unfold grad3D; exact hmul.deriv
  have hhess : ∀ i : Fin 3,
      hess3D (fun z => (dot3 z x) ^ p * (sqNorm3 z) ^ j) a i i =
        (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (dot3 a x) ^ (p - 2) * (x i) ^ 2 * (sqNorm3 a) ^ j +
        4 * (p : ℝ) * (j : ℝ) * (dot3 a x) ^ (p - 1) * (x i * a i) * (sqNorm3 a) ^ (j - 1) +
        2 * (j : ℝ) * (dot3 a x) ^ p * (sqNorm3 a) ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (dot3 a x) ^ p * (sqNorm3 a) ^ (j - 2) * (a i) ^ 2 := by
    intro i
    unfold hess3D; simp only [Matrix.of_apply]
    simp_rw [hgrad]
    have hdu_a := hdu a i
    have hdv_a := hdv a i
    have h1a := ((hd_pow _ (x i) (a i) (p - 1) hdu_a).const_mul (p : ℝ)).mul_const (x i)
    have h1b := hd_pow _ (2 * a i) (a i) j hdv_a
    have ht1 := h1a.mul h1b
    have h2a := hd_pow _ (x i) (a i) p hdu_a
    have h2b1 := (hd_pow _ (2 * a i) (a i) (j - 1) hdv_a).const_mul (j : ℝ)
    have h2b2 : HasDerivAt (fun s => 2 * Function.update a i s i) 2 (a i) := by
      simpa [Function.update] using (hasDerivAt_id (a i)).const_mul 2
    have h2b := h2b1.mul h2b2
    have ht2 := h2a.mul h2b
    have htot := ht1.add ht2
    simp only [Function.update_eq_self] at htot
    have htot_d : deriv (fun s => (p : ℝ) * dot3 (Function.update a i s) x ^ (p - 1) * x i *
        sqNorm3 (Function.update a i s) ^ j +
        dot3 (Function.update a i s) x ^ p *
          ((j : ℝ) * sqNorm3 (Function.update a i s) ^ (j - 1) * (2 * Function.update a i s i))) (a i) = _ :=
      htot.deriv
    rw [htot_d]
    simp only [Pi.mul_apply, Function.update_eq_self]
    have hsubp : p - 1 - 1 = p - 2 := by omega
    have hsubj : j - 1 - 1 = j - 2 := by omega
    rw [hsubp, hsubj]; ring
  unfold laplacian3D
  simp_rw [hhess, Fin.sum_univ_three]
  have h1 : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = sqNorm3 x := rfl
  have h2 : x 0 * a 0 + x 1 * a 1 + x 2 * a 2 = dot3 a x := by unfold dot3; ring
  have h3 : (a 0) ^ 2 + (a 1) ^ 2 + (a 2) ^ 2 = sqNorm3 a := rfl
  have hp_cast : (p : ℝ) * ((p - 1 : ℕ) : ℝ) = (p : ℝ) * ((p : ℝ) - 1) := by
    cases p with
    | zero => simp
    | succ n => push_cast; ring
  have hpu : (p : ℝ) * (dot3 a x) ^ (p - 1) * dot3 a x = (p : ℝ) * (dot3 a x) ^ p := by
    cases p with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have hjv : (j : ℝ) * ((j - 1 : ℕ) : ℝ) * (sqNorm3 a) ^ (j - 2) * sqNorm3 a =
      (j : ℝ) * ((j : ℝ) - 1) * (sqNorm3 a) ^ (j - 1) := by
    cases j with
    | zero => simp
    | succ m =>
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel, show r + 1 + 1 - 2 = r by omega]
        push_cast; rw [pow_succ]; ring
  calc
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * dot3 a x ^ (p - 2) * x 0 ^ 2 * sqNorm3 a ^ j +
        4 * (p : ℝ) * (j : ℝ) * dot3 a x ^ (p - 1) * (x 0 * a 0) * sqNorm3 a ^ (j - 1) +
        2 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 2) * a 0 ^ 2) +
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * dot3 a x ^ (p - 2) * x 1 ^ 2 * sqNorm3 a ^ j +
        4 * (p : ℝ) * (j : ℝ) * dot3 a x ^ (p - 1) * (x 1 * a 1) * sqNorm3 a ^ (j - 1) +
        2 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 2) * a 1 ^ 2) +
      ((p : ℝ) * ((p - 1 : ℕ) : ℝ) * dot3 a x ^ (p - 2) * x 2 ^ 2 * sqNorm3 a ^ j +
        4 * (p : ℝ) * (j : ℝ) * dot3 a x ^ (p - 1) * (x 2 * a 2) * sqNorm3 a ^ (j - 1) +
        2 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * (j : ℝ) * ((j - 1 : ℕ) : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 2) * a 2 ^ 2)
      = (p : ℝ) * ((p - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * dot3 a x ^ (p - 2) * sqNorm3 a ^ j +
        4 * (j : ℝ) * ((p : ℝ) * dot3 a x ^ (p - 1) * (x 0 * a 0 + x 1 * a 1 + x 2 * a 2)) * sqNorm3 a ^ (j - 1) +
        6 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * dot3 a x ^ p * ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * sqNorm3 a ^ (j - 2) * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2)) := by
          ring
    _ = (p : ℝ) * ((p : ℝ) - 1) * sqNorm3 x * dot3 a x ^ (p - 2) * sqNorm3 a ^ j +
        4 * (j : ℝ) * ((p : ℝ) * dot3 a x ^ p) * sqNorm3 a ^ (j - 1) +
        6 * (j : ℝ) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) +
        4 * dot3 a x ^ p * ((j : ℝ) * ((j : ℝ) - 1) * sqNorm3 a ^ (j - 1)) := by
          rw [h1, h2, h3, hp_cast, hpu, hjv]
    _ = (p : ℝ) * ((p : ℝ) - 1) * sqNorm3 x * dot3 a x ^ (p - 2) * sqNorm3 a ^ j +
        2 * (j : ℝ) * (2 * (p : ℝ) + 2 * (j : ℝ) + 1) * dot3 a x ^ p * sqNorm3 a ^ (j - 1) := by
          ring

private lemma binomHalf_succ_ratio (m : ℕ) :
    binomHalf (m + 1) = ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) * binomHalf m := by
  have h := binomHalf_succ m
  have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2m2]
  push_cast at h
  linarith

/-- Exact closed form `binomHalf m = C(2m, m) / 4^m`. -/
lemma binomHalf_eq_centralBinom (m : ℕ) :
    binomHalf m = ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero => simp [binomHalf_zero]
  | succ m ih =>
    rw [binomHalf_succ_ratio, ih]
    -- `C(2m+2, m+1) * (m + 1) = (2m + 2) * (2m + 1) * C(2m, m) / (m + 1)`
    -- Use `Nat.choose_succ_succ` / factorial identity: `(m + 1) * C(2m + 2, m + 1) = 2 * (2m + 1) * C(2m, m)`
    have hnat : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
      have h1 : Nat.choose (2 * m + 2) (m + 1) * (m + 1) = (2 * m + 2) * Nat.choose (2 * m + 1) m := by
        have := Nat.add_one_mul_choose_eq (2 * m + 1) m
        linarith
      have h2 : Nat.choose (2 * m + 1) m * (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
        have hsym := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
        have hstep := Nat.add_one_mul_choose_eq (2 * m) m
        have heq1 : 2 * m + 1 - m = m + 1 := by omega
        rw [heq1] at hsym
        rw [← hsym]; linarith
      have h3 : (m + 1) * (Nat.choose (2 * m + 2) (m + 1) * (m + 1)) =
          (2 * m + 2) * (Nat.choose (2 * m + 1) m * (m + 1)) := by
        rw [h1]; ring
      rw [h2] at h3
      have h4 : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) =
          (2 * (2 * m + 1) * Nat.choose (2 * m) m) * (m + 1) := by
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this]
        have hlin : (2 * m + 2) * ((2 * m + 1) * Nat.choose (2 * m) m) =
            (2 * (2 * m + 1) * Nat.choose (2 * m) m) * (m + 1) := by ring
        linarith
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m) h4
    have hcast : ((m : ℝ) + 1) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
      have h := congrArg (fun k : ℕ => (k : ℝ)) hnat
      push_cast at h; linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2m2 : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
    have h4 : (4 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    rw [pow_succ]
    field_simp [hm1, h2m2, h4]
    linear_combination -2 * hcast

/-- 3D harmonicity of `solidZonal k · x` in the first argument. -/
theorem solidZonal_harmonic_a (k : ℕ) (a x : Fin 3 → ℝ) :
    laplacian3D (fun z => solidZonal k z x) a = 0 := by
  unfold solidZonal
  have hsmooth : ∀ j ∈ Finset.range (k / 2 + 1), IsSmoothC2 (fun z =>
      binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) := by
    intro j _
    have hfun : (fun z => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) =
        (fun z => (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) * ((dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j)) := by
      ext z; ring
    rw [hfun]
    have hdot_z : IsSmoothC2 (fun z => dot3 z x) := by
      have : (fun z => dot3 z x) = (fun z => dot3 x z) := by ext z; unfold dot3; ring
      rw [this]; exact isSmoothC2_dot3 x
    exact isSmoothC2_const_mul _ (isSmoothC2_mul (isSmoothC2_pow hdot_z _) (isSmoothC2_pow isSmoothC2_sqNorm3 j))
  rw [laplacian3D_sum _ _ hsmooth]
  let A (j : ℕ) : ℝ :=
    if 2 * (j + 1) ≤ k then
      binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * ((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1) *
        (dot3 a x) ^ (k - 2 * j - 2) * (sqNorm3 a) ^ j * (sqNorm3 x) ^ (j + 1)
    else 0
  have hterm : ∀ j ∈ Finset.range (k / 2 + 1),
      laplacian3D (fun z => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) a =
      A j - (if j = 0 then 0 else A (j - 1)) := by
    intro j hj
    have hj2 : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
    have hfun : (fun z => binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (k - 2 * j)) * (dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j * (sqNorm3 x) ^ j) =
        (fun z => (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) * ((dot3 z x) ^ (k - 2 * j) * (sqNorm3 z) ^ j)) := by
      ext z; ring
    have hdot_z : IsSmoothC2 (fun z => dot3 z x) := by
      have : (fun z => dot3 z x) = (fun z => dot3 x z) := by ext z; unfold dot3; ring
      rw [this]; exact isSmoothC2_dot3 x
    rw [hfun, laplacian3D_const_mul _ (isSmoothC2_mul (isSmoothC2_pow hdot_z _) (isSmoothC2_pow isSmoothC2_sqNorm3 j)),
        laplacian3D_dot_pow_sqNorm_pow]
    have hpart1 : (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) *
        (((k - 2 * j : ℕ) : ℝ) * (((k - 2 * j : ℕ) : ℝ) - 1) * sqNorm3 x *
          (dot3 a x) ^ (k - 2 * j - 2) * (sqNorm3 a) ^ j) = A j := by
      dsimp only [A]
      split_ifs with hle
      · rw [pow_succ]; ring
      · have hlt : k - 2 * j = 0 ∨ k - 2 * j = 1 := by omega
        rcases hlt with hlt | hlt <;> simp [hlt]
    have hpart2 : (binomHalf (k - j) * ((Nat.choose (k - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (k - 2 * j)) * (sqNorm3 x) ^ j) *
        ((2 * (j : ℝ)) * (2 * ((k - 2 * j : ℕ) : ℝ) + 2 * (j : ℝ) + 1) *
          (dot3 a x) ^ (k - 2 * j) * (sqNorm3 a) ^ (j - 1)) =
        -(if j = 0 then 0 else A (j - 1)) := by
      cases j with
      | zero => simp
      | succ r =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hr_le : 2 * (r + 1) ≤ k := hj2
        dsimp only [A]
        simp only [hr_le, ↓reduceIte]
        have hkm : k - r = (k - (r + 1)) + 1 := by omega
        have hsub2 : k - 2 * r - 2 = k - 2 * (r + 1) := by omega
        have hpow2 : (2 : ℝ) ^ (k - 2 * r) = 4 * (2 : ℝ) ^ (k - 2 * (r + 1)) := by
          rw [show k - 2 * r = (k - 2 * (r + 1)) + 2 by omega, pow_add]; ring
        set m : ℕ := k - (r + 1)
        have hchoose : ((Nat.choose (m + 1) r : ℕ) : ℝ) * ((k - 2 * r : ℕ) : ℝ) * (((k - 2 * r : ℕ) : ℝ) - 1) =
            ((Nat.choose m (r + 1) : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          have h1 : Nat.choose (m + 1) r * (m + 1 - r) = Nat.choose (m + 1) (r + 1) * (r + 1) := by
            have := Nat.choose_succ_right_eq (m + 1) r; linarith
          have h2 : Nat.choose (m + 1) (r + 1) * (m - r) = (m + 1) * Nat.choose m (r + 1) := by
            have hsym1 := Nat.choose_symm (show r + 1 ≤ m + 1 by omega)
            have hsym2 := Nat.choose_symm (show r + 1 ≤ m by omega)
            have h_eq1 : m + 1 - (r + 1) = m - r := by omega
            have h_eq2 : m - (r + 1) = m - r - 1 := by omega
            have h_eq3 : m - r - 1 + 1 = m - r := by omega
            have hstep : Nat.choose (m + 1) (m - r) * (m - r) = (m + 1) * Nat.choose m (m - r - 1) := by
              have h := Nat.add_one_mul_choose_eq m (m - r - 1)
              rw [h_eq3] at h; linarith
            rw [h_eq1] at hsym1; rw [h_eq2] at hsym2
            rw [← hsym1, hstep, hsym2]
          have hsub_a : m + 1 - r = k - 2 * r := by omega
          have hsub_b : m - r = k - 2 * r - 1 := by omega
          have hnat : Nat.choose (m + 1) r * (k - 2 * r) * (k - 2 * r - 1) =
              Nat.choose m (r + 1) * (r + 1) * (m + 1) := by
            calc Nat.choose (m + 1) r * (k - 2 * r) * (k - 2 * r - 1)
                = (Nat.choose (m + 1) r * (m + 1 - r)) * (m - r) := by rw [hsub_a, hsub_b]
              _ = (Nat.choose (m + 1) (r + 1) * (r + 1)) * (m - r) := by rw [h1]
              _ = (Nat.choose (m + 1) (r + 1) * (m - r)) * (r + 1) := by ring
              _ = ((m + 1) * Nat.choose m (r + 1)) * (r + 1) := by rw [h2]
              _ = Nat.choose m (r + 1) * (r + 1) * (m + 1) := by ring
          have hcast := congrArg (fun n : ℕ => (n : ℝ)) hnat
          have hpos : 1 ≤ k - 2 * r := by omega
          simp only [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one] at hcast
          exact hcast
        rw [hkm, binomHalf_succ_ratio m, hsub2, hpow2]
        have h2m1 : 2 * ((k - 2 * (r + 1) : ℕ) : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 = 2 * (m : ℝ) + 1 := by
          have : k - 2 * (r + 1) + (r + 1) = m := by omega
          have h := congrArg (fun n : ℕ => (n : ℝ)) this
          push_cast at h ⊢; linarith
        rw [h2m1]
        have hm1_ne : (2 : ℝ) * (m : ℝ) + 2 ≠ 0 := by positivity
        have hpow_neg : (-1 : ℝ) ^ (r + 1) = -((-1 : ℝ) ^ r) := by rw [pow_succ]; ring
        rw [hpow_neg]
        have hkey : ((2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 2)) *
            (((Nat.choose (m + 1) r : ℕ) : ℝ) * ((k - 2 * r : ℕ) : ℝ) * (((k - 2 * r : ℕ) : ℝ) - 1)) * 4 =
            ((Nat.choose m (r + 1) : ℕ) : ℝ) * (2 * ((r + 1 : ℕ) : ℝ)) * (2 * (m : ℝ) + 1) := by
          rw [hchoose]; push_cast; field_simp [hm1_ne]; ring
        linear_combination
          (binomHalf m * (-1 : ℝ) ^ r * (2 : ℝ) ^ (k - 2 * (r + 1)) *
            (dot3 a x) ^ (k - 2 * (r + 1)) * (sqNorm3 a) ^ r * (sqNorm3 x) ^ (r + 1)) * hkey
    rw [mul_add, hpart1, hpart2]; ring
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ N : ℕ, (∑ j ∈ Finset.range (N + 1), (A j - if j = 0 then 0 else A (j - 1))) = A N := by
    intro N; induction N with
    | zero => simp
    | succ n ihn => rw [Finset.sum_range_succ, ihn]; simp
  rw [htele (k / 2)]
  dsimp only [A]
  have hgt : ¬ (2 * (k / 2 + 1) ≤ k) := by omega
  simp [hgt]

/-- 3D harmonicity of `solidZonal k a ·` in the second argument. -/
theorem solidZonal_harmonic_x (k : ℕ) (a x : Fin 3 → ℝ) :
    laplacian3D (fun z => solidZonal k a z) x = 0 := by
  have hfun : (fun z => solidZonal k a z) = (fun z => solidZonal k z a) := by
    ext z; exact solidZonal_symm k a z
  rw [hfun]
  exact solidZonal_harmonic_a k x a

/-! ## Section 3: Exact Rodrigues–Legendre Match `solidZonal n e3 = R^n P_n(u)` -/

/-- Iterated derivative of a monomial `X^m`. -/
lemma iterate_derivative_X_pow (m : ℕ) :
    ∀ k : ℕ, Polynomial.derivative^[k] (X ^ m : ℝ[X]) =
      if k ≤ m then C ((m.descFactorial k : ℕ) : ℝ) * X ^ (m - k) else 0
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_X_pow m k]
    by_cases hk1 : k + 1 ≤ m
    · have hk : k ≤ m := by omega
      simp only [hk, hk1, ↓reduceIte, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, ← mul_assoc, ← map_mul]
      have hsub : m - k - 1 = m - (k + 1) := by omega
      rw [hsub]
      congr 2
      have hdf : m.descFactorial (k + 1) = (m - k) * m.descFactorial k :=
        Nat.descFactorial_succ m k
      rw [hdf, Nat.cast_mul]; ring
    · simp only [hk1, ↓reduceIte]
      by_cases hk : k ≤ m
      · simp only [hk, ↓reduceIte, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        have hmk : m - k = 0 := by omega
        simp [hmk]
      · simp [hk]

/-- Iterated derivative distributes over finite sums of polynomials. -/
lemma iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    Polynomial.derivative^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.derivative^[k] (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    apply Finset.sum_congr rfl; intro i _
    exact (Function.iterate_succ_apply' Polynomial.derivative k (f i)).symm

/-- Exact monomial expansion of the Rodrigues Legendre polynomial `legendrePoly n`. -/
theorem legendrePoly_eval_explicit (n : ℕ) (t : ℝ) :
    (legendrePoly n).eval t =
      ∑ j ∈ Finset.range (n / 2 + 1),
        binomHalf (n - j) * ((Nat.choose (n - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (n - 2 * j)) * t ^ (n - 2 * j) := by
  unfold legendrePoly rodriguesBase
  -- Expand `(X^2 - 1)^n = ∑ j ≤ n, C ((-1)^j * C(n, j)) * X^(2*(n - j))`
  have hexp : ((X ^ 2 - 1 : ℝ[X]) ^ n) =
      ∑ j ∈ Finset.range (n + 1), C (((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ)) * X ^ (2 * (n - j)) := by
    rw [sub_eq_add_neg, add_pow, ← Finset.sum_flip]
    apply Finset.sum_congr rfl; intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.choose_symm hjn, Nat.sub_sub_self hjn, ← pow_mul]
    have hneg : (-1 : ℝ[X]) ^ j = C ((-1 : ℝ) ^ j) := by simp
    have hch : ((Nat.choose n j : ℕ) : ℝ[X]) = C (Nat.choose n j : ℝ) := by simp
    rw [hneg, hch, map_mul]
    ring
  rw [hexp, iterate_derivative_sum]
  simp_rw [iterate_derivative_C_mul, iterate_derivative_X_pow]
  rw [Polynomial.eval_mul, Polynomial.eval_C,
      show ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]), (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t from
        fun s f => map_sum (Polynomial.evalRingHom t) f s, Finset.mul_sum]
  -- Drop terms with `n > 2*(n - j)`, i.e. `j > n / 2`
  have hdrop : (∑ j ∈ Finset.range (n + 1),
      (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
        (C (((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ)) *
          if n ≤ 2 * (n - j) then C ((((2 * (n - j)).descFactorial n : ℕ) : ℝ)) * X ^ (2 * (n - j) - n) else 0).eval t) =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
          (((-1 : ℝ) ^ j) * (Nat.choose n j : ℝ) *
            ((((2 * (n - j)).descFactorial n : ℕ) : ℝ)) * t ^ (n - 2 * j)) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n / 2 + 1 ≤ n + 1))]
    · apply Finset.sum_congr rfl; intro j hj
      have hj2 : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
      have hle : n ≤ 2 * (n - j) := by omega
      have hsub : 2 * (n - j) - n = n - 2 * j := by omega
      simp only [hle, ↓reduceIte, hsub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      ring
    · intro j hj1 hj2
      rw [Finset.mem_range] at hj1 hj2
      have hnot : ¬ (n ≤ 2 * (n - j)) := by omega
      simp [hnot]
  rw [hdrop]
  apply Finset.sum_congr rfl; intro j hj
  have hj2 : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
  have hjn : j ≤ n := by omega
  -- Match coefficients via exact factorial identity!
  rw [binomHalf_eq_centralBinom (n - j)]
  -- Need: `(1 / (2^n * n!)) * C(n, j) * descFactorial (2*(n-j)) n = C(2*(n-j), n-j) / 4^(n-j) * C(n-j, j) * 2^(n-2j)`
  have hdesc_fact : ∀ (a b : ℕ), b ≤ a → a.descFactorial b * Nat.factorial (a - b) = Nat.factorial a := by
    intro a b
    induction b with
    | zero => intro _; simp
    | succ b ih =>
      intro hb
      rw [Nat.descFactorial_succ]
      have hsub : a - b = (a - (b + 1)) + 1 := by omega
      have hfac : (a - b) * Nat.factorial (a - (b + 1)) = Nat.factorial (a - b) := by
        conv_rhs => rw [hsub, Nat.factorial_succ]
        rw [← hsub]
      calc (a - b) * a.descFactorial b * Nat.factorial (a - (b + 1))
          = a.descFactorial b * ((a - b) * Nat.factorial (a - (b + 1))) := by ring
        _ = a.descFactorial b * Nat.factorial (a - b) := by rw [hfac]
        _ = Nat.factorial a := ih (by omega)
  have hfact_final :
      Nat.choose n j * (2 * (n - j)).descFactorial n =
      Nat.choose (2 * (n - j)) (n - j) * Nat.choose (n - j) j * Nat.factorial n := by
    have h1 : Nat.choose n j * Nat.factorial j * Nat.factorial (n - j) = Nat.factorial n :=
      Nat.choose_mul_factorial_mul_factorial hjn
    have h2 : Nat.choose (n - j) j * Nat.factorial j * Nat.factorial (n - 2 * j) = Nat.factorial (n - j) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ n - j by omega)
      have hsub : n - j - j = n - 2 * j := by omega
      rwa [hsub] at h
    have h3 : Nat.choose (2 * (n - j)) (n - j) * Nat.factorial (n - j) * Nat.factorial (n - j) =
        Nat.factorial (2 * (n - j)) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show n - j ≤ 2 * (n - j) by omega)
      have hsub : 2 * (n - j) - (n - j) = n - j := by omega
      rwa [hsub] at h
    have h4 : (2 * (n - j)).descFactorial n * Nat.factorial (n - 2 * j) = Nat.factorial (2 * (n - j)) := by
      have h := hdesc_fact (2 * (n - j)) n (by omega)
      have hsub : 2 * (n - j) - n = n - 2 * j := by omega
      rwa [hsub] at h
    have hpos : 0 < Nat.factorial j * Nat.factorial (n - j) * Nat.factorial (n - 2 * j) :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc Nat.choose n j * (2 * (n - j)).descFactorial n *
          (Nat.factorial j * Nat.factorial (n - j) * Nat.factorial (n - 2 * j))
        = (Nat.choose n j * Nat.factorial j * Nat.factorial (n - j)) *
          ((2 * (n - j)).descFactorial n * Nat.factorial (n - 2 * j)) := by ring
      _ = Nat.factorial n * Nat.factorial (2 * (n - j)) := by rw [h1, h4]
      _ = Nat.factorial n * (Nat.choose (2 * (n - j)) (n - j) * Nat.factorial (n - j) * Nat.factorial (n - j)) := by
          rw [← h3]
      _ = Nat.choose (2 * (n - j)) (n - j) * Nat.factorial n * Nat.factorial (n - j) * Nat.factorial (n - j) := by
          ring
      _ = Nat.choose (2 * (n - j)) (n - j) * Nat.factorial n * Nat.factorial (n - j) *
          (Nat.choose (n - j) j * Nat.factorial j * Nat.factorial (n - 2 * j)) := by rw [← h2]
      _ = Nat.choose (2 * (n - j)) (n - j) * Nat.choose (n - j) j * Nat.factorial n *
          (Nat.factorial j * Nat.factorial (n - j) * Nat.factorial (n - 2 * j)) := by ring
  have hcast : ((Nat.choose n j : ℕ) : ℝ) * (((2 * (n - j)).descFactorial n : ℕ) : ℝ) =
      ((Nat.choose (2 * (n - j)) (n - j) : ℕ) : ℝ) * ((Nat.choose (n - j) j : ℕ) : ℝ) *
        (Nat.factorial n : ℝ) := by
    exact_mod_cast hfact_final
  have hpow24 : (4 : ℝ) ^ (n - j) = (2 : ℝ) ^ n * (2 : ℝ) ^ (n - 2 * j) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
    congr 1; omega
  have hden1 : (2 : ℝ) ^ n * (Nat.factorial n : ℝ) ≠ 0 := two_pow_mul_fact_ne_zero n
  have hden2 : (4 : ℝ) ^ (n - j) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hcoeff_eq :
      (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) * (((Nat.choose n j : ℕ) : ℝ) *
        (((2 * (n - j)).descFactorial n : ℕ) : ℝ)) =
      ((Nat.choose (2 * (n - j)) (n - j) : ℕ) : ℝ) / (4 : ℝ) ^ (n - j) *
        ((Nat.choose (n - j) j : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2 * j) := by
    rw [hcast, hpow24]
    have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2nj : (2 : ℝ) ^ (n - 2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [h2n, h2nj, hfn]
  linear_combination ((-1 : ℝ) ^ j * t ^ (n - 2 * j)) * hcoeff_eq

/-- Exact evaluation `P_n(1) = 1` for every `n : ℕ`. -/
theorem legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  induction n with
  | zero => unfold legendrePoly rodriguesBase; simp
  | succ n ih =>
    have hid := congrArg (fun p : ℝ[X] => p.eval 1) (legendrePoly_interlacing_identity n)
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow, sub_self,
      zero_mul, one_mul] at hid
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hdiff : (legendrePoly n).eval 1 - (legendrePoly (n + 1)).eval 1 = 0 :=
      (mul_eq_zero.mp hid.symm).resolve_left hn1
    linarith

/-- Exact spherical-polar relation `solidZonal n e3 x = R^n * P_n(u)` whenever
    `x 2 = R * u` and `sqNorm3 x = R^2` (valid for ALL `R, u ∈ ℝ`). -/
theorem solidZonal_e3_of_sqNorm (n : ℕ) (x : Fin 3 → ℝ) (R u : ℝ)
    (hz : x 2 = R * u) (hr : sqNorm3 x = R ^ 2) :
    solidZonal n e3 x = R ^ n * (legendrePoly n).eval u := by
  rw [legendrePoly_eval_explicit, Finset.mul_sum]
  unfold solidZonal
  apply Finset.sum_congr rfl; intro j hj
  have hj2 : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
  rw [dot3_e3, sqNorm3_e3, one_pow, mul_one, hz, hr, mul_pow, ← pow_mul]
  have hexp : R ^ (n - 2 * j) * R ^ (2 * j) = R ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hj2]
  linear_combination
    (binomHalf (n - j) * ((Nat.choose (n - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
      ((2 : ℝ) ^ (n - 2 * j)) * u ^ (n - 2 * j)) * hexp

/-- On the `z`-axis `(0, 0, z)`, `solidZonal n e3 ![0, 0, z] = z^n`. -/
lemma solidZonal_e3_zaxis (n : ℕ) (z : ℝ) :
    solidZonal n e3 ![0, 0, z] = z ^ n := by
  have hz : (![0, 0, z] : Fin 3 → ℝ) 2 = z * 1 := by simp
  have hr : sqNorm3 ![0, 0, z] = z ^ 2 := by unfold sqNorm3; simp
  rw [solidZonal_e3_of_sqNorm n _ z 1 hz hr, legendrePoly_eval_one, mul_one]

/-- Exact value of `P_{2m}(0) = (-1)^m * binomHalf m`. -/
lemma legendrePoly_even_eval_zero (m : ℕ) :
    (legendrePoly (2 * m)).eval 0 = (-1 : ℝ) ^ m * binomHalf m := by
  rw [legendrePoly_eval_explicit]
  have hmem : m ∈ Finset.range (2 * m / 2 + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single m]
  · simp [show 2 * m - 2 * m = 0 by omega, show 2 * m - m = m by omega]; ring
  · intro j hj hne
    rw [Finset.mem_range] at hj
    have hpos : 0 < 2 * m - 2 * j := by omega
    rw [zero_pow (Nat.ne_of_gt hpos), mul_zero]
  · intro hnot; exact absurd hmem hnot

lemma legendrePoly_even_eval_zero_ne (m : ℕ) :
    (legendrePoly (2 * m)).eval 0 ≠ 0 := by
  rw [legendrePoly_even_eval_zero]
  exact mul_ne_zero (pow_ne_zero m (by norm_num)) (ne_of_gt (binomHalf_pos m))

/-- On the equatorial plane `z = 0`, `solidZonal (2m) e3 ![x, y, 0] = P_{2m}(0) * (x^2 + y^2)^m`. -/
lemma solidZonal_e3_equator (m : ℕ) (x y : ℝ) :
    solidZonal (2 * m) e3 ![x, y, 0] = (legendrePoly (2 * m)).eval 0 * (x ^ 2 + y ^ 2) ^ m := by
  unfold solidZonal
  have hmem : m ∈ Finset.range (2 * m / 2 + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single m]
  · rw [dot3_e3, sqNorm3_e3, one_pow, mul_one, legendrePoly_even_eval_zero]
    have hsq : sqNorm3 ![x, y, 0] = x ^ 2 + y ^ 2 := by unfold sqNorm3; simp
    rw [hsq, show 2 * m - 2 * m = 0 by omega, show 2 * m - m = m by omega, pow_zero, Nat.choose_self]
    simp only [Nat.cast_one, mul_one]
    ring
  · intro j hj hne
    rw [Finset.mem_range] at hj
    have hpos : 0 < 2 * m - 2 * j := by omega
    rw [dot3_e3]
    simp [zero_pow (Nat.ne_of_gt hpos)]
  · intro hnot; exact absurd hmem hnot

/-- For any unit vector `a` with `a 2 = 0`, `solidZonal (2m) a e3 = P_{2m}(0)`. -/
lemma solidZonal_equatorial_unit_e3 (m : ℕ) {a : Fin 3 → ℝ} (ha : sqNorm3 a = 1) (ha2 : a 2 = 0) :
    solidZonal (2 * m) a e3 = (legendrePoly (2 * m)).eval 0 := by
  rw [solidZonal_symm]
  have h1 : a = ![a 0, a 1, 0] := by
    ext i; fin_cases i <;> simp [ha2]
  rw [h1, solidZonal_e3_equator]
  have hsq : a 0 ^ 2 + a 1 ^ 2 = 1 := by
    unfold sqNorm3 at ha; rw [ha2] at ha; linarith
  rw [hsq, one_pow, mul_one]

/-! ## Section 4: Axisymmetric Harmonic Uniqueness & Regular `M`-gon Multipole Projection -/

/-- Unit vector at vertex `k` of the equatorial regular `M`-gon. -/
noncomputable def eRing (M : ℕ) (k : Fin M) : Fin 3 → ℝ :=
  ![Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ)),
    Real.sin (2 * Real.pi * (k.val : ℝ) / (M : ℝ)), 0]

lemma sqNorm3_eRing (M : ℕ) (k : Fin M) : sqNorm3 (eRing M k) = 1 := by
  unfold sqNorm3 eRing
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, sq, mul_zero, add_zero]
  have h := Real.cos_sq_add_sin_sq (2 * Real.pi * (k.val : ℝ) / (M : ℝ))
  rw [sq, sq] at h; exact h

lemma eRing_z_zero (M : ℕ) (k : Fin M) : eRing M k 2 = 0 := by
  unfold eRing; simp

/-- Integer-frequency DFT sum over a regular `M`-gon: equals `M` if `M ∣ m` and `0` otherwise. -/
lemma ring_dft_int (M : ℕ) (hM : 0 < M) (m : ℤ) :
    ∑ k ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (M : ℂ)) =
    if (M : ℤ) ∣ m then (M : ℂ) else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hterm : ∀ k : ℕ,
        Complex.exp (2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) * (k : ℂ) / (M : ℂ)) = 1 := by
      intro k
      have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
      have harg : 2 * ↑Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) * (k : ℂ) / (M : ℂ) =
          ((q * (k : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [hM0]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp_rw [hterm]
    simp
  · -- Reduce to `m ≥ 0` or `m < 0` via complex conjugation + `ring_dft_cancellation`!
    by_cases hm : 0 ≤ m
    · lift m to ℕ using hm
      have hndvd : ¬ (M ∣ m) := fun h => hdvd (Int.ofNat_dvd.mpr h)
      simpa using ring_dft_cancellation M hM m hndvd
    · have hpos : 0 < -m := by omega
      lift (-m) to ℕ using (le_of_lt hpos) with n hn
      have hm_eq : m = -(n : ℤ) := by omega
      have hndvd : ¬ (M ∣ n) := by
        intro h; apply hdvd
        rw [hm_eq]; exact dvd_neg.mpr (Int.ofNat_dvd.mpr h)
      have h0 := ring_dft_cancellation M hM n hndvd
      have hconj := congrArg (starRingEnd ℂ) h0
      simp only [map_sum, map_zero] at hconj
      rw [← hconj]
      apply Finset.sum_congr rfl; intro k _
      rw [hm_eq, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_natCast, Int.cast_neg, Int.cast_natCast]
      ring

/-- Complex binomial expansion of `(dot3 (eRing M k) x)^p`. -/
lemma dot3_eRing_pow_complex (M : ℕ) (k : Fin M) (x : Fin 3 → ℝ) (p : ℕ) :
    ((dot3 (eRing M k) x ^ p : ℝ) : ℂ) =
      (1 / (2 : ℂ) ^ p) *
        ∑ r ∈ Finset.range (p + 1),
          ((Nat.choose p r : ℕ) : ℂ) *
            (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (p - r)) *
            (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r) *
            Complex.exp (2 * Real.pi * Complex.I * ((2 * (r : ℤ) - (p : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (M : ℂ)) := by
  let θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (M : ℝ)
  let w : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  let wb : ℂ := (x 0 : ℂ) - Complex.I * (x 1 : ℂ)
  have h1 : ((dot3 (eRing M k) x : ℝ) : ℂ) =
      (w * Complex.exp (-(Complex.I * (θ : ℂ))) + wb * Complex.exp (Complex.I * (θ : ℂ))) / 2 := by
    unfold dot3 eRing
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_mul, add_zero]
    have he1 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have he2 : Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      have harg : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [he1, he2]
    dsimp only [w, wb]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hθ : 2 * Real.pi * (k.val : ℝ) / (M : ℝ) = θ := rfl
    rw [hθ, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
    linear_combination ((x 1 : ℂ) * (Real.sin θ : ℂ)) * hI2
  rw [Complex.ofReal_pow, h1, div_pow, add_pow, div_eq_mul_inv, mul_comm, ← one_div]
  congr 1
  rw [← Finset.sum_flip]
  apply Finset.sum_congr rfl; intro r hr
  have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Nat.choose_symm hrp, Nat.sub_sub_self hrp, mul_pow, mul_pow,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have hexp_mul :
      Complex.exp (((p - r : ℕ) : ℂ) * -(Complex.I * (θ : ℂ))) *
        Complex.exp ((r : ℂ) * (Complex.I * (θ : ℂ))) =
      Complex.exp (2 * ↑Real.pi * Complex.I * ((2 * (r : ℤ) - (p : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (M : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp only [θ]
    have hsub : ((p - r : ℕ) : ℂ) = (p : ℂ) - (r : ℂ) := Nat.cast_sub hrp
    rw [hsub]
    push_cast; ring
  calc w ^ (p - r) * Complex.exp (((p - r : ℕ) : ℂ) * -(Complex.I * (θ : ℂ))) *
        (wb ^ r * Complex.exp ((r : ℂ) * (Complex.I * (θ : ℂ)))) * ((Nat.choose p r : ℕ) : ℂ)
      = ((Nat.choose p r : ℕ) : ℂ) * w ^ (p - r) * wb ^ r *
        (Complex.exp (((p - r : ℕ) : ℂ) * -(Complex.I * (θ : ℂ))) *
          Complex.exp ((r : ℂ) * (Complex.I * (θ : ℂ)))) := by ring
    _ = ((Nat.choose p r : ℕ) : ℂ) * (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (p - r)) *
        (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ((2 * (r : ℤ) - (p : ℤ) : ℤ) : ℂ) * (k.val : ℂ) / (M : ℂ)) := by
        rw [hexp_mul]

set_option maxHeartbeats 400000 in
/-- Sum of `(dot3 (eRing M k) x)^p` over the regular `M`-gon in complex form. -/
lemma sum_dot3_eRing_pow_complex (M : ℕ) (hM : 0 < M) (x : Fin 3 → ℝ) (p : ℕ) :
    ((∑ k : Fin M, dot3 (eRing M k) x ^ p : ℝ) : ℂ) =
      (1 / (2 : ℂ) ^ p) *
        ∑ r ∈ Finset.range (p + 1),
          ((Nat.choose p r : ℕ) : ℂ) *
            (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (p - r)) *
            (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r) *
            (if (M : ℤ) ∣ (2 * (r : ℤ) - (p : ℤ)) then (M : ℂ) else 0) := by
  let coeff (r : ℕ) : ℂ :=
    ((Nat.choose p r : ℕ) : ℂ) *
      (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (p - r)) *
      (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r)
  let phase (r : ℕ) (k : ℕ) : ℂ :=
    Complex.exp (2 * ↑Real.pi * Complex.I * ((2 * (r : ℤ) - (p : ℤ) : ℤ) : ℂ) * (k : ℂ) / (M : ℂ))
  have hstep1 : ((∑ k : Fin M, dot3 (eRing M k) x ^ p : ℝ) : ℂ) =
      ∑ k : Fin M, (1 / (2 : ℂ) ^ p) * ∑ r ∈ Finset.range (p + 1), coeff r * phase r k.val := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun k _ => dot3_eRing_pow_complex M k x p)
  rw [hstep1, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl; intro r _
  rw [← Finset.mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (phase r) M]
  exact ring_dft_int M hM (2 * (r : ℤ) - (p : ℤ))

/-- **Ring Projection (Odd degrees `n < M`)**:
    for any `M ≥ 1` and odd `n < M`, the regular `M`-gon sum of `solidZonal n` vanishes identically! -/
theorem ring_sum_solidZonal_odd (M : ℕ) (hM : 0 < M) (n : ℕ) (hn_lt : n < M) (hn_odd : Odd n)
    (x : Fin 3 → ℝ) :
    ∑ k : Fin M, solidZonal n (eRing M k) x = 0 := by
  unfold solidZonal
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero; intro j hj
  have hj2 : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
  have hpull : (∑ k : Fin M,
      binomHalf (n - j) * ((Nat.choose (n - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (n - 2 * j)) * (dot3 (eRing M k) x) ^ (n - 2 * j) *
        (sqNorm3 (eRing M k)) ^ j * (sqNorm3 x) ^ j) =
      (binomHalf (n - j) * ((Nat.choose (n - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
        ((2 : ℝ) ^ (n - 2 * j)) * (sqNorm3 x) ^ j) *
      (∑ k : Fin M, (dot3 (eRing M k) x) ^ (n - 2 * j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [sqNorm3_eRing, one_pow, mul_one]; ring
  rw [hpull]
  suffices h0 : ∑ k : Fin M, (dot3 (eRing M k) x) ^ (n - 2 * j) = 0 by rw [h0, mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, sum_dot3_eRing_pow_complex M hM x (n - 2 * j)]
  suffices hsum0 : (∑ r ∈ Finset.range (n - 2 * j + 1),
      ((Nat.choose (n - 2 * j) r : ℕ) : ℂ) *
        (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (n - 2 * j - r)) *
        (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r) *
        (if (M : ℤ) ∣ (2 * (r : ℤ) - ((n - 2 * j : ℕ) : ℤ)) then (M : ℂ) else 0)) = 0 by
    rw [hsum0, mul_zero]
  apply Finset.sum_eq_zero; intro r hr
  rw [Finset.mem_range] at hr
  have hndvd : ¬ ((M : ℤ) ∣ (2 * (r : ℤ) - ((n - 2 * j : ℕ) : ℤ))) := by
    rintro ⟨q, hq⟩
    rcases hn_odd with ⟨t, rfl⟩
    have hne0 : 2 * (r : ℤ) - ((2 * t + 1 - 2 * j : ℕ) : ℤ) ≠ 0 := by omega
    have habs_lt : |2 * (r : ℤ) - ((2 * t + 1 - 2 * j : ℕ) : ℤ)| < (M : ℤ) := by
      rw [abs_lt]; omega
    have hq_ne : q ≠ 0 := by intro hq0; subst hq0; simp at hq; exact hne0 hq
    have hq_ge : 1 ≤ |q| := Int.one_le_abs hq_ne
    have hge : (M : ℤ) ≤ |(M : ℤ) * q| := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
      nlinarith
    rw [← hq] at hge; linarith
  simp [hndvd]

/-- **Ring Projection (Degree `n = M`, `M ≥ 3` odd)**:
    `∑ k : Fin M, solidZonal M (eRing M k) x = M * ringSectoralCoeff M * sectoralH M (x 0) (x 1) (x 2)`! -/
theorem ring_sum_solidZonal_M (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) (x : Fin 3 → ℝ) :
    ∑ k : Fin M, solidZonal M (eRing M k) x =
      (M : ℝ) * ringSectoralCoeff M * sectoralH M (x 0) (x 1) (x 2) := by
  unfold solidZonal
  rw [Finset.sum_comm]
  -- Every term `j ≥ 1` has `p = M - 2j < M` odd, so vanishes identically; only `j = 0` survives!
  have h0_mem : 0 ∈ Finset.range (M / 2 + 1) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single 0]
  · -- `j = 0` term:
    have hpull : (∑ k : Fin M,
        binomHalf (M - 0) * ((Nat.choose (M - 0) 0 : ℕ) : ℝ) * ((-1 : ℝ) ^ 0) *
          ((2 : ℝ) ^ (M - 2 * 0)) * (dot3 (eRing M k) x) ^ (M - 2 * 0) *
          (sqNorm3 (eRing M k)) ^ 0 * (sqNorm3 x) ^ 0) =
        binomHalf M * (2 : ℝ) ^ M * ∑ k : Fin M, (dot3 (eRing M k) x) ^ M := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; simp
    rw [hpull]
    -- Compute `∑ k : Fin M, (dot3 (eRing M k) x)^M` via complex formula: only `r = 0` and `r = M` survive!
    have hsum_eq : ∑ k : Fin M, (dot3 (eRing M k) x) ^ M =
        (M : ℝ) * 2 / (2 : ℝ) ^ M * sectoralH M (x 0) (x 1) (x 2) := by
      apply Complex.ofReal_injective
      rw [sum_dot3_eRing_pow_complex M (by omega) x M]
      have hr0_mem : 0 ∈ Finset.range (M + 1) := by rw [Finset.mem_range]; omega
      have hrM_mem : M ∈ Finset.range (M + 1) := by rw [Finset.mem_range]; omega
      have hterm_zero : ∀ r ∈ Finset.range (M + 1), r ≠ 0 → r ≠ M →
          ((Nat.choose M r : ℕ) : ℂ) *
            (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (M - r)) *
            (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r) *
            (if (M : ℤ) ∣ (2 * (r : ℤ) - (M : ℤ)) then (M : ℂ) else 0) = 0 := by
        intro r hr hne0 hneM
        rw [Finset.mem_range] at hr
        have hndvd : ¬ ((M : ℤ) ∣ (2 * (r : ℤ) - (M : ℤ))) := by
          rintro ⟨q, hq⟩
          rcases hodd with ⟨t, rfl⟩
          have hne_z : 2 * (r : ℤ) - ((2 * t + 1 : ℕ) : ℤ) ≠ 0 := by omega
          have habs_lt : |2 * (r : ℤ) - ((2 * t + 1 : ℕ) : ℤ)| < ((2 * t + 1 : ℕ) : ℤ) := by
            rw [abs_lt]; omega
          have hq_ne : q ≠ 0 := by intro hq0; subst hq0; simp at hq; exact hne_z hq
          have hq_ge : 1 ≤ |q| := Int.one_le_abs hq_ne
          have hge : ((2 * t + 1 : ℕ) : ℤ) ≤ |((2 * t + 1 : ℕ) : ℤ) * q| := by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]; nlinarith
          rw [← hq] at hge; linarith
        simp [hndvd]
      have hsub : ({0, M} : Finset ℕ) ⊆ Finset.range (M + 1) := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hsub (fun r hr hnot =>
        hterm_zero r hr (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])))]
      rw [Finset.sum_pair (by omega : 0 ≠ M)]
      have hd0 : (M : ℤ) ∣ (2 * (0 : ℤ) - (M : ℤ)) := ⟨-1, by ring⟩
      have hdM : (M : ℤ) ∣ (2 * (M : ℤ) - (M : ℤ)) := ⟨1, by ring⟩
      simp only [Nat.cast_zero, hd0, hdM, ↓reduceIte, Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero,
        Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
      let w : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
      have hconj : (x 0 : ℂ) - Complex.I * (x 1 : ℂ) = starRingEnd ℂ w := by
        dsimp only [w]
        rw [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
        ring
      have hadd_re : w ^ M + (starRingEnd ℂ w) ^ M = 2 * ((w ^ M).re : ℂ) := by
        rw [← map_pow, Complex.add_conj]
        push_cast; ring
      change (1 / (2 : ℂ) ^ M) * (w ^ M * (M : ℂ) + ((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ M * (M : ℂ)) = _
      rw [hconj, ← add_mul, hadd_re]
      unfold sectoralH
      push_cast; ring
    rw [hsum_eq, binomHalf_eq_centralBinom]
    unfold ringSectoralCoeff
    have h2M : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
    have h4M : (4 : ℝ) ^ M ≠ 0 := pow_ne_zero M (by norm_num)
    field_simp [h2M, h4M]
  · -- `j ≥ 1` terms vanish:
    intro j hj hj0
    rw [Finset.mem_range] at hj
    have hpull : (∑ k : Fin M,
        binomHalf (M - j) * ((Nat.choose (M - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (M - 2 * j)) * (dot3 (eRing M k) x) ^ (M - 2 * j) *
          (sqNorm3 (eRing M k)) ^ j * (sqNorm3 x) ^ j) =
        (binomHalf (M - j) * ((Nat.choose (M - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (M - 2 * j)) * (sqNorm3 x) ^ j) *
        (∑ k : Fin M, (dot3 (eRing M k) x) ^ (M - 2 * j)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [sqNorm3_eRing, one_pow, mul_one]; ring
    rw [hpull]
    suffices h0 : ∑ k : Fin M, (dot3 (eRing M k) x) ^ (M - 2 * j) = 0 by rw [h0, mul_zero]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_zero, sum_dot3_eRing_pow_complex M (by omega) x (M - 2 * j)]
    suffices hsum0 : (∑ r ∈ Finset.range (M - 2 * j + 1),
        ((Nat.choose (M - 2 * j) r : ℕ) : ℂ) *
          (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ (M - 2 * j - r)) *
          (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ r) *
          (if (M : ℤ) ∣ (2 * (r : ℤ) - ((M - 2 * j : ℕ) : ℤ)) then (M : ℂ) else 0)) = 0 by
      rw [hsum0, mul_zero]
    apply Finset.sum_eq_zero; intro r hr
    rw [Finset.mem_range] at hr
    have hndvd : ¬ ((M : ℤ) ∣ (2 * (r : ℤ) - ((M - 2 * j : ℕ) : ℤ))) := by
      rintro ⟨q, hq⟩
      rcases hodd with ⟨t, rfl⟩
      have hne0 : 2 * (r : ℤ) - ((2 * t + 1 - 2 * j : ℕ) : ℤ) ≠ 0 := by omega
      have habs_lt : |2 * (r : ℤ) - ((2 * t + 1 - 2 * j : ℕ) : ℤ)| < ((2 * t + 1 : ℕ) : ℤ) := by
        rw [abs_lt]; omega
      have hq_ne : q ≠ 0 := by intro hq0; subst hq0; simp at hq; exact hne0 hq
      have hq_ge : 1 ≤ |q| := Int.one_le_abs hq_ne
      have hge : ((2 * t + 1 : ℕ) : ℤ) ≤ |((2 * t + 1 : ℕ) : ℤ) * q| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]; nlinarith
      rw [← hq] at hge; linarith
    simp [hndvd]
  · intro hnot; exact absurd h0_mem hnot

/-- Helper: Laplacian of `(x₀² + x₁²)^s * (x₂²)^t`. -/
private lemma laplacian3D_cyl_monomial (s t : ℕ) (x : Fin 3 → ℝ) :
    laplacian3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) x =
      (4 * (s : ℝ) ^ 2) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) * (x 2 ^ 2) ^ t +
      ((2 * (t : ℝ)) * (2 * (t : ℝ) - 1)) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (t - 1) := by
  have hd_pow : ∀ (f : ℝ → ℝ) (f' u : ℝ) (n : ℕ), HasDerivAt f f' u →
      HasDerivAt (fun r => (f r) ^ n) ((n : ℝ) * (f u) ^ (n - 1) * f') u := fun f f' u n hf =>
    (hf.pow n).congr_deriv (by ring)
  -- Coordinate 0:
  have h0_1 : ∀ w : Fin 3 → ℝ, grad3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) w 0 =
      (2 * (s : ℝ) * (w 0 ^ 2 + w 1 ^ 2) ^ (s - 1) * w 0) * (w 2 ^ 2) ^ t := by
    intro w; unfold grad3D
    have hfn : (fun r => (Function.update w 0 r 0 ^ 2 + Function.update w 0 r 1 ^ 2) ^ s *
        (Function.update w 0 r 2 ^ 2) ^ t) =
        (fun r => (r ^ 2 + w 1 ^ 2) ^ s * (w 2 ^ 2) ^ t) := by ext r; simp [Function.update]
    rw [hfn]
    have hbase : HasDerivAt (fun r => r ^ 2 + w 1 ^ 2) (2 * w 0) (w 0) :=
      ((hasDerivAt_pow 2 (w 0)).add (hasDerivAt_const (w 0) (w 1 ^ 2))).congr_deriv (by simp)
    have hp := (hd_pow _ (2 * w 0) (w 0) s hbase).mul_const ((w 2 ^ 2) ^ t)
    rw [hp.deriv]; ring
  have h0_2 : hess3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) x 0 0 =
      (2 * (s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) +
       4 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 2) * x 0 ^ 2) * (x 2 ^ 2) ^ t := by
    unfold hess3D; simp only [Matrix.of_apply]; simp_rw [h0_1]
    have hfn : (fun r => 2 * (s : ℝ) * (Function.update x 0 r 0 ^ 2 + Function.update x 0 r 1 ^ 2) ^ (s - 1) *
        Function.update x 0 r 0 * (Function.update x 0 r 2 ^ 2) ^ t) =
        (fun r => (2 * (s : ℝ) * (x 2 ^ 2) ^ t) * ((r ^ 2 + x 1 ^ 2) ^ (s - 1) * r)) := by
      ext r; simp [Function.update]; ring
    rw [hfn]
    have hbase : HasDerivAt (fun r => r ^ 2 + x 1 ^ 2) (2 * x 0) (x 0) :=
      ((hasDerivAt_pow 2 (x 0)).add (hasDerivAt_const (x 0) (x 1 ^ 2))).congr_deriv (by simp)
    have hp := (hd_pow _ (2 * x 0) (x 0) (s - 1) hbase).mul (hasDerivAt_id (x 0))
    have htot := hp.const_mul (2 * (s : ℝ) * (x 2 ^ 2) ^ t)
    have hderiv := htot.deriv
    simp only [Pi.mul_apply, id_eq] at hderiv
    rw [hderiv]
    have hsub : s - 1 - 1 = s - 2 := by omega
    rw [hsub]; ring
  -- Coordinate 1:
  have h1_1 : ∀ w : Fin 3 → ℝ, grad3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) w 1 =
      (2 * (s : ℝ) * (w 0 ^ 2 + w 1 ^ 2) ^ (s - 1) * w 1) * (w 2 ^ 2) ^ t := by
    intro w; unfold grad3D
    have hfn : (fun r => (Function.update w 1 r 0 ^ 2 + Function.update w 1 r 1 ^ 2) ^ s *
        (Function.update w 1 r 2 ^ 2) ^ t) =
        (fun r => (w 0 ^ 2 + r ^ 2) ^ s * (w 2 ^ 2) ^ t) := by ext r; simp [Function.update]
    rw [hfn]
    have hbase : HasDerivAt (fun r => w 0 ^ 2 + r ^ 2) (2 * w 1) (w 1) :=
      ((hasDerivAt_const (w 1) (w 0 ^ 2)).add (hasDerivAt_pow 2 (w 1))).congr_deriv (by simp)
    have hp := (hd_pow _ (2 * w 1) (w 1) s hbase).mul_const ((w 2 ^ 2) ^ t)
    rw [hp.deriv]; ring
  have h1_2 : hess3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) x 1 1 =
      (2 * (s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) +
       4 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 2) * x 1 ^ 2) * (x 2 ^ 2) ^ t := by
    unfold hess3D; simp only [Matrix.of_apply]; simp_rw [h1_1]
    have hfn : (fun r => 2 * (s : ℝ) * (Function.update x 1 r 0 ^ 2 + Function.update x 1 r 1 ^ 2) ^ (s - 1) *
        Function.update x 1 r 1 * (Function.update x 1 r 2 ^ 2) ^ t) =
        (fun r => (2 * (s : ℝ) * (x 2 ^ 2) ^ t) * ((x 0 ^ 2 + r ^ 2) ^ (s - 1) * r)) := by
      ext r; simp [Function.update]; ring
    rw [hfn]
    have hbase : HasDerivAt (fun r => x 0 ^ 2 + r ^ 2) (2 * x 1) (x 1) :=
      ((hasDerivAt_const (x 1) (x 0 ^ 2)).add (hasDerivAt_pow 2 (x 1))).congr_deriv (by simp)
    have hp := (hd_pow _ (2 * x 1) (x 1) (s - 1) hbase).mul (hasDerivAt_id (x 1))
    have htot := hp.const_mul (2 * (s : ℝ) * (x 2 ^ 2) ^ t)
    have hderiv := htot.deriv
    simp only [Pi.mul_apply, id_eq] at hderiv
    rw [hderiv]
    have hsub : s - 1 - 1 = s - 2 := by omega
    rw [hsub]; ring
  -- Coordinate 2:
  have h2_1 : ∀ w : Fin 3 → ℝ, grad3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) w 2 =
      (w 0 ^ 2 + w 1 ^ 2) ^ s * (((2 * t : ℕ) : ℝ) * w 2 ^ (2 * t - 1)) := by
    intro w; unfold grad3D
    have hfn : (fun r => (Function.update w 2 r 0 ^ 2 + Function.update w 2 r 1 ^ 2) ^ s *
        (Function.update w 2 r 2 ^ 2) ^ t) =
        (fun r => (w 0 ^ 2 + w 1 ^ 2) ^ s * r ^ (2 * t)) := by
      ext r; simp [Function.update, ← pow_mul]
    rw [hfn]
    exact ((hasDerivAt_pow (2 * t) (w 2)).const_mul ((w 0 ^ 2 + w 1 ^ 2) ^ s)).deriv
  have h2_2 : hess3D (fun z => (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ t) x 2 2 =
      (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (t - 1) := by
    unfold hess3D; simp only [Matrix.of_apply]; simp_rw [h2_1]
    have hfn : (fun r => (Function.update x 2 r 0 ^ 2 + Function.update x 2 r 1 ^ 2) ^ s *
        (((2 * t : ℕ) : ℝ) * Function.update x 2 r 2 ^ (2 * t - 1))) =
        (fun r => ((x 0 ^ 2 + x 1 ^ 2) ^ s * ((2 * t : ℕ) : ℝ)) * r ^ (2 * t - 1)) := by
      ext r; simp [Function.update]; ring
    rw [hfn]
    rw [((hasDerivAt_pow (2 * t - 1) (x 2)).const_mul _).deriv]
    cases t with
    | zero => simp
    | succ r =>
      have h1 : 2 * (r + 1) - 1 - 1 = 2 * r := by omega
      have h2 : ((2 * (r + 1) - 1 : ℕ) : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [h1, h2, Nat.add_sub_cancel, ← pow_mul]
      push_cast; ring
  unfold laplacian3D
  rw [Fin.sum_univ_three, h0_2, h1_2, h2_2]
  have hs_rel : (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 2) * (x 0 ^ 2 + x 1 ^ 2) =
      (s : ℝ) * ((s : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) := by
    cases s with
    | zero => simp
    | succ r =>
      cases r with
      | zero => simp
      | succ u =>
        simp only [Nat.add_sub_cancel, show u + 1 + 1 - 2 = u by omega]
        push_cast; rw [pow_succ]; ring
  calc (2 * (s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) +
        4 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 2) * x 0 ^ 2) * (x 2 ^ 2) ^ t +
       (2 * (s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) +
        4 * (s : ℝ) * ((s - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 2) * x 1 ^ 2) * (x 2 ^ 2) ^ t +
       2 * (t : ℝ) * (2 * (t : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (t - 1)
      = (4 * (s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) +
         4 * ((s : ℝ) * ((s - 1 : ℕ) : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 2) * (x 0 ^ 2 + x 1 ^ 2))) *
          (x 2 ^ 2) ^ t +
        2 * (t : ℝ) * (2 * (t : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (t - 1) := by ring
    _ = (4 * (s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) +
         4 * ((s : ℝ) * ((s : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1))) * (x 2 ^ 2) ^ t +
        2 * (t : ℝ) * (2 * (t : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (t - 1) := by
        rw [hs_rel]
    _ = 4 * (s : ℝ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) * (x 2 ^ 2) ^ t +
        2 * (t : ℝ) * (2 * (t : ℝ) - 1) * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (t - 1) := by ring

/-- **Axisymmetric Even Harmonic Uniqueness**:
    if `G(x) = ∑ s ≤ m, d s * (x₀² + x₁²)^s * (x₂²)^(m - s)` is 3D harmonic and vanishes at `e3`,
    then `d s = 0` for all `s ≤ m` (hence `G ≡ 0`). -/
theorem axisym_harmonic_unique (m : ℕ) (d : ℕ → ℝ)
    (hharm : ∀ x : Fin 3 → ℝ,
      laplacian3D (fun z => ∑ s ∈ Finset.range (m + 1), d s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) x = 0)
    (hd0 : d 0 = 0) :
    ∀ s ≤ m, d s = 0 := by
  -- Evaluate `laplacian3D` at `x = ![r, 0, 1]` to obtain a univariate polynomial in `r²`!
  have hpoly_zero : ∀ r : ℝ,
      ∑ s ∈ Finset.range m,
        (4 * ((s + 1 : ℕ) : ℝ) ^ 2 * d (s + 1) +
         (2 * ((m - s : ℕ) : ℝ)) * (2 * ((m - s : ℕ) : ℝ) - 1) * d s) * (r ^ 2) ^ s = 0 := by
    intro r
    have h0 := hharm ![r, 0, 1]
    have hsm : ∀ s ∈ Finset.range (m + 1),
        IsSmoothC2 (fun z => d s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) := by
      intro s _
      have hfn : (fun z : Fin 3 → ℝ => d s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) =
          (fun z : Fin 3 → ℝ => d s * ((z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s))) := by ext z; ring
      rw [hfn]
      exact isSmoothC2_const_mul _ (isSmoothC2_mul
        (isSmoothC2_pow (isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 0) 2)
          (isSmoothC2_pow (isSmoothC2_coord 1) 2)) s)
        (isSmoothC2_pow (isSmoothC2_pow (isSmoothC2_coord 2) 2) (m - s)))
    rw [laplacian3D_sum _ _ hsm] at h0
    have hterm : ∀ s ∈ Finset.range (m + 1),
        laplacian3D (fun z => d s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) ![r, 0, 1] =
        d s * (4 * (s : ℝ) ^ 2 * (r ^ 2) ^ (s - 1)) +
        d s * ((2 * ((m - s : ℕ) : ℝ)) * (2 * ((m - s : ℕ) : ℝ) - 1) * (r ^ 2) ^ s) := by
      intro s _
      have hfn : (fun z : Fin 3 → ℝ => d s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) =
          (fun z : Fin 3 → ℝ => d s * ((z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s))) := by ext z; ring
      rw [hfn, laplacian3D_const_mul _ (isSmoothC2_mul
        (isSmoothC2_pow (isSmoothC2_add (isSmoothC2_pow (isSmoothC2_coord 0) 2)
          (isSmoothC2_pow (isSmoothC2_coord 1) 2)) s)
        (isSmoothC2_pow (isSmoothC2_pow (isSmoothC2_coord 2) 2) (m - s))),
        laplacian3D_cyl_monomial]
      simp; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib] at h0
    -- Shift first sum (`s = 0` gives `0`) and drop `s = m` from second sum (`m - m = 0`)!
    have hS1 : (∑ s ∈ Finset.range (m + 1), d s * (4 * (s : ℝ) ^ 2 * (r ^ 2) ^ (s - 1))) =
        ∑ s ∈ Finset.range m, 4 * ((s + 1 : ℕ) : ℝ) ^ 2 * d (s + 1) * (r ^ 2) ^ s := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
      apply Finset.sum_congr rfl; intro s _; ring
    have hS2 : (∑ s ∈ Finset.range (m + 1),
        d s * (2 * ((m - s : ℕ) : ℝ) * (2 * ((m - s : ℕ) : ℝ) - 1) * (r ^ 2) ^ s)) =
        ∑ s ∈ Finset.range m,
          (2 * ((m - s : ℕ) : ℝ)) * (2 * ((m - s : ℕ) : ℝ) - 1) * d s * (r ^ 2) ^ s := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hS1, hS2, ← Finset.sum_add_distrib] at h0
    rw [← h0]
    apply Finset.sum_congr rfl; intro s _; ring
  -- Deduce each coefficient of the polynomial `P(t) = ∑_{s < m} c_s t^s` vanishes (since `P(r²) = 0` for all `r`)!
  let c : ℕ → ℝ := fun s =>
    4 * ((s + 1 : ℕ) : ℝ) ^ 2 * d (s + 1) +
    (2 * ((m - s : ℕ) : ℝ)) * (2 * ((m - s : ℕ) : ℝ) - 1) * d s
  let P : ℝ[X] := ∑ s ∈ Finset.range m, C (c s) * X ^ s
  have hP_eval : ∀ t : ℝ, 0 ≤ t → P.eval t = 0 := by
    intro t ht
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
    have hevP : P.eval t = ∑ s ∈ Finset.range m, (C (c s) * X ^ s).eval t :=
      map_sum (Polynomial.evalRingHom t) (fun s => C (c s) * X ^ s) (Finset.range m)
    rw [hevP]
    have heq : (∑ s ∈ Finset.range m, (C (c s) * X ^ s).eval t) =
        ∑ s ∈ Finset.range m, c s * (Real.sqrt t ^ 2) ^ s := by
      apply Finset.sum_congr rfl; intro s _
      simp [hsq]
    rw [heq]
    exact hpoly_zero (Real.sqrt t)
  have hP_zero : P = 0 := by
    by_contra hne
    have hinf : ∀ k : ℕ, (k : ℝ) ∈ P.roots := fun k =>
      (Polynomial.mem_roots hne).mpr (hP_eval (k : ℝ) (Nat.cast_nonneg k))
    have hcard : ∀ N : ℕ, N ≤ P.roots.card := by
      intro N
      have hsub : (Finset.range N).image (fun k : ℕ => (k : ℝ)) ⊆ P.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        exact Multiset.mem_toFinset.mpr (hinf k)
      have h1 : N = ((Finset.range N).image (fun k : ℕ => (k : ℝ))).card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      calc N = ((Finset.range N).image (fun k : ℕ => (k : ℝ))).card := h1
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    have hlt := hcard (P.roots.card + 1)
    omega
  have hc_zero : ∀ s < m, c s = 0 := by
    intro s hs
    have hcoeff := congrArg (fun q : ℝ[X] => q.coeff s) hP_zero
    have hcsum : P.coeff s = ∑ x ∈ Finset.range m, (C (c x) * X ^ x).coeff s :=
      map_sum (Polynomial.lcoeff ℝ s) (fun x => C (c x) * X ^ x) (Finset.range m)
    rw [hcsum, Polynomial.coeff_zero] at hcoeff
    simp_rw [Polynomial.coeff_C_mul_X_pow] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · simpa using hcoeff
    · intro b _ hb; simp [hb.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
  intro s hs
  induction s with
  | zero => exact hd0
  | succ s ih =>
    have hprev : d s = 0 := ih (by omega)
    have hcs := hc_zero s (by omega)
    dsimp only [c] at hcs
    rw [hprev, mul_zero, add_zero] at hcs
    have hpos : (4 : ℝ) * ((s + 1 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcs).resolve_left hpos

/-- Helper: express `solidZonal (2m) e3 x` in cylindrical monomial form `∑_{s ≤ m} c s (x₀²+x₁²)^s (x₂²)^(m-s)`. -/
private lemma solidZonal_e3_even_cyl (m : ℕ) :
    ∃ a : ℕ → ℝ, ∀ x : Fin 3 → ℝ,
      solidZonal (2 * m) e3 x =
        ∑ s ∈ Finset.range (m + 1), a s * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (m - s) := by
  -- Expand `(sqNorm3 x)^j = ((x₀² + x₁²) + x₂²)^j` via `add_pow` and collect coefficients of `(x₀²+x₁²)^s (x₂²)^(m-s)`.
  let a (s : ℕ) : ℝ :=
    ∑ j ∈ Finset.range (m + 1),
      if s ≤ j then
        binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (2 * m - 2 * j)) * ((Nat.choose j s : ℕ) : ℝ)
      else 0
  refine ⟨a, fun x => ?_⟩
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
    rw [hsq, add_pow, Finset.mul_sum]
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
  dsimp only [a]
  rw [Finset.sum_mul, Finset.sum_mul]

/-- **Ring Projection (Even degrees `2m ≤ M + 1`, `M ≥ 3` odd)**:
    `∑ k : Fin M, solidZonal (2m) (eRing M k) x = M * P_{2m}(0) * solidZonal (2m) e3 x`! -/
theorem ring_sum_solidZonal_even (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) (m : ℕ) (hm : 2 * m ≤ M + 1)
    (x : Fin 3 → ℝ) :
    ∑ k : Fin M, solidZonal (2 * m) (eRing M k) x =
      (M : ℝ) * (legendrePoly (2 * m)).eval 0 * solidZonal (2 * m) e3 x := by
  -- Step 1: Show `F(x) = ∑ k, solidZonal (2m) (eRing M k) x` is a cylindrical polynomial in `(x₀²+x₁², x₂²)`.
  have hsum_pow : ∀ (j : ℕ) (hj : j ≤ m) (z : Fin 3 → ℝ),
      ∑ k : Fin M, (dot3 (eRing M k) z) ^ (2 * m - 2 * j) =
        (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m - 2 * j) *
          (z 0 ^ 2 + z 1 ^ 2) ^ (m - j) := by
    intro j hj z
    apply Complex.ofReal_injective
    rw [sum_dot3_eRing_pow_complex M (by omega) z (2 * m - 2 * j)]
    have hmem : m - j ∈ Finset.range (2 * m - 2 * j + 1) := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (m - j)]
    · have h0 : (2 * ((m - j : ℕ) : ℤ) - ((2 * m - 2 * j : ℕ) : ℤ)) = 0 := by omega
      have hdvd : (M : ℤ) ∣ (2 * ((m - j : ℕ) : ℤ) - ((2 * m - 2 * j : ℕ) : ℤ)) := by rw [h0]; exact dvd_zero _
      simp only [hdvd, ↓reduceIte]
      have hsub : 2 * m - 2 * j - (m - j) = m - j := by omega
      rw [hsub]
      have hprod : ((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) ^ (m - j) *
          ((z 0 : ℂ) - Complex.I * (z 1 : ℂ)) ^ (m - j) = ((z 0 ^ 2 + z 1 ^ 2 : ℝ) : ℂ) ^ (m - j) := by
        rw [← mul_pow]
        congr 1
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        push_cast
        linear_combination -((z 1 : ℂ) ^ 2) * hI2
      have hcalc : (1 / (2 : ℂ) ^ (2 * m - 2 * j)) *
          (((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℂ) *
            (((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) ^ (m - j)) *
            (((z 0 : ℂ) - Complex.I * (z 1 : ℂ)) ^ (m - j)) * (M : ℂ)) =
          (1 / (2 : ℂ) ^ (2 * m - 2 * j)) * (((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℂ) * (M : ℂ)) *
            ((((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) ^ (m - j)) *
             (((z 0 : ℂ) - Complex.I * (z 1 : ℂ)) ^ (m - j))) := by ring
      rw [hcalc, hprod]
      push_cast; ring
    · intro r hr hne
      rw [Finset.mem_range] at hr
      have hndvd : ¬ ((M : ℤ) ∣ (2 * (r : ℤ) - ((2 * m - 2 * j : ℕ) : ℤ))) := by
        rintro ⟨q, hq⟩
        rcases hodd with ⟨t, ht⟩
        have hne0 : 2 * (r : ℤ) - ((2 * m - 2 * j : ℕ) : ℤ) ≠ 0 := by omega
        have hq_ne : q ≠ 0 := by intro hq0; subst hq0; simp at hq; exact hne0 hq
        -- `2*r - (2m - 2j)` is EVEN, `M = 2t + 1` is ODD, so `q` must be EVEN, hence `|q| ≥ 2`!
        have hq_even : 2 ∣ q := by
          have h2 : (2 : ℤ) ∣ ((M : ℤ) * q) := by
            rw [← hq]; refine ⟨(r : ℤ) - ((m - j : ℕ) : ℤ), ?_⟩; omega
          have hcop : IsCoprime (2 : ℤ) (M : ℤ) := by
            refine ⟨-(t : ℤ), 1, ?_⟩; omega
          exact hcop.dvd_of_dvd_mul_left h2
        rcases hq_even with ⟨u, rfl⟩
        have hu_ne : u ≠ 0 := fun hu0 => hq_ne (by simp [hu0])
        have h2M_le : 2 * (M : ℤ) ≤ |(M : ℤ) * (2 * u)| := by
          have hu1 : 1 ≤ |u| := Int.one_le_abs hu_ne
          rw [abs_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg M), abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
          nlinarith
        have habs_le : |2 * (r : ℤ) - ((2 * m - 2 * j : ℕ) : ℤ)| ≤ (M : ℤ) + 1 := by
          rw [abs_le]; omega
        rw [← hq] at h2M_le
        omega
      simp [hndvd]
    · intro hnot; exact absurd hmem hnot
  -- Express `F(z) = ∑ k, solidZonal (2m) (eRing M k) z` in cylindrical basis!
  have hF_cyl : ∃ b : ℕ → ℝ, ∀ z : Fin 3 → ℝ,
      (∑ k : Fin M, solidZonal (2 * m) (eRing M k) z) =
        ∑ s ∈ Finset.range (m + 1), b s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s) := by
    let b (s : ℕ) : ℝ :=
      ∑ j ∈ Finset.range (m + 1),
        if m - j ≤ s then
          binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) *
            ((Nat.choose j (s - (m - j)) : ℕ) : ℝ)
        else 0
    refine ⟨b, fun z => ?_⟩
    unfold solidZonal
    rw [Finset.sum_comm]
    have hrange : 2 * m / 2 + 1 = m + 1 := by omega
    rw [hrange]
    have h1 : ∀ j ∈ Finset.range (m + 1),
        (∑ k : Fin M, binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (2 * m - 2 * j)) * (dot3 (eRing M k) z) ^ (2 * m - 2 * j) *
          (sqNorm3 (eRing M k)) ^ j * (sqNorm3 z) ^ j) =
        ∑ s ∈ Finset.range (m + 1),
          (if m - j ≤ s then
            binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
              (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) *
              ((Nat.choose j (s - (m - j)) : ℕ) : ℝ)
          else 0) * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s) := by
      intro j hj
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpull : (∑ k : Fin M,
          binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            ((2 : ℝ) ^ (2 * m - 2 * j)) * (dot3 (eRing M k) z) ^ (2 * m - 2 * j) *
            (sqNorm3 (eRing M k)) ^ j * (sqNorm3 z) ^ j) =
          (binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            ((2 : ℝ) ^ (2 * m - 2 * j)) * (sqNorm3 z) ^ j) *
          (∑ k : Fin M, (dot3 (eRing M k) z) ^ (2 * m - 2 * j)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
        rw [sqNorm3_eRing, one_pow, mul_one]; ring
      rw [hpull, hsum_pow j hjm z]
      have h2pow : (2 : ℝ) ^ (2 * m - 2 * j) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hcancel : (binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
          ((2 : ℝ) ^ (2 * m - 2 * j)) * (sqNorm3 z) ^ j) *
          ((M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) / (2 : ℝ) ^ (2 * m - 2 * j) *
            (z 0 ^ 2 + z 1 ^ 2) ^ (m - j)) =
          (binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ)) *
          ((z 0 ^ 2 + z 1 ^ 2) ^ (m - j) * (sqNorm3 z) ^ j) := by
        field_simp [h2pow]
      rw [hcancel]
      have hsq : sqNorm3 z = (z 0 ^ 2 + z 1 ^ 2) + z 2 ^ 2 := by unfold sqNorm3; ring
      rw [hsq, add_pow (z 0 ^ 2 + z 1 ^ 2) (z 2 ^ 2) j, Finset.mul_sum, Finset.mul_sum]
      -- Reindex `t ∈ range (j + 1)` to `s = m - j + t ∈ Icc (m - j) m ⊆ range (m + 1)`!
      symm
      have hite_push : (∑ s ∈ Finset.range (m + 1),
          (if m - j ≤ s then
            binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
              (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) *
              ((Nat.choose j (s - (m - j)) : ℕ) : ℝ)
          else 0) * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) =
          ∑ s ∈ Finset.range (m + 1),
            if m - j ≤ s then
              binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
                (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) *
                ((Nat.choose j (s - (m - j)) : ℕ) : ℝ) * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)
            else 0 := by
        apply Finset.sum_congr rfl; intro s _; split_ifs <;> ring
      rw [hite_push, ← Finset.sum_filter (p := fun s => m - j ≤ s)]
      refine Finset.sum_nbij'
        (fun s => s - (m - j))
        (fun t => m - j + t)
        ?_ ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢; omega
      · intro t ht; simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_range] at hs; omega
      · intro t _; omega
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs
        have hsub1 : j - (s - (m - j)) = m - s := by omega
        have hadd1 : (z 0 ^ 2 + z 1 ^ 2) ^ (m - j) * (z 0 ^ 2 + z 1 ^ 2) ^ (s - (m - j)) =
            (z 0 ^ 2 + z 1 ^ 2) ^ s := by
          rw [← pow_add]; congr 1; omega
        rw [hsub1]
        linear_combination
          (binomHalf (2 * m - j) * ((Nat.choose (2 * m - j) j : ℕ) : ℝ) * ((-1 : ℝ) ^ j) *
            (M : ℝ) * ((Nat.choose (2 * m - 2 * j) (m - j) : ℕ) : ℝ) *
            ((Nat.choose j (s - (m - j)) : ℕ) : ℝ) * (z 2 ^ 2) ^ (m - s)) * hadd1.symm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro s _
    dsimp only [b]; rw [Finset.sum_mul, Finset.sum_mul]
  -- Step 2: Apply `axisym_harmonic_unique` to `F - M * P_{2m}(0) * solidZonal (2m) e3`!
  obtain ⟨b, hb⟩ := hF_cyl
  obtain ⟨a, ha⟩ := solidZonal_e3_even_cyl m
  let c0 : ℝ := (M : ℝ) * (legendrePoly (2 * m)).eval 0
  let d : ℕ → ℝ := fun s => b s - c0 * a s
  have hdiff : ∀ z : Fin 3 → ℝ,
      (∑ s ∈ Finset.range (m + 1), d s * (z 0 ^ 2 + z 1 ^ 2) ^ s * (z 2 ^ 2) ^ (m - s)) =
      (∑ k : Fin M, solidZonal (2 * m) (eRing M k) z) - c0 * solidZonal (2 * m) e3 z := by
    intro z
    rw [hb z, ha z, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro s _; dsimp only [d]; ring
  have hharm : ∀ z : Fin 3 → ℝ,
      laplacian3D (fun w => ∑ s ∈ Finset.range (m + 1), d s * (w 0 ^ 2 + w 1 ^ 2) ^ s * (w 2 ^ 2) ^ (m - s)) z = 0 := by
    intro z
    have hfn : (fun w => ∑ s ∈ Finset.range (m + 1), d s * (w 0 ^ 2 + w 1 ^ 2) ^ s * (w 2 ^ 2) ^ (m - s)) =
        (fun w => (∑ k : Fin M, solidZonal (2 * m) (eRing M k) w) - c0 * solidZonal (2 * m) e3 w) :=
      funext hdiff
    rw [hfn]
    have hsm1 : IsSmoothC2 (fun w => ∑ k : Fin M, solidZonal (2 * m) (eRing M k) w) :=
      isSmoothC2_sum _ _ (fun k _ => isSmoothC2_solidZonal (2 * m) (eRing M k))
    have hsm2 : IsSmoothC2 (fun w => c0 * solidZonal (2 * m) e3 w) :=
      isSmoothC2_const_mul c0 (isSmoothC2_solidZonal (2 * m) e3)
    rw [laplacian3D_sub hsm1 hsm2, laplacian3D_sum _ _ (fun k _ => isSmoothC2_solidZonal (2 * m) (eRing M k)),
        laplacian3D_const_mul c0 (isSmoothC2_solidZonal (2 * m) e3), solidZonal_harmonic_x]
    simp_rw [solidZonal_harmonic_x]
    simp
  have hd0 : d 0 = 0 := by
    have he := hdiff e3
    -- LHS at `e3 = ![0, 0, 1]`: only `s = 0` survives!
    have hlhs : (∑ s ∈ Finset.range (m + 1), d s * (e3 0 ^ 2 + e3 1 ^ 2) ^ s * (e3 2 ^ 2) ^ (m - s)) = d 0 := by
      rw [Finset.sum_eq_single 0]
      · unfold e3; simp
      · intro s _ hs0
        unfold e3; simp [zero_pow hs0]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) hnot
    -- RHS at `e3`: `∑ k, solidZonal (2m) (eRing M k) e3 = M * P_{2m}(0)` and `solidZonal (2m) e3 e3 = 1`!
    have hrhs1 : ∑ k : Fin M, solidZonal (2 * m) (eRing M k) e3 = c0 := by
      have hterm : ∀ k : Fin M, solidZonal (2 * m) (eRing M k) e3 = (legendrePoly (2 * m)).eval 0 :=
        fun k => solidZonal_equatorial_unit_e3 m (sqNorm3_eRing M k) (eRing_z_zero M k)
      simp_rw [hterm]
      simp [c0]
    have hrhs2 : solidZonal (2 * m) e3 e3 = 1 := by
      simpa [e3] using solidZonal_e3_zaxis (2 * m) 1
    rw [hlhs, hrhs1, hrhs2] at he
    linarith
  have hall := axisym_harmonic_unique m d hharm hd0
  have hzero : (∑ s ∈ Finset.range (m + 1), d s * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (m - s)) = 0 := by
    apply Finset.sum_eq_zero; intro s hs
    rw [hall s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]; ring
  have hx := hdiff x
  rw [hzero] at hx
  linarith

/-! ## Section 5: Target Harmonic Potential & End-to-End Signed Coulomb Approximation -/

/-- Target harmonic polynomial for odd `M ≥ 3` (`P = (M + 1) / 2`):
    `H_c(x) = ∑_{m=0}^{P-1} c_m * solidZonal (2*(m+1)) e3 x + sectoralH M (x 0) (x 1) (x 2)`. -/
noncomputable def targetHarmonic (M : ℕ) (c : Fin ((M + 1) / 2) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (∑ m : Fin ((M + 1) / 2), c m * solidZonal (2 * (m.val + 1)) e3 x) +
    sectoralH M (x 0) (x 1) (x 2)

/-- `sectoralH M` is `IsSmoothC2` on `ℝ³` (it is a homogeneous degree-`M` polynomial in `x 0, x 1`). -/
lemma isSmoothC2_sectoralH (M : ℕ) :
    IsSmoothC2 (fun x : Fin 3 → ℝ => sectoralH M (x 0) (x 1) (x 2)) := by
  -- Express `sectoralH M (x 0) (x 1) (x 2)` as a finite real polynomial sum via `add_pow`!
  have hpoly : ∀ x : Fin 3 → ℝ, sectoralH M (x 0) (x 1) (x 2) =
      ∑ r ∈ Finset.range (M + 1),
        (((Nat.choose M r : ℕ) : ℝ) * (Complex.I ^ (M - r)).re) * x 0 ^ r * x 1 ^ (M - r) := by
    intro x
    unfold sectoralH
    rw [add_pow, Complex.re_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow]
    have hfact : ((x 0 ^ r : ℝ) : ℂ) * (Complex.I ^ (M - r) * ((x 1 ^ (M - r) : ℝ) : ℂ)) *
        ((Nat.choose M r : ℕ) : ℂ) =
        (((x 0 ^ r * x 1 ^ (M - r) * (Nat.choose M r : ℝ) : ℝ) : ℂ) * Complex.I ^ (M - r)) := by
      push_cast; ring
    rw [hfact, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hfun : (fun x : Fin 3 → ℝ => sectoralH M (x 0) (x 1) (x 2)) =
      (fun x => ∑ r ∈ Finset.range (M + 1),
        (((Nat.choose M r : ℕ) : ℝ) * (Complex.I ^ (M - r)).re) * x 0 ^ r * x 1 ^ (M - r)) :=
    funext hpoly
  rw [hfun]
  apply isSmoothC2_sum; intro r _
  exact isSmoothC2_mul (isSmoothC2_const_mul _ (isSmoothC2_pow (isSmoothC2_coord 0) r))
    (isSmoothC2_pow (isSmoothC2_coord 1) (M - r))

lemma isSmoothC2_targetHarmonic (M : ℕ) (c : Fin ((M + 1) / 2) → ℝ) :
    IsSmoothC2 (targetHarmonic M c) := by
  unfold targetHarmonic
  exact isSmoothC2_add
    (isSmoothC2_sum _ _ (fun m _ => isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3)))
    (isSmoothC2_sectoralH M)

/-- Exact rescaling identity for the 3D Coulomb kernel:
    for `R > 0`, `coulombKernel (R • u) x = R⁻¹ * coulombKernel u (R⁻¹ • x)`. -/
lemma coulombKernel_smul_pos {R : ℝ} (hR : 0 < R) (u x : Fin 3 → ℝ) :
    coulombKernel (R • u) x = R⁻¹ * coulombKernel u (R⁻¹ • x) := by
  unfold coulombKernel dist3
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hsq : sqDist3 x (R • u) = R ^ 2 * sqDist3 (R⁻¹ • x) u := by
    unfold sqDist3
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hR_ne]
  have hnn : 0 ≤ sqDist3 (R⁻¹ • x) u := by unfold sqDist3; positivity
  rw [hsq, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (le_of_lt hR), mul_inv]

/-- Exact multipole expansion of `coulombKernel u x` when `sqNorm3 u = 1` and `kernelArg u x < 1`. -/
lemma coulombKernel_eq_multipole (D : ℕ) {u x : Fin 3 → ℝ} (hu : sqNorm3 u = 1)
    (harg : kernelArg u x < 1) :
    coulombKernel u x =
      (∑ k ∈ Finset.range (D + 1), solidZonal k u x) + highDegTail D u x + kernelRem3D D u x := by
  have h1 : coulombKernel u x = (1 - kernelArg u x) ^ (-(1 / 2 : ℝ)) :=
    coulombKernel_eq_rpow hu harg
  rw [h1, ← invSqrtPoly_eq_solidZonal_add_tail D hu x]
  unfold kernelRem3D invSqrtRem
  ring

/-- Chain rule for `grad3D` of a rescaled function `x ↦ f (s • x)`. -/
private lemma hasDerivAt_comp_smul_coord {f : (Fin 3 → ℝ) → ℝ} {s : ℝ} {x : Fin 3 → ℝ} {i : Fin 3}
    {dfi : ℝ} (h : HasDerivAt (fun t => f (Function.update (s • x) i t)) dfi (s * x i)) :
    HasDerivAt (fun t => f (s • Function.update x i t)) (s * dfi) (x i) := by
  have hfn : (fun t => f (s • Function.update x i t)) =
      (fun t => f (Function.update (s • x) i (s * t))) := by
    ext t; congr 1; ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hfn]
  have hcomp := h.comp (x i) ((hasDerivAt_id (x i)).const_mul s)
  simpa [Function.comp_def, mul_comm] using hcomp

/-- Chain rule for `hess3D` of a rescaled function `x ↦ f (s • x)`. -/
private lemma hasDerivAt_grad_comp_smul_coord {f : (Fin 3 → ℝ) → ℝ}
    {df : (Fin 3 → ℝ) → Fin 3 → ℝ} {s : ℝ} {x : Fin 3 → ℝ} {i k : Fin 3} {d2ik : ℝ}
    (h1 : ∀ t, grad3D (fun w => f (s • w)) (Function.update x k t) i = s * df (s • Function.update x k t) i)
    (h2 : HasDerivAt (fun t => df (Function.update (s • x) k t) i) d2ik (s * x k)) :
    HasDerivAt (fun t => grad3D (fun w => f (s • w)) (Function.update x k t) i) (s ^ 2 * d2ik) (x k) := by
  simp_rw [h1]
  have hfn : (fun t => s * df (s • Function.update x k t) i) =
      (fun t => s * df (Function.update (s • x) k (s * t)) i) := by
    ext t; congr 2; ext j
    by_cases hj : j = k <;> simp [hj]
  rw [hfn]
  have hcomp := (h2.comp (x k) ((hasDerivAt_id (x k)).const_mul s)).const_mul s
  exact hcomp.congr_deriv (by ring)

/-- Uniform `C¹` and `C²` decay bound for a single unit charge `u` (`sqNorm3 u = 1`) at scale `R`
    on `closedBall 0 B` for the tail `highDegTail D u (R⁻¹ • x) + kernelRem3D D u (R⁻¹ • x)`. -/
private lemma single_charge_tail_c2_bound (D : ℕ) (hD : 1 ≤ D) {u : Fin 3 → ℝ} (hu : sqNorm3 u = 1)
    {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ), 32 * (B + 1) ≤ R →
      let T : (Fin 3 → ℝ) → ℝ := fun x => highDegTail D u (R⁻¹ • x) + kernelRem3D D u (R⁻¹ • x)
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), kernelArg u (R⁻¹ • x) < 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i : Fin 3,
        HasDerivAt (fun s => T (Function.update x i s)) (grad3D T x i) (x i) ∧
        |grad3D T x i| ≤ C / R ^ (D + 1)) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i k : Fin 3,
        HasDerivAt (fun s => grad3D T (Function.update x k s) i) (hess3D T x i k) (x k) ∧
        |hess3D T x i k| ≤ C / R ^ (D + 1)) := by
  -- Step 1: Bound `highDegTerm D m u` on `closedBall 0 B` for each `m ∈ Icc (D + 1) (2 * D)`.
  have hhd_ex : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
      |highDegTerm D m u x| ≤ Cm ∧
      (∀ i : Fin 3, |grad3D (fun w => highDegTerm D m u w) x i| ≤ Cm) ∧
      (∀ i k : Fin 3, |hess3D (fun w => highDegTerm D m u w) x i k| ≤ Cm) :=
    fun m => isSmoothC2_bound_on_box (isSmoothC2_highDegTerm D m u) B
  choose Cm hCm_nn hCm using hhd_ex
  let C_hd : ℝ := ∑ m ∈ Finset.Icc (D + 1) (2 * D), Cm m
  have hChd_nn : 0 ≤ C_hd := Finset.sum_nonneg (fun m _ => hCm_nn m)
  let C_rem : ℝ := 200 * ((D : ℝ) + 1) ^ 2 * (8 * B) ^ D + 18 * ((D : ℝ) + 1) * (8 * B) ^ D +
    200 * ((D : ℝ) + 1) ^ 2 * (8 * B) ^ (D - 1)
  have hCrem_nn : 0 ≤ C_rem := by dsimp only [C_rem]; positivity
  refine ⟨C_hd + C_rem, add_nonneg hChd_nn hCrem_nn, fun R hR => ?_⟩
  have hR_pos : 0 < R := by linarith
  have hR_ge1 : 1 ≤ R := by linarith
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
  have hRinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR_ge1
  have harg_lt : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), kernelArg u (R⁻¹ • x) < 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hcoord : ∀ i : Fin 3, |(R⁻¹ • x) i| ≤ (B + 1) / R := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hRinv_pos]
      have hi : |x i| ≤ B + 1 := le_trans (norm_le_pi_norm x i) hx
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hi (le_of_lt hR_pos)
    have hr_le : (B + 1) / R ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 16)]; linarith
    have habs := abs_kernelArg_le hu (by positivity : (0 : ℝ) ≤ (B + 1) / R)
      (le_trans hr_le (by norm_num)) hcoord
    have h8 : 8 * ((B + 1) / R) ≤ 1 / 2 := by linarith
    linarith [(abs_le.mp habs).2]
  -- Derivatives and bounds for `highDegTail D u (R⁻¹ • x)`:
  have hhd_eq : ∀ x : Fin 3 → ℝ,
      highDegTail D u (R⁻¹ • x) = ∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * highDegTerm D m u x := by
    intro x; unfold highDegTail
    apply Finset.sum_congr rfl; intro m _
    exact highDegTerm_homog_x D m u x R⁻¹
  have hhd_sm : IsSmoothC2 (fun x => highDegTail D u (R⁻¹ • x)) := by
    have hfn : (fun x => highDegTail D u (R⁻¹ • x)) =
        (fun x => ∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * highDegTerm D m u x) := funext hhd_eq
    rw [hfn]
    exact isSmoothC2_sum _ _ (fun m _ => isSmoothC2_const_mul _ (isSmoothC2_highDegTerm D m u))
  have hhd_g : ∀ x : Fin 3 → ℝ, ∀ i : Fin 3,
      grad3D (fun w => highDegTail D u (R⁻¹ • w)) x i =
        ∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * grad3D (fun w => highDegTerm D m u w) x i := by
    intro x i
    have hd : HasDerivAt (fun s => ∑ m ∈ Finset.Icc (D + 1) (2 * D),
        (R⁻¹ ^ m) * highDegTerm D m u (Function.update x i s))
        (∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * grad3D (fun w => highDegTerm D m u w) x i) (x i) :=
      HasDerivAt.fun_sum (fun m _ => ((isSmoothC2_highDegTerm D m u).hasDeriv1 x i).const_mul (R⁻¹ ^ m))
    have hfn : (fun w => highDegTail D u (R⁻¹ • w)) =
        (fun w => ∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * highDegTerm D m u w) := funext hhd_eq
    rw [hfn]; exact hd.deriv
  have hhd_h : ∀ x : Fin 3 → ℝ, ∀ i k : Fin 3,
      hess3D (fun w => highDegTail D u (R⁻¹ • w)) x i k =
        ∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * hess3D (fun w => highDegTerm D m u w) x i k := by
    intro x i k
    unfold hess3D; simp only [Matrix.of_apply]
    simp_rw [hhd_g]
    have hd : HasDerivAt (fun s => ∑ m ∈ Finset.Icc (D + 1) (2 * D),
        (R⁻¹ ^ m) * grad3D (fun w => highDegTerm D m u w) (Function.update x k s) i)
        (∑ m ∈ Finset.Icc (D + 1) (2 * D), (R⁻¹ ^ m) * hess3D (fun w => highDegTerm D m u w) x i k) (x k) :=
      HasDerivAt.fun_sum (fun m _ => ((isSmoothC2_highDegTerm D m u).hasDeriv2 x i k).const_mul (R⁻¹ ^ m))
    exact hd.deriv
  -- Derivatives and bounds for `kernelRem3D D u (R⁻¹ • x)` on `closedBall 0 B` (and `ball 0 (B + 1)`):
  have hrem_d1 : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
      HasDerivAt (fun s => kernelRem3D D u (R⁻¹ • Function.update x i s))
        (R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i) (x i) := fun x hx i =>
    hasDerivAt_comp_smul_coord (hasDerivAt_kernelRem3D D (harg_lt x hx) i)
  have hrem_g_eq : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
      grad3D (fun w => kernelRem3D D u (R⁻¹ • w)) x i = R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i :=
    fun x hx i => (hrem_d1 x hx i).deriv
  have hrem_d2 : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i k : Fin 3,
      HasDerivAt (fun s => grad3D (fun w => kernelRem3D D u (R⁻¹ • w)) (Function.update x k s) i)
        (R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k) (x k) := by
    intro x hx i k
    have hx_open : x ∈ Metric.ball (0 : Fin 3 → ℝ) (B + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have hev : (fun s => grad3D (fun w => kernelRem3D D u (R⁻¹ • w)) (Function.update x k s) i) =ᶠ[nhds (x k)]
        (fun s => R⁻¹ * kernelRem3DGrad D u (R⁻¹ • Function.update x k s) i) := by
      have hcont : Continuous (fun s : ℝ => Function.update x k s) := by
        rw [continuous_pi_iff]; intro j
        by_cases hj : j = k
        · subst hj; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hj] using continuous_const
      have hmem : (fun s : ℝ => Function.update x k s) ⁻¹' Metric.ball (0 : Fin 3 → ℝ) (B + 1) ∈ nhds (x k) := by
        apply IsOpen.mem_nhds (Metric.isOpen_ball.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hx_open
      filter_upwards [hmem] with s hs
      exact hrem_g_eq _ (Metric.ball_subset_closedBall hs) i
    have hhd : HasDerivAt (fun s => R⁻¹ * kernelRem3DGrad D u (R⁻¹ • Function.update x k s) i)
        (R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k) (x k) := by
      have hfn : (fun s => R⁻¹ * kernelRem3DGrad D u (R⁻¹ • Function.update x k s) i) =
          (fun s => R⁻¹ * kernelRem3DGrad D u (Function.update (R⁻¹ • x) k (R⁻¹ * s)) i) := by
        ext s; congr 2; ext j
        by_cases hj : j = k <;> simp [hj]
      rw [hfn]
      have hkr : HasDerivAt (fun t => kernelRem3DGrad D u (Function.update (R⁻¹ • x) k t) i)
          (kernelRem3DHess D u (R⁻¹ • x) i k) (R⁻¹ * x k) :=
        hasDerivAt_kernelRem3DGrad D (harg_lt x (Metric.closedBall_subset_closedBall (by linarith) hx)) i k
      have hcomp := (hkr.comp (x k) ((hasDerivAt_id (x k)).const_mul R⁻¹)).const_mul R⁻¹
      simpa [Function.comp_def, mul_comm, sq, mul_assoc] using hcomp
    exact hhd.congr_of_eventuallyEq hev
  -- Combine `highDegTail` and `kernelRem3D`:
  have hT_d1 : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
      HasDerivAt (fun s => highDegTail D u (R⁻¹ • Function.update x i s) +
          kernelRem3D D u (R⁻¹ • Function.update x i s))
        (grad3D (fun w => highDegTail D u (R⁻¹ • w)) x i +
          R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i) (x i) :=
    fun x hx i => (hhd_sm.hasDeriv1 x i).add (hrem_d1 x hx i)
  have hT_g_eq : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
      grad3D (fun w => highDegTail D u (R⁻¹ • w) + kernelRem3D D u (R⁻¹ • w)) x i =
        grad3D (fun w => highDegTail D u (R⁻¹ • w)) x i +
          grad3D (fun w => kernelRem3D D u (R⁻¹ • w)) x i := by
    intro x hx i
    rw [hrem_g_eq x hx i]
    exact (hT_d1 x hx i).deriv
  have hT_d2 : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i k : Fin 3,
      HasDerivAt (fun s => grad3D (fun w => highDegTail D u (R⁻¹ • w) + kernelRem3D D u (R⁻¹ • w))
          (Function.update x k s) i)
        (hess3D (fun w => highDegTail D u (R⁻¹ • w)) x i k +
          R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k) (x k) := by
    intro x hx i k
    have hx_open : x ∈ Metric.ball (0 : Fin 3 → ℝ) (B + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have hev : (fun s => grad3D (fun w => highDegTail D u (R⁻¹ • w) + kernelRem3D D u (R⁻¹ • w))
        (Function.update x k s) i) =ᶠ[nhds (x k)]
        (fun s => grad3D (fun w => highDegTail D u (R⁻¹ • w)) (Function.update x k s) i +
          grad3D (fun w => kernelRem3D D u (R⁻¹ • w)) (Function.update x k s) i) := by
      have hcont : Continuous (fun s : ℝ => Function.update x k s) := by
        rw [continuous_pi_iff]; intro j
        by_cases hj : j = k
        · subst hj; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hj] using continuous_const
      have hmem : (fun s : ℝ => Function.update x k s) ⁻¹' Metric.ball (0 : Fin 3 → ℝ) (B + 1) ∈ nhds (x k) := by
        apply IsOpen.mem_nhds (Metric.isOpen_ball.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hx_open
      filter_upwards [hmem] with s hs
      exact hT_g_eq _ (Metric.ball_subset_closedBall hs) i
    exact ((hhd_sm.hasDeriv2 x i k).add (hrem_d2 x hx i k)).congr_of_eventuallyEq hev
  refine ⟨harg_lt, ?_, ?_⟩
  · -- `C¹` deriv + bound on `closedBall 0 B`
    intro x hx i
    have hx' : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have hd := hT_d1 x hx' i
    have hg_eq : grad3D (fun w => highDegTail D u (R⁻¹ • w) + kernelRem3D D u (R⁻¹ • w)) x i =
        grad3D (fun w => highDegTail D u (R⁻¹ • w)) x i + R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i :=
      hd.deriv
    refine ⟨by rw [hg_eq]; exact hd, ?_⟩
    rw [hg_eq, hhd_g]
    -- Bound `highDegTail` gradient:
    have h1 : |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * grad3D (fun w => highDegTerm D m u w) x i| ≤
        C_hd / R ^ (D + 1) := by
      calc |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * grad3D (fun w => highDegTerm D m u w) x i|
          ≤ ∑ m ∈ Finset.Icc (D + 1) (2 * D), |R⁻¹ ^ m * grad3D (fun w => highDegTerm D m u w) x i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ (D + 1) * Cm m := by
            apply Finset.sum_le_sum; intro m hm
            rw [Finset.mem_Icc] at hm
            rw [abs_mul, abs_of_pos (pow_pos hRinv_pos m)]
            have hpow_le : R⁻¹ ^ m ≤ R⁻¹ ^ (D + 1) :=
              pow_le_pow_of_le_one (le_of_lt hRinv_pos) hRinv_le1 hm.1
            exact mul_le_mul hpow_le ((hCm m x hx).2.1 i) (abs_nonneg _) (pow_nonneg (le_of_lt hRinv_pos) _)
        _ = C_hd / R ^ (D + 1) := by
            rw [← Finset.mul_sum, inv_pow, inv_mul_eq_div]
    -- Bound `kernelRem3D` gradient via `kernelRem3D_c2_bounds`:
    have hcoord : ∀ j : Fin 3, |(R⁻¹ • x) j| ≤ B / R := by
      intro j
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos hR_pos]
      exact div_le_div_of_nonneg_right (le_trans (norm_le_pi_norm x j) hx) (le_of_lt hR_pos)
    have hBR16 : B / R ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 16)]; linarith
    have hkr := kernelRem3D_c2_bounds D hD hu (by positivity : (0 : ℝ) ≤ B / R) hBR16 hcoord
    have h2 : |R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i| ≤ C_rem / R ^ (D + 1) := by
      rw [abs_mul, abs_of_pos hRinv_pos]
      have hmul := mul_le_mul_of_nonneg_left (hkr.2.1 i) (le_of_lt hRinv_pos)
      have heq : R⁻¹ * (18 * ((D : ℝ) + 1) * (8 * (B / R)) ^ D) =
          (18 * ((D : ℝ) + 1) * (8 * B) ^ D) / R ^ (D + 1) := by
        rw [show 8 * (B / R) = (8 * B) / R by ring, div_pow, pow_succ]
        field_simp [ne_of_gt hR_pos]
      rw [heq] at hmul
      refine le_trans hmul (div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hR_pos) _))
      dsimp only [C_rem]
      linarith [show (0 : ℝ) ≤ 200 * ((D : ℝ) + 1) ^ 2 * (8 * B) ^ D by positivity,
                show (0 : ℝ) ≤ 200 * ((D : ℝ) + 1) ^ 2 * (8 * B) ^ (D - 1) by positivity]
    calc |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * grad3D (fun w => highDegTerm D m u w) x i +
          R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i|
        ≤ |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * grad3D (fun w => highDegTerm D m u w) x i| +
          |R⁻¹ * kernelRem3DGrad D u (R⁻¹ • x) i| := abs_add_le _ _
      _ ≤ C_hd / R ^ (D + 1) + C_rem / R ^ (D + 1) := add_le_add h1 h2
      _ = (C_hd + C_rem) / R ^ (D + 1) := by ring
  · -- `C²` deriv + bound on `closedBall 0 B`
    intro x hx i k
    have hd := hT_d2 x hx i k
    have hhess_eq : hess3D (fun w => highDegTail D u (R⁻¹ • w) + kernelRem3D D u (R⁻¹ • w)) x i k =
        hess3D (fun w => highDegTail D u (R⁻¹ • w)) x i k +
          R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k := by
      unfold hess3D; simp only [Matrix.of_apply]; exact hd.deriv
    refine ⟨by rwa [hhess_eq], ?_⟩
    rw [hhess_eq, hhd_h]
    have h1 : |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * hess3D (fun w => highDegTerm D m u w) x i k| ≤
        C_hd / R ^ (D + 1) := by
      calc |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * hess3D (fun w => highDegTerm D m u w) x i k|
          ≤ ∑ m ∈ Finset.Icc (D + 1) (2 * D), |R⁻¹ ^ m * hess3D (fun w => highDegTerm D m u w) x i k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ (D + 1) * Cm m := by
            apply Finset.sum_le_sum; intro m hm
            rw [Finset.mem_Icc] at hm
            rw [abs_mul, abs_of_pos (pow_pos hRinv_pos m)]
            have hpow_le : R⁻¹ ^ m ≤ R⁻¹ ^ (D + 1) :=
              pow_le_pow_of_le_one (le_of_lt hRinv_pos) hRinv_le1 hm.1
            exact mul_le_mul hpow_le ((hCm m x hx).2.2 i k) (abs_nonneg _) (pow_nonneg (le_of_lt hRinv_pos) _)
        _ = C_hd / R ^ (D + 1) := by
            rw [← Finset.mul_sum, inv_pow, inv_mul_eq_div]
    have hcoord : ∀ j : Fin 3, |(R⁻¹ • x) j| ≤ B / R := by
      intro j
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos hR_pos]
      exact div_le_div_of_nonneg_right (le_trans (norm_le_pi_norm x j) hx) (le_of_lt hR_pos)
    have hBR16 : B / R ≤ 1 / 16 := by
      rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 16)]; linarith
    have hkr := kernelRem3D_c2_bounds D hD hu (by positivity : (0 : ℝ) ≤ B / R) hBR16 hcoord
    have h2 : |R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k| ≤ C_rem / R ^ (D + 1) := by
      rw [abs_mul, abs_of_pos (pow_pos hRinv_pos 2)]
      have hmul := mul_le_mul_of_nonneg_left (hkr.2.2 i k) (pow_nonneg (le_of_lt hRinv_pos) 2)
      have heq : R⁻¹ ^ 2 * (200 * ((D : ℝ) + 1) ^ 2 * (8 * (B / R)) ^ (D - 1)) =
          (200 * ((D : ℝ) + 1) ^ 2 * (8 * B) ^ (D - 1)) / R ^ (D + 1) := by
        rw [show 8 * (B / R) = (8 * B) / R by ring, div_pow, inv_pow]
        have hpow : R ^ (D + 1) = R ^ 2 * R ^ (D - 1) := by rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [ne_of_gt hR_pos]
      rw [heq] at hmul
      refine le_trans hmul (div_le_div_of_nonneg_right ?_ (pow_nonneg (le_of_lt hR_pos) _))
      dsimp only [C_rem]
      exact le_add_of_nonneg_left (by positivity)
    calc |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * hess3D (fun w => highDegTerm D m u w) x i k +
          R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k|
        ≤ |∑ m ∈ Finset.Icc (D + 1) (2 * D), R⁻¹ ^ m * hess3D (fun w => highDegTerm D m u w) x i k| +
          |R⁻¹ ^ 2 * kernelRem3DHess D u (R⁻¹ • x) i k| := abs_add_le _ _
      _ ≤ C_hd / R ^ (D + 1) + C_rem / R ^ (D + 1) := add_le_add h1 h2
      _ = (C_hd + C_rem) / R ^ (D + 1) := by ring

set_option maxHeartbeats 800000 in
/-- **Theorem B (Signed 3D Coulomb Approximation of Any Target Harmonic Polynomial):**
    For every odd `M ≥ 3` (`P = (M + 1) / 2`, `chargeCount M = 2M + 1`), every target even
    zonal coefficient vector `c : Fin P → ℝ`, every radius `B > 0`, and every tolerance `ε > 0`,
    there exist `2M + 1` signed point charges `(a, q)` located outside `closedBall 0 (B + 1)`
    such that the literal 3D Coulomb potential `coulombPotential a q` approximates
    `targetHarmonic M c` to within `ε` in both `C¹` and `C²` on `closedBall 0 B`! -/
theorem signed_coulomb_approx_harmonic (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M)
    (c : Fin ((M + 1) / 2) → ℝ) {B : ℝ} (hB : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : Fin (chargeCount M) → Fin 3 → ℝ) (q : Fin (chargeCount M) → ℝ),
      (∀ j, ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), x ≠ a j) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B,
        (∀ i : Fin 3, |grad3D (coulombPotential a q) x i - grad3D (targetHarmonic M c) x i| ≤ ε) ∧
        (∀ i k : Fin 3, |hess3D (coulombPotential a q) x i k - hess3D (targetHarmonic M c) x i k| ≤ ε)) := by
  let P : ℕ := (M + 1) / 2
  have h2P : 2 * P = M + 1 := by
    rcases hodd with ⟨t, rfl⟩; dsimp only [P]; omega
  have hN_eq : chargeCount M = M + P + P := by unfold chargeCount; omega
  let D : ℕ := M + 1
  have hD : 1 ≤ D := by omega
  -- Fixed distinct positive axial base radii `u j = j + 2 ≥ 2`:
  let u : Fin P → ℝ := fun j => (j.val + 2 : ℝ)
  have hu_pos : ∀ j : Fin P, 0 < u j := fun j => by dsimp only [u]; positivity
  have hu_ge1 : ∀ j : Fin P, 1 ≤ u j := fun j => by
    dsimp only [u]; have : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _; linarith
  have hu_inj : Function.Injective u := by
    intro i j hij; dsimp only [u] at hij
    have : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast this)
  -- Fixed linear inverse for `axial_vandermonde_realization P u`:
  -- Solve on the `P` standard basis vectors `e_m` to get a uniform operator bound `Q_op`!
  have hbasis_ex : ∀ m : Fin P, ∃ qb : Fin P → ℝ,
      ∀ m' : Fin P, 2 * ∑ j : Fin P, qb j / (u j) ^ (2 * (m'.val + 1) + 1) = if m' = m then 1 else 0 :=
    fun m => (axial_vandermonde_realization P u hu_pos hu_inj (fun m' => if m' = m then 1 else 0)).exists
  choose qB hqB using hbasis_ex
  -- Uniform bound on `target_tilde ρ m` for all `ρ ≥ 1`:
  let γ : ℝ := ringSectoralCoeff M
  have hγ_pos : 0 < γ := ringSectoralCoeff_pos M
  let T_max : ℝ := 1 + ∑ m : Fin P, (|c m| + |(legendrePoly (2 * (m.val + 1))).eval 0| / γ)
  have hTmax_nn : 0 ≤ T_max := by
    dsimp only [T_max]
    have hnn : 0 ≤ ∑ m : Fin P, (|c m| + |(legendrePoly (2 * (m.val + 1))).eval 0| / γ) :=
      Finset.sum_nonneg (fun m _ => add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hγ_pos)))
    linarith
  let Q_max : ℝ := T_max * (∑ m : Fin P, ∑ j : Fin P, |qB m j|)
  have hQmax_nn : 0 ≤ Q_max := mul_nonneg hTmax_nn
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  -- Tail `C¹`/`C²` bounds on `closedBall 0 (B + 1)` for the fixed unit vectors `eRing M k`, `e3`, `-e3`:
  have hB1 : 0 < B + 1 := by linarith
  have hC_ring_ex : ∀ k : Fin M, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 32 * (B + 1 + 1) ≤ R →
      let T : (Fin 3 → ℝ) → ℝ := fun x => highDegTail D (eRing M k) (R⁻¹ • x) + kernelRem3D D (eRing M k) (R⁻¹ • x)
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1 + 1), kernelArg (eRing M k) (R⁻¹ • x) < 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
        HasDerivAt (fun s => T (Function.update x i s)) (grad3D T x i) (x i) ∧ |grad3D T x i| ≤ C / R ^ (D + 1)) ∧
      (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i l : Fin 3,
        HasDerivAt (fun s => grad3D T (Function.update x l s) i) (hess3D T x i l) (x l) ∧ |hess3D T x i l| ≤ C / R ^ (D + 1)) :=
    fun k => single_charge_tail_c2_bound D hD (sqNorm3_eRing M k) hB1
  choose C_ring hCring_nn hCring using hC_ring_ex
  obtain ⟨C_pos, hCpos_nn, hCpos⟩ := single_charge_tail_c2_bound D hD sqNorm3_e3 hB1
  obtain ⟨C_neg, hCneg_nn, hCneg⟩ := single_charge_tail_c2_bound D hD (by rw [sqNorm3_neg]; exact sqNorm3_e3) hB1
  -- Total `O(1/ρ)` error constant `K_err`:
  let K_err : ℝ := (∑ k : Fin M, C_ring k) / ((M : ℝ) * γ) + (P : ℝ) * Q_max * (C_pos + C_neg)
  have hKerr_nn : 0 ≤ K_err := by
    dsimp only [K_err]
    apply add_nonneg
    · exact div_nonneg (Finset.sum_nonneg fun k _ => hCring_nn k) (mul_nonneg (Nat.cast_nonneg M) (le_of_lt hγ_pos))
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg P) hQmax_nn) (add_nonneg hCpos_nn hCneg_nn)
  -- Choose scale `ρ` large enough so `K_err / ρ ≤ ε` and `ρ ≥ max (32 * (B + 2)) 1`:
  let ρ : ℝ := max (max (32 * (B + 1 + 1)) 1) ((K_err + 1) / ε)
  have hρ_32 : 32 * (B + 1 + 1) ≤ ρ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hρ_ge1 : 1 ≤ ρ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one hρ_ge1
  have hρ_err : K_err / ρ ≤ ε := by
    have h1 : (K_err + 1) / ε ≤ ρ := le_max_right _ _
    rw [div_le_iff₀ hρ_pos]
    have h2 : K_err + 1 ≤ ε * ρ := by rw [div_le_iff₀ hε] at h1; linarith
    linarith
  -- Define ring charge and axial charges at scale `ρ`:
  let q_ring : ℝ := ρ ^ (M + 1) / ((M : ℝ) * γ)
  let c_ring : Fin P → ℝ := fun m =>
    ((legendrePoly (2 * (m.val + 1))).eval 0 / γ) * (ρ ^ M / ρ ^ (2 * (m.val + 1)))
  let target_tilde : Fin P → ℝ := fun m =>
    (c m - c_ring m) * (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2))
  let q_tilde : Fin P → ℝ := fun j => ∑ m : Fin P, target_tilde m * qB m j
  let q_ax : Fin P → ℝ := fun j => ρ ^ (M + 2) * q_tilde j
  -- Verify `target_tilde` is bounded by `T_max` and `|q_tilde j| ≤ Q_max`:
  have htarget_le : ∀ m : Fin P, |target_tilde m| ≤ T_max := by
    intro m
    dsimp only [target_tilde, c_ring]
    have hexp_le : 2 * (m.val + 1) + 1 ≤ M + 2 := by omega
    have hrat1 : ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2) ≤ 1 := by
      rw [div_le_one (pow_pos hρ_pos _)]
      exact pow_le_pow_right₀ hρ_ge1 hexp_le
    have hrat1_nn : 0 ≤ ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2) := by positivity
    have hrat2 : (ρ ^ M / ρ ^ (2 * (m.val + 1))) * (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2)) = ρ⁻¹ := by
      have h1 : ρ ^ (2 * (m.val + 1) + 1) = ρ ^ (2 * (m.val + 1)) * ρ := pow_succ _ _
      have h2 : ρ ^ (M + 2) = ρ ^ M * ρ ^ 2 := by rw [pow_add]
      rw [h1, h2]; field_simp [ne_of_gt hρ_pos]
    have hsplit : (c m - (legendrePoly (2 * (m.val + 1))).eval 0 / γ * (ρ ^ M / ρ ^ (2 * (m.val + 1)))) *
        (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2)) =
        c m * (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2)) -
        ((legendrePoly (2 * (m.val + 1))).eval 0 / γ) * ρ⁻¹ := by
      rw [sub_mul, mul_assoc, hrat2]
    rw [hsplit]
    have hb1 : |c m * (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2))| ≤ |c m| := by
      rw [abs_mul, abs_of_nonneg hrat1_nn]
      exact mul_le_of_le_one_right (abs_nonneg _) hrat1
    have hb2 : |((legendrePoly (2 * (m.val + 1))).eval 0 / γ) * ρ⁻¹| ≤
        |(legendrePoly (2 * (m.val + 1))).eval 0| / γ := by
      rw [abs_mul, abs_div, abs_of_pos hγ_pos, abs_of_pos (inv_pos.mpr hρ_pos)]
      exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (le_of_lt hγ_pos)) (inv_le_one_of_one_le₀ hρ_ge1)
    have hsum_ge : |c m| + |(legendrePoly (2 * (m.val + 1))).eval 0| / γ ≤
        ∑ m' : Fin P, (|c m'| + |(legendrePoly (2 * (m'.val + 1))).eval 0| / γ) :=
      Finset.single_le_sum (f := fun m' : Fin P => |c m'| + |(legendrePoly (2 * (m'.val + 1))).eval 0| / γ)
        (fun m' _ => add_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (le_of_lt hγ_pos)))
        (Finset.mem_univ m)
    calc |c m * (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2)) -
          (legendrePoly (2 * (m.val + 1))).eval 0 / γ * ρ⁻¹|
        ≤ |c m * (ρ ^ (2 * (m.val + 1) + 1) / ρ ^ (M + 2))| +
          |(legendrePoly (2 * (m.val + 1))).eval 0 / γ * ρ⁻¹| := abs_sub _ _
      _ ≤ |c m| + |(legendrePoly (2 * (m.val + 1))).eval 0| / γ := add_le_add hb1 hb2
      _ ≤ T_max := by dsimp only [T_max]; linarith
  have hqtilde_le : ∀ j : Fin P, |q_tilde j| ≤ Q_max := by
    intro j
    dsimp only [q_tilde, Q_max]
    calc |∑ m : Fin P, target_tilde m * qB m j|
        ≤ ∑ m : Fin P, |target_tilde m * qB m j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin P, T_max * |qB m j| := by
          apply Finset.sum_le_sum; intro m _
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (htarget_le m) (abs_nonneg _)
      _ = T_max * ∑ m : Fin P, |qB m j| := (Finset.mul_sum _ _ _).symm
      _ ≤ T_max * ∑ m : Fin P, ∑ j' : Fin P, |qB m j'| := by
          apply mul_le_mul_of_nonneg_left _ hTmax_nn
          apply Finset.sum_le_sum; intro m _
          exact Finset.single_le_sum (f := fun j' : Fin P => |qB m j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  -- Verify exact Vandermonde moment matching for `q_ax`:
  have hax_moment : ∀ m : Fin P,
      2 * ∑ j : Fin P, q_ax j / (u j * ρ) ^ (2 * (m.val + 1) + 1) = c m - c_ring m := by
    intro m
    have hbase : 2 * ∑ j : Fin P, q_tilde j / (u j) ^ (2 * (m.val + 1) + 1) = target_tilde m := by
      dsimp only [q_tilde]
      simp_rw [Finset.sum_div]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ m' : Fin P,
          2 * ∑ j : Fin P, target_tilde m' * qB m' j / u j ^ (2 * (m.val + 1) + 1) =
            target_tilde m' * (if m = m' then 1 else 0) := by
        intro m'
        have hpull : 2 * ∑ j : Fin P, target_tilde m' * qB m' j / u j ^ (2 * (m.val + 1) + 1) =
            target_tilde m' * (2 * ∑ j : Fin P, qB m' j / u j ^ (2 * (m.val + 1) + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hpull, hqB m' m]
      simp_rw [hterm]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_univ m) hnot
    have hfactor : 2 * ∑ j : Fin P, q_ax j / (u j * ρ) ^ (2 * (m.val + 1) + 1) =
        (ρ ^ (M + 2) / ρ ^ (2 * (m.val + 1) + 1)) *
          (2 * ∑ j : Fin P, q_tilde j / (u j) ^ (2 * (m.val + 1) + 1)) := by
      dsimp only [q_ax]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [mul_pow]; ring
    rw [hfactor, hbase]
    dsimp only [target_tilde]
    have hρ1 : ρ ^ (M + 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hρ_pos)
    have hρ2 : ρ ^ (2 * (m.val + 1) + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hρ_pos)
    field_simp [hρ1, hρ2]
  -- Assemble the `chargeCount M = M + P + P` positions `a` and charges `q`:
  let a : Fin (chargeCount M) → Fin 3 → ℝ := fun idx =>
    if h1 : idx.val < M then
      ρ • eRing M ⟨idx.val, h1⟩
    else if h2 : idx.val < M + P then
      (u ⟨idx.val - M, by omega⟩ * ρ) • e3
    else
      (u ⟨idx.val - (M + P), by omega⟩ * ρ) • (-e3)
  let q : Fin (chargeCount M) → ℝ := fun idx =>
    if _h1 : idx.val < M then q_ring
    else if h2 : idx.val < M + P then q_ax ⟨idx.val - M, by omega⟩
    else q_ax ⟨idx.val - (M + P), by omega⟩
  -- Split `coulombPotential a q x` into ring + positive axial + negative axial sums:
  have hpot_split : ∀ x : Fin 3 → ℝ,
      coulombPotential a q x =
        (∑ k : Fin M, q_ring * coulombKernel (ρ • eRing M k) x) +
        (∑ j : Fin P, q_ax j * coulombKernel ((u j * ρ) • e3) x) +
        (∑ j : Fin P, q_ax j * coulombKernel ((u j * ρ) • (-e3)) x) := by
    intro x
    unfold coulombPotential
    have hcongr_top : (∑ k : Fin (chargeCount M), q k * coulombKernel (a k) x) =
        ∑ n ∈ Finset.range (chargeCount M),
          if h : n < chargeCount M then q ⟨n, h⟩ * coulombKernel (a ⟨n, h⟩) x else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro k _; simp [k.isLt]
    have hrange_eq : Finset.range (chargeCount M) =
        Finset.range M ∪ Finset.Ico M (M + P) ∪ Finset.Ico (M + P) (M + P + P) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.range M) (Finset.Ico M (M + P)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hd2 : Disjoint (Finset.range M ∪ Finset.Ico M (M + P)) (Finset.Ico (M + P) (M + P + P)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hcongr_top, hrange_eq, Finset.sum_union hd2, Finset.sum_union hd1]
    congr 1
    · congr 1
      · refine Finset.sum_nbij' (fun n => if h : n < M then ⟨n, h⟩ else ⟨0, by omega⟩) (fun k => k.val) ?_ ?_ ?_ ?_ ?_
        · intro n _; exact Finset.mem_univ _
        · intro k _; exact Finset.mem_range.mpr k.isLt
        · intro n hn; rw [Finset.mem_range] at hn; simp [hn]
        · intro k _; apply Fin.ext; simp [k.isLt]
        · intro n hn
          have hnM : n < M := Finset.mem_range.mp hn
          have hnN : n < chargeCount M := by omega
          simp only [hnN, hnM, ↓reduceDIte, a, q]
      · refine Finset.sum_nbij' (fun n => if h : n - M < P then ⟨n - M, h⟩ else ⟨0, by omega⟩) (fun j => M + j.val) ?_ ?_ ?_ ?_ ?_
        · intro n _; exact Finset.mem_univ _
        · intro j _; rw [Finset.mem_Ico]; omega
        · intro n hn; rw [Finset.mem_Ico] at hn
          have hsub : n - M < P := by omega
          simp only [hsub, ↓reduceDIte]; omega
        · intro j _; apply Fin.ext
          have hsub : M + j.val - M < P := by omega
          simp only [hsub, ↓reduceDIte]; omega
        · intro n hn
          rw [Finset.mem_Ico] at hn
          have hnN : n < chargeCount M := by omega
          have hnotM : ¬ (n < M) := by omega
          have hsub : n - M < P := by omega
          simp only [hnN, hnotM, hn.2, hsub, ↓reduceDIte, a, q]
    · refine Finset.sum_nbij' (fun n => if h : n - (M + P) < P then ⟨n - (M + P), h⟩ else ⟨0, by omega⟩) (fun j => M + P + j.val) ?_ ?_ ?_ ?_ ?_
      · intro n _; exact Finset.mem_univ _
      · intro j _; rw [Finset.mem_Ico]; omega
      · intro n hn; rw [Finset.mem_Ico] at hn
        have hsub : n - (M + P) < P := by omega
        simp only [hsub, ↓reduceDIte]; omega
      · intro j _; apply Fin.ext
        have hsub : M + P + j.val - (M + P) < P := by omega
        simp only [hsub, ↓reduceDIte]; omega
      · intro n hn
        rw [Finset.mem_Ico] at hn
        have hnN : n < chargeCount M := by omega
        have hnot1 : ¬ (n < M) := by omega
        have hnot2 : ¬ (n < M + P) := by omega
        have hsub : n - (M + P) < P := by omega
        simp only [hnN, hnot1, hnot2, hsub, ↓reduceDIte, a, q]
  have houtside : ∀ idx : Fin (chargeCount M), ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), x ≠ a idx := by
    intro idx x hx hEq
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hsq_x : sqNorm3 x ≤ 3 * (B + 1) ^ 2 := by
      unfold sqNorm3
      have h0 : x 0 ^ 2 ≤ (B + 1) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x 0)]) (le_trans (norm_le_pi_norm x 0) hx)
      have h1 : x 1 ^ 2 ≤ (B + 1) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x 1)]) (le_trans (norm_le_pi_norm x 1) hx)
      have h2 : x 2 ^ 2 ≤ (B + 1) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (x 2)]) (le_trans (norm_le_pi_norm x 2) hx)
      linarith
    have hsq_a : ρ ^ 2 ≤ sqNorm3 (a idx) := by
      dsimp only [a]
      split_ifs with h1 h2
      · have hsm : sqNorm3 (ρ • eRing M ⟨idx.val, h1⟩) = ρ ^ 2 * sqNorm3 (eRing M ⟨idx.val, h1⟩) := by
          unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsm, sqNorm3_eRing, mul_one]
      · have hsm : sqNorm3 ((u ⟨idx.val - M, by omega⟩ * ρ) • e3) =
            (u ⟨idx.val - M, by omega⟩ * ρ) ^ 2 * sqNorm3 e3 := by
          unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsm, sqNorm3_e3, mul_one, mul_pow]
        have hu1 : 1 ≤ u ⟨idx.val - M, by omega⟩ ^ 2 := by nlinarith [hu_ge1 ⟨idx.val - M, by omega⟩]
        nlinarith [sq_nonneg ρ]
      · have hsm : sqNorm3 ((u ⟨idx.val - (M + P), by omega⟩ * ρ) • (-e3)) =
            (u ⟨idx.val - (M + P), by omega⟩ * ρ) ^ 2 * sqNorm3 (-e3) := by
          unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsm, sqNorm3_neg, sqNorm3_e3, mul_one, mul_pow]
        have hu1 : 1 ≤ u ⟨idx.val - (M + P), by omega⟩ ^ 2 := by nlinarith [hu_ge1 ⟨idx.val - (M + P), by omega⟩]
        nlinarith [sq_nonneg ρ]
    rw [hEq] at hsq_x
    nlinarith [hρ_32, hB]
  -- Exact decomposition of `coulombPotential a q x` on `closedBall 0 (B + 1)`:
  -- `coulombPotential a q x = C₀ + targetHarmonic M c x + E_tot x`
  -- where `E_tot x` is the weighted sum of the `M + 2P` charge tails!
  let T_ring (k : Fin M) (x : Fin 3 → ℝ) : ℝ :=
    highDegTail D (eRing M k) (ρ⁻¹ • x) + kernelRem3D D (eRing M k) (ρ⁻¹ • x)
  let T_pos (j : Fin P) (x : Fin 3 → ℝ) : ℝ :=
    highDegTail D e3 ((u j * ρ)⁻¹ • x) + kernelRem3D D e3 ((u j * ρ)⁻¹ • x)
  let T_neg (j : Fin P) (x : Fin 3 → ℝ) : ℝ :=
    highDegTail D (-e3) ((u j * ρ)⁻¹ • x) + kernelRem3D D (-e3) ((u j * ρ)⁻¹ • x)
  let C0 : ℝ :=
    (M : ℝ) * (q_ring / ρ) + ∑ j : Fin P, 2 * (q_ax j / (u j * ρ))
  let E_tot (x : Fin 3 → ℝ) : ℝ :=
    (∑ k : Fin M, (q_ring / ρ) * T_ring k x) +
    (∑ j : Fin P, (q_ax j / (u j * ρ)) * T_pos j x) +
    (∑ j : Fin P, (q_ax j / (u j * ρ)) * T_neg j x)
  have huρ_32 : ∀ j : Fin P, 32 * (B + 1 + 1) ≤ u j * ρ := fun j => by
    nlinarith [hu_ge1 j, hρ_32, hB]
  have huρ_pos : ∀ j : Fin P, 0 < u j * ρ := fun j => mul_pos (hu_pos j) hρ_pos
  have hdecomp : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1 + 1),
      coulombPotential a q x = C0 + targetHarmonic M c x + E_tot x := by
    intro x hx
    rw [hpot_split x]
    -- Expand ring sum:
    have hring_exp : (∑ k : Fin M, q_ring * coulombKernel (ρ • eRing M k) x) =
        (M : ℝ) * (q_ring / ρ) +
        (∑ m : Fin P, c_ring m * solidZonal (2 * (m.val + 1)) e3 x) +
        sectoralH M (x 0) (x 1) (x 2) +
        (∑ k : Fin M, (q_ring / ρ) * T_ring k x) := by
      have hterm : ∀ k : Fin M, q_ring * coulombKernel (ρ • eRing M k) x =
          (q_ring / ρ) * (∑ d ∈ Finset.range (D + 1), ρ⁻¹ ^ d * solidZonal d (eRing M k) x) +
          (q_ring / ρ) * T_ring k x := by
        intro k
        rw [coulombKernel_smul_pos hρ_pos, coulombKernel_eq_multipole D (sqNorm3_eRing M k) ((hCring k ρ hρ_32).1 x hx)]
        have hhom : (∑ d ∈ Finset.range (D + 1), solidZonal d (eRing M k) (ρ⁻¹ • x)) =
            ∑ d ∈ Finset.range (D + 1), ρ⁻¹ ^ d * solidZonal d (eRing M k) x := by
          apply Finset.sum_congr rfl; intro d _; exact solidZonal_homog_x d _ x ρ⁻¹
        rw [hhom]
        dsimp only [T_ring]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hpull : (∑ d ∈ Finset.range (D + 1), ∑ k : Fin M, ρ⁻¹ ^ d * solidZonal d (eRing M k) x) =
          ∑ d ∈ Finset.range (D + 1), ρ⁻¹ ^ d * (∑ k : Fin M, solidZonal d (eRing M k) x) := by
        apply Finset.sum_congr rfl; intro d _; rw [← Finset.mul_sum]
      rw [hpull]
      -- Split `range (M + 2)` into `d = 0`, `d = M`, even `d = 2*(m+1)` (`m : Fin P`), and odd `d < M`:
      have hsplit : (∑ d ∈ Finset.range (D + 1), ρ⁻¹ ^ d * ∑ k : Fin M, solidZonal d (eRing M k) x) =
          (M : ℝ) +
          (∑ m : Fin P, ρ⁻¹ ^ (2 * (m.val + 1)) * ((M : ℝ) * (legendrePoly (2 * (m.val + 1))).eval 0 *
            solidZonal (2 * (m.val + 1)) e3 x)) +
          ρ⁻¹ ^ M * ((M : ℝ) * γ * sectoralH M (x 0) (x 1) (x 2)) := by
        -- Separate `d = 0` via `Finset.sum_range_succ'`
        rw [Finset.sum_range_succ']
        have h0 : ρ⁻¹ ^ 0 * ∑ k : Fin M, solidZonal 0 (eRing M k) x = (M : ℝ) := by
          simp [solidZonal_zero]
        rw [h0, add_comm]
        -- Remaining sum over `d ∈ range (M + 1)` with degree `d + 1 ∈ {1, ..., M + 1}`:
        -- Split by `Even (d + 1)` vs `Odd (d + 1)`!
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range D) (fun d => Even (d + 1))]
        -- First part: `Even (d + 1)` bijects with `m : Fin P` via `d = 2*(m+1) - 1 = 2*m + 1`!
        have heven_part : (∑ d ∈ (Finset.range D).filter (fun d => Even (d + 1)),
            ρ⁻¹ ^ (d + 1) * ∑ k : Fin M, solidZonal (d + 1) (eRing M k) x) =
            ∑ m : Fin P, ρ⁻¹ ^ (2 * (m.val + 1)) * ((M : ℝ) * (legendrePoly (2 * (m.val + 1))).eval 0 *
              solidZonal (2 * (m.val + 1)) e3 x) := by
          refine Finset.sum_nbij' (fun d => if h : d / 2 < P then ⟨d / 2, h⟩ else ⟨0, by omega⟩) (fun m => 2 * m.val + 1) ?_ ?_ ?_ ?_ ?_
          · intro d _; exact Finset.mem_univ _
          · intro m _; simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ⟨m.val + 1, by omega⟩⟩
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_range] at hd
            rcases hd.2 with ⟨r, hr⟩
            have hlt : d / 2 < P := by omega
            simp only [hlt, ↓reduceDIte]; omega
          · intro m _; apply Fin.ext
            have hlt : (2 * m.val + 1) / 2 < P := by omega
            simp only [hlt, ↓reduceDIte]; omega
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_range] at hd
            rcases hd.2 with ⟨r, hr⟩
            have hlt : d / 2 < P := by omega
            have hd_eq : d + 1 = 2 * (d / 2 + 1) := by omega
            have hle : 2 * (d / 2 + 1) ≤ M + 1 := by omega
            simp only [hlt, ↓reduceDIte]
            rw [hd_eq, ring_sum_solidZonal_even M hM hodd (d / 2 + 1) hle x]
        -- Second part: `¬ Even (d + 1)` means `Odd (d + 1)`; only `d + 1 = M` (i.e. `d = M - 1`) survives!
        have hodd_part : (∑ d ∈ (Finset.range D).filter (fun d => ¬ Even (d + 1)),
            ρ⁻¹ ^ (d + 1) * ∑ k : Fin M, solidZonal (d + 1) (eRing M k) x) =
            ρ⁻¹ ^ M * ((M : ℝ) * γ * sectoralH M (x 0) (x 1) (x 2)) := by
          have hmem : M - 1 ∈ (Finset.range D).filter (fun d => ¬ Even (d + 1)) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            rw [show M - 1 + 1 = M by omega]
            exact Nat.not_even_iff_odd.mpr hodd
          rw [Finset.sum_eq_single (M - 1)]
          · rw [show M - 1 + 1 = M by omega]
            exact congrArg _ (ring_sum_solidZonal_M M hM hodd x)
          · intro d hd hne
            simp only [Finset.mem_filter, Finset.mem_range] at hd
            have hodd_d : Odd (d + 1) := Nat.not_even_iff_odd.mp hd.2
            have hlt : d + 1 < M := by
              rcases hodd with ⟨t, ht⟩
              rcases hodd_d with ⟨s, hs⟩
              omega
            rw [ring_sum_solidZonal_odd M (by omega) (d + 1) hlt hodd_d x, mul_zero]
          · intro hnot; exact absurd hmem hnot
        rw [heven_part, hodd_part]; ring
      rw [hsplit, mul_add, mul_add, Finset.mul_sum]
      have hMγ_ne : (M : ℝ) * γ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (ne_of_gt hγ_pos)
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
      have hq_div : q_ring / ρ = ρ ^ M / ((M : ℝ) * γ) := by
        dsimp only [q_ring]; rw [pow_succ]; field_simp [hMγ_ne, hρ_ne]
      have hterm_c : (∑ m : Fin P, q_ring / ρ * (ρ⁻¹ ^ (2 * (m.val + 1)) *
          ((M : ℝ) * (legendrePoly (2 * (m.val + 1))).eval 0 * solidZonal (2 * (m.val + 1)) e3 x))) =
          ∑ m : Fin P, c_ring m * solidZonal (2 * (m.val + 1)) e3 x := by
        apply Finset.sum_congr rfl; intro m _
        rw [hq_div, inv_pow]
        dsimp only [c_ring]
        have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
        have hρp_ne : ρ ^ (2 * (m.val + 1)) ≠ 0 := pow_ne_zero _ hρ_ne
        field_simp [hM_ne, hγ_ne, hρp_ne]
      have hsec : q_ring / ρ * (ρ⁻¹ ^ M * ((M : ℝ) * γ * sectoralH M (x 0) (x 1) (x 2))) =
          sectoralH M (x 0) (x 1) (x 2) := by
        rw [hq_div, inv_pow]
        have hρM_ne : ρ ^ M ≠ 0 := pow_ne_zero M hρ_ne
        field_simp [hMγ_ne, hρM_ne]
      rw [hterm_c, hsec]; ring
    -- Expand symmetric axial pairs sum:
    have hax_exp : (∑ j : Fin P, q_ax j * coulombKernel ((u j * ρ) • e3) x) +
        (∑ j : Fin P, q_ax j * coulombKernel ((u j * ρ) • (-e3)) x) =
        (∑ j : Fin P, 2 * (q_ax j / (u j * ρ))) +
        (∑ m : Fin P, (c m - c_ring m) * solidZonal (2 * (m.val + 1)) e3 x) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * T_pos j x) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * T_neg j x) := by
      have hpair : ∀ j : Fin P,
          q_ax j * coulombKernel ((u j * ρ) • e3) x + q_ax j * coulombKernel ((u j * ρ) • (-e3)) x =
          2 * (q_ax j / (u j * ρ)) +
          (∑ m : Fin P, 2 * (q_ax j / (u j * ρ) ^ (2 * (m.val + 1) + 1)) * solidZonal (2 * (m.val + 1)) e3 x) +
          (q_ax j / (u j * ρ)) * T_pos j x + (q_ax j / (u j * ρ)) * T_neg j x := by
        intro j
        rw [coulombKernel_smul_pos (huρ_pos j), coulombKernel_smul_pos (huρ_pos j),
            coulombKernel_eq_multipole D sqNorm3_e3 ((hCpos (u j * ρ) (huρ_32 j)).1 x hx),
            coulombKernel_eq_multipole D (by rw [sqNorm3_neg]; exact sqNorm3_e3) ((hCneg (u j * ρ) (huρ_32 j)).1 x hx)]
        have hsum_pair :
            (∑ d ∈ Finset.range (D + 1), solidZonal d e3 ((u j * ρ)⁻¹ • x)) +
            (∑ d ∈ Finset.range (D + 1), solidZonal d (-e3) ((u j * ρ)⁻¹ • x)) =
            2 + ∑ m : Fin P, 2 * ((u j * ρ)⁻¹ ^ (2 * (m.val + 1))) * solidZonal (2 * (m.val + 1)) e3 x := by
          rw [← Finset.sum_add_distrib, Finset.sum_range_succ']
          have h0 : solidZonal 0 e3 ((u j * ρ)⁻¹ • x) + solidZonal 0 (-e3) ((u j * ρ)⁻¹ • x) = 2 := by
            simp [solidZonal_zero]; norm_num
          rw [h0, add_comm]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range D) (fun d => Even (d + 1))]
          have hodd0 : (∑ d ∈ (Finset.range D).filter (fun d => ¬ Even (d + 1)),
              (solidZonal (d + 1) e3 ((u j * ρ)⁻¹ • x) + solidZonal (d + 1) (-e3) ((u j * ρ)⁻¹ • x))) = 0 := by
            apply Finset.sum_eq_zero; intro d hd
            simp only [Finset.mem_filter] at hd
            have hodd_d : Odd (d + 1) := Nat.not_even_iff_odd.mp hd.2
            rw [solidZonal_neg_a, hodd_d.neg_one_pow]; ring
          rw [hodd0, add_zero]
          refine Finset.sum_nbij' (fun d => if h : d / 2 < P then ⟨d / 2, h⟩ else ⟨0, by omega⟩) (fun m => 2 * m.val + 1) ?_ ?_ ?_ ?_ ?_
          · intro d _; exact Finset.mem_univ _
          · intro m _; simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, ⟨m.val + 1, by omega⟩⟩
          · intro d hd; simp only [Finset.mem_filter, Finset.mem_range] at hd
            rcases hd.2 with ⟨r, hr⟩
            have hlt : d / 2 < P := by omega
            simp only [hlt, ↓reduceDIte]; omega
          · intro m _; apply Fin.ext
            have hlt : (2 * m.val + 1) / 2 < P := by omega
            simp only [hlt, ↓reduceDIte]; omega
          · intro d hd
            simp only [Finset.mem_filter, Finset.mem_range] at hd
            rcases hd.2 with ⟨r, hr⟩
            have hlt : d / 2 < P := by omega
            have hd_eq : d + 1 = 2 * (d / 2 + 1) := by omega
            simp only [hlt, ↓reduceDIte]
            rw [hd_eq, solidZonal_neg_a, Even.neg_one_pow ⟨d / 2 + 1, by omega⟩, one_mul,
                solidZonal_homog_x]
            ring
        have hstep1 : q_ax j * ((u j * ρ)⁻¹ * ((∑ d ∈ Finset.range (D + 1), solidZonal d e3 ((u j * ρ)⁻¹ • x)) +
              highDegTail D e3 ((u j * ρ)⁻¹ • x) + kernelRem3D D e3 ((u j * ρ)⁻¹ • x))) +
            q_ax j * ((u j * ρ)⁻¹ * ((∑ d ∈ Finset.range (D + 1), solidZonal d (-e3) ((u j * ρ)⁻¹ • x)) +
              highDegTail D (-e3) ((u j * ρ)⁻¹ • x) + kernelRem3D D (-e3) ((u j * ρ)⁻¹ • x))) =
            (q_ax j / (u j * ρ)) * ((∑ d ∈ Finset.range (D + 1), solidZonal d e3 ((u j * ρ)⁻¹ • x)) +
              (∑ d ∈ Finset.range (D + 1), solidZonal d (-e3) ((u j * ρ)⁻¹ • x))) +
            (q_ax j / (u j * ρ)) * T_pos j x + (q_ax j / (u j * ρ)) * T_neg j x := by
          dsimp only [T_pos, T_neg]; ring
        rw [hstep1, hsum_pair, mul_add, Finset.mul_sum]
        congr 2; congr 1
        · ring
        · apply Finset.sum_congr rfl; intro m _
          rw [inv_pow, pow_succ]
          have hne : u j * ρ ≠ 0 := ne_of_gt (huρ_pos j)
          field_simp [hne]
      rw [← Finset.sum_add_distrib]
      simp_rw [hpair]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 2; congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro m _
      rw [← Finset.sum_mul, ← hax_moment m, Finset.mul_sum]
    rw [hring_exp, add_assoc, hax_exp]
    dsimp only [C0, E_tot, targetHarmonic]
    have hsum_c : (∑ m : Fin P, c_ring m * solidZonal (2 * (m.val + 1)) e3 x) +
        (∑ m : Fin P, (c m - c_ring m) * solidZonal (2 * (m.val + 1)) e3 x) =
        ∑ m : Fin P, c m * solidZonal (2 * (m.val + 1)) e3 x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    linear_combination hsum_c
  -- Now transfer `C¹` and `C²` bounds from `E_tot` to `coulombPotential a q - targetHarmonic M c`!
  -- First prove `E_tot` has derivatives equal to the sum of the component derivatives and bounded by `K_err / ρ ≤ ε`.
  have hEtot_d1 : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
      HasDerivAt (fun s => E_tot (Function.update x i s))
        ((∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) x i) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) x i) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) x i)) (x i) := by
    intro x hx i
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) =>
      ((hCring k ρ hρ_32).2.1 x hx i).1.const_mul (q_ring / ρ))
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      ((hCpos (u j * ρ) (huρ_32 j)).2.1 x hx i).1.const_mul (q_ax j / (u j * ρ)))
    have h3 := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      ((hCneg (u j * ρ) (huρ_32 j)).2.1 x hx i).1.const_mul (q_ax j / (u j * ρ)))
    exact (h1.add h2).add h3
  have hEtot_d2 : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i l : Fin 3,
      HasDerivAt (fun s =>
        (∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) (Function.update x l s) i) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) (Function.update x l s) i) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) (Function.update x l s) i))
        ((∑ k : Fin M, (q_ring / ρ) * hess3D (T_ring k) x i l) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_pos j) x i l) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_neg j) x i l)) (x l) := by
    intro x hx i l
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) =>
      ((hCring k ρ hρ_32).2.2 x hx i l).1.const_mul (q_ring / ρ))
    have h2 := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      ((hCpos (u j * ρ) (huρ_32 j)).2.2 x hx i l).1.const_mul (q_ax j / (u j * ρ)))
    have h3 := HasDerivAt.fun_sum (u := Finset.univ) (fun j (_ : j ∈ Finset.univ) =>
      ((hCneg (u j * ρ) (huρ_32 j)).2.2 x hx i l).1.const_mul (q_ax j / (u j * ρ)))
    exact (h1.add h2).add h3
  -- Bound the `C¹` and `C²` error sums by `K_err / ρ`:
  have hbound_aux : ∀ (g_ring : Fin M → ℝ) (g_pos g_neg : Fin P → ℝ),
      (∀ k, |g_ring k| ≤ C_ring k / ρ ^ (D + 1)) →
      (∀ j, |g_pos j| ≤ C_pos / (u j * ρ) ^ (D + 1)) →
      (∀ j, |g_neg j| ≤ C_neg / (u j * ρ) ^ (D + 1)) →
      |(∑ k : Fin M, (q_ring / ρ) * g_ring k) +
       (∑ j : Fin P, (q_ax j / (u j * ρ)) * g_pos j) +
       (∑ j : Fin P, (q_ax j / (u j * ρ)) * g_neg j)| ≤ K_err / ρ := by
    intro g_ring g_pos g_neg hgr hgp hgn
    have hMγ_pos : 0 < (M : ℝ) * γ := mul_pos (Nat.cast_pos.mpr (by omega)) hγ_pos
    have hqring_div : q_ring / ρ = ρ ^ M / ((M : ℝ) * γ) := by
      dsimp only [q_ring]; rw [pow_succ]; field_simp [ne_of_gt hMγ_pos, ne_of_gt hρ_pos]
    have h1 : |∑ k : Fin M, (q_ring / ρ) * g_ring k| ≤ ((∑ k : Fin M, C_ring k) / ((M : ℝ) * γ)) / ρ := by
      calc |∑ k : Fin M, (q_ring / ρ) * g_ring k|
          ≤ ∑ k : Fin M, |(q_ring / ρ) * g_ring k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin M, (C_ring k / ((M : ℝ) * γ)) / ρ := by
            apply Finset.sum_le_sum; intro k _
            rw [hqring_div, abs_mul, abs_of_pos (div_pos (pow_pos hρ_pos M) hMγ_pos)]
            calc ρ ^ M / ((M : ℝ) * γ) * |g_ring k|
                ≤ ρ ^ M / ((M : ℝ) * γ) * (C_ring k / ρ ^ (D + 1)) :=
                  mul_le_mul_of_nonneg_left (hgr k) (le_of_lt (div_pos (pow_pos hρ_pos M) hMγ_pos))
              _ = (C_ring k / ((M : ℝ) * γ)) / ρ ^ 2 := by
                  have hD1 : D + 1 = M + 2 := rfl
                  rw [hD1, pow_add]; field_simp [ne_of_gt hMγ_pos, ne_of_gt hρ_pos]
              _ ≤ (C_ring k / ((M : ℝ) * γ)) / ρ := by
                  have hnn : 0 ≤ C_ring k / ((M : ℝ) * γ) := div_nonneg (hCring_nn k) (le_of_lt hMγ_pos)
                  have hsq : ρ ≤ ρ ^ 2 := by nlinarith [hρ_ge1]
                  exact div_le_div_of_nonneg_left hnn hρ_pos hsq
        _ = ((∑ k : Fin M, C_ring k) / ((M : ℝ) * γ)) / ρ := by
            simp_rw [← Finset.sum_div]
    have hax_bnd : ∀ (C0_ax : ℝ) (hC0_nn : 0 ≤ C0_ax) (g : Fin P → ℝ),
        (∀ j, |g j| ≤ C0_ax / (u j * ρ) ^ (D + 1)) →
        |∑ j : Fin P, (q_ax j / (u j * ρ)) * g j| ≤ ((P : ℝ) * Q_max * C0_ax) / ρ := by
      intro C0_ax hC0_nn g hg
      calc |∑ j : Fin P, (q_ax j / (u j * ρ)) * g j|
          ≤ ∑ j : Fin P, |(q_ax j / (u j * ρ)) * g j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin P, (Q_max * C0_ax) / ρ := by
            apply Finset.sum_le_sum; intro j _
            dsimp only [q_ax]
            rw [abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos hρ_pos (M + 2)), abs_of_pos (huρ_pos j)]
            have h1' : ρ ^ (M + 2) * |q_tilde j| / (u j * ρ) * |g j| ≤
                ρ ^ (M + 2) * Q_max / (u j * ρ) * (C0_ax / (u j * ρ) ^ (D + 1)) := by
              apply mul_le_mul
              · exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hqtilde_le j) (pow_nonneg (le_of_lt hρ_pos) _))
                  (le_of_lt (huρ_pos j))
              · exact hg j
              · exact abs_nonneg _
              · exact div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hρ_pos) _) hQmax_nn) (le_of_lt (huρ_pos j))
            refine le_trans h1' ?_
            have hD1 : D + 1 = M + 2 := rfl
            rw [hD1, mul_pow]
            have heq : ρ ^ (M + 2) * Q_max / (u j * ρ) * (C0_ax / (u j ^ (M + 2) * ρ ^ (M + 2))) =
                (Q_max * C0_ax) / (u j ^ (M + 3) * ρ) := by
              have hu_ne : u j ≠ 0 := ne_of_gt (hu_pos j)
              have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
              rw [show M + 3 = (M + 2) + 1 by omega, pow_succ]
              field_simp [hu_ne, hρ_ne]
              ring
            rw [heq]
            have hupow : 1 ≤ u j ^ (M + 3) := one_le_pow₀ (hu_ge1 j)
            exact div_le_div_of_nonneg_left (mul_nonneg hQmax_nn hC0_nn) hρ_pos (by nlinarith [hρ_pos])
        _ = ((P : ℝ) * Q_max * C0_ax) / ρ := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have h2 := hax_bnd C_pos hCpos_nn g_pos hgp
    have h3 := hax_bnd C_neg hCneg_nn g_neg hgn
    have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c =>
      le_trans (abs_add_le (a + b) c) (add_le_add (abs_add_le a b) le_rfl)
    have hsum_bnd := htri (∑ k : Fin M, (q_ring / ρ) * g_ring k)
      (∑ j : Fin P, (q_ax j / (u j * ρ)) * g_pos j)
      (∑ j : Fin P, (q_ax j / (u j * ρ)) * g_neg j)
    have htot : ((∑ k : Fin M, C_ring k) / ((M : ℝ) * γ)) / ρ +
        ((P : ℝ) * Q_max * C_pos) / ρ + ((P : ℝ) * Q_max * C_neg) / ρ = K_err / ρ := by
      dsimp only [K_err]; ring
    linarith
  -- Relate `grad3D` and `hess3D` of `coulombPotential a q` and `targetHarmonic M c` on `closedBall 0 (B + 1)`
  -- using `hdecomp` on the open neighborhood `ball 0 (B + 2)`!
  have hgrad_diff : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), ∀ i : Fin 3,
      grad3D (coulombPotential a q) x i - grad3D (targetHarmonic M c) x i =
        (∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) x i) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) x i) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) x i) := by
    intro x hx i
    have hx_open : x ∈ Metric.ball (0 : Fin 3 → ℝ) (B + 1 + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have hev : (fun s => coulombPotential a q (Function.update x i s)) =ᶠ[nhds (x i)]
        (fun s => C0 + targetHarmonic M c (Function.update x i s) + E_tot (Function.update x i s)) := by
      have hcont : Continuous (fun s : ℝ => Function.update x i s) := by
        rw [continuous_pi_iff]; intro j
        by_cases hj : j = i
        · subst hj; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hj] using continuous_const
      have hmem : (fun s : ℝ => Function.update x i s) ⁻¹' Metric.ball (0 : Fin 3 → ℝ) (B + 1 + 1) ∈ nhds (x i) := by
        apply IsOpen.mem_nhds (Metric.isOpen_ball.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hx_open
      filter_upwards [hmem] with s hs
      exact hdecomp _ (Metric.ball_subset_closedBall hs)
    have hd_rhs : HasDerivAt (fun s => C0 + targetHarmonic M c (Function.update x i s) + E_tot (Function.update x i s))
        (0 + grad3D (targetHarmonic M c) x i +
          ((∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) x i) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) x i) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) x i))) (x i) :=
      ((hasDerivAt_const (x i) C0).add ((isSmoothC2_targetHarmonic M c).hasDeriv1 x i)).add (hEtot_d1 x hx i)
    have hdg : grad3D (coulombPotential a q) x i =
        grad3D (targetHarmonic M c) x i +
        ((∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) x i) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) x i) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) x i)) := by
      change deriv (fun s => coulombPotential a q (Function.update x i s)) (x i) = _
      rw [Filter.EventuallyEq.deriv_eq hev, hd_rhs.deriv, zero_add]
    linarith
  have hhess_diff : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i l : Fin 3,
      hess3D (coulombPotential a q) x i l - hess3D (targetHarmonic M c) x i l =
        (∑ k : Fin M, (q_ring / ρ) * hess3D (T_ring k) x i l) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_pos j) x i l) +
        (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_neg j) x i l) := by
    intro x hx i l
    have hx_open : x ∈ Metric.ball (0 : Fin 3 → ℝ) (B + 1) := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_zero_right] at hx; linarith
    have hev : (fun s => grad3D (coulombPotential a q) (Function.update x l s) i) =ᶠ[nhds (x l)]
        (fun s => grad3D (targetHarmonic M c) (Function.update x l s) i +
          ((∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) (Function.update x l s) i) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) (Function.update x l s) i) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) (Function.update x l s) i))) := by
      have hcont : Continuous (fun s : ℝ => Function.update x l s) := by
        rw [continuous_pi_iff]; intro j
        by_cases hj : j = l
        · subst hj; simpa [Function.update] using continuous_id'
        · simpa [Function.update, hj] using continuous_const
      have hmem : (fun s : ℝ => Function.update x l s) ⁻¹' Metric.ball (0 : Fin 3 → ℝ) (B + 1) ∈ nhds (x l) := by
        apply IsOpen.mem_nhds (Metric.isOpen_ball.preimage hcont)
        simpa [Set.mem_preimage, Function.update_eq_self] using hx_open
      filter_upwards [hmem] with s hs
      have hd := hgrad_diff _ (Metric.ball_subset_closedBall hs) i
      linarith
    have hx' : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    have hd_rhs : HasDerivAt (fun s => grad3D (targetHarmonic M c) (Function.update x l s) i +
          ((∑ k : Fin M, (q_ring / ρ) * grad3D (T_ring k) (Function.update x l s) i) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_pos j) (Function.update x l s) i) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * grad3D (T_neg j) (Function.update x l s) i)))
        (hess3D (targetHarmonic M c) x i l +
          ((∑ k : Fin M, (q_ring / ρ) * hess3D (T_ring k) x i l) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_pos j) x i l) +
           (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_neg j) x i l))) (x l) :=
      ((isSmoothC2_targetHarmonic M c).hasDeriv2 x i l).add (hEtot_d2 x hx' i l)
    have hdh : hess3D (coulombPotential a q) x i l =
        hess3D (targetHarmonic M c) x i l +
        ((∑ k : Fin M, (q_ring / ρ) * hess3D (T_ring k) x i l) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_pos j) x i l) +
         (∑ j : Fin P, (q_ax j / (u j * ρ)) * hess3D (T_neg j) x i l)) := by
      change deriv (fun s => grad3D (coulombPotential a q) (Function.update x l s) i) (x l) = _
      rw [Filter.EventuallyEq.deriv_eq hev, hd_rhs.deriv]
    linarith
  refine ⟨a, q, houtside, fun x hx => ⟨?_, ?_⟩⟩
  · intro i
    have hx' : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    rw [hgrad_diff x hx' i]
    exact le_trans (hbound_aux _ _ _
      (fun k => ((hCring k ρ hρ_32).2.1 x hx' i).2)
      (fun j => ((hCpos (u j * ρ) (huρ_32 j)).2.1 x hx' i).2)
      (fun j => ((hCneg (u j * ρ) (huρ_32 j)).2.1 x hx' i).2)) hρ_err
  · intro i l
    have hx' : x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1) :=
      Metric.closedBall_subset_closedBall (by linarith) hx
    rw [hhess_diff x hx i l]
    exact le_trans (hbound_aux _ _ _
      (fun k => ((hCring k ρ hρ_32).2.2 x hx' i l).2)
      (fun j => ((hCpos (u j * ρ) (huρ_32 j)).2.2 x hx' i l).2)
      (fun j => ((hCneg (u j * ρ) (huρ_32 j)).2.2 x hx' i l).2)) hρ_err

end MaxwellSigned

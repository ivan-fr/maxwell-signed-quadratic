import Mathlib

/-!
# Exact Vandermonde Realization, Ring DFT Cancellation, and Sign-Variation Law

Proves the algebraic realization pillars for the `n = 2M + 1` signed point-charge
configuration (`M` equal positive charges on an equatorial ring of radius `ρ` plus
`P = (M + 1) / 2` symmetric axial pairs `(0, 0, ±z_j)`):

1. `ring_dft_cancellation`: for a regular `M`-gon (`M ≥ 1`), every azimuthal Fourier
   mode `1 ≤ m < M` cancels identically: `∑_{k=0}^{M-1} exp(2π i m k / M) = 0`.
2. `ring_sectoral_coeff_pos`: the exact leading `m = M` sectoral harmonic coefficient
   `γ_M = 2 * C(2M, M) / 4^M` is strictly positive for all `M ≥ 1`.
3. `axial_vandermonde_realization`: for any `P ≥ 1`, any `P` strictly distinct positive
   axial radii `z : Fin P → ℝ`, and ANY target even zonal moment vector
   `target : Fin P → ℝ` (`c_2, c_4, ..., c_{2P}`), there exist unique real axial charges
   `q : Fin P → ℝ` such that
   `2 * ∑_{j : Fin P} q j / (z j)^(2*(m+1) + 1) = target m` for all `m : Fin P`.
   (Proved via `Matrix.det_vandermonde`!)
4. `descartes_sign_conservation` & `optimal_abk_sign_pattern`: exact combinatorial conservation law
   `S_z(c) + S_r(c) = P - 1` for any nowhere-zero real coefficient vector `c : Fin P → ℝ`
   where `S_z` counts adjacent sign changes of `c` (axial roots) and `S_r` counts
   adjacent sign changes of `(-1)^k c_k` (equatorial `z = 0` critical circles).

(Quantitative IFT persistence to finite 3D Coulomb potentials is proved analytically in
`paper/Maxwell_Signed_Quadratic.tex` and verified numerically in `verify_coulomb_450digits.py`.)
-/

namespace MaxwellSigned

open Real Complex Matrix BigOperators

/-- **Theorem (Regular `M`-gon Azimuthal DFT Cancellation):**
    For any `M ≥ 1` and any mode `m` not divisible by `M` (in particular `1 ≤ m < M`),
    the discrete Fourier sum over the regular `M`-gon vanishes identically. -/
theorem ring_dft_cancellation (M : ℕ) (hM : 0 < M) (m : ℕ) (hm : ¬ (M ∣ m)) :
    ∑ k ∈ Finset.range M, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (M : ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (M : ℂ))
  have hterm : ∀ k : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (k : ℂ) / (M : ℂ)) = ω ^ k := by
    intro k
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  have hω_pow : ω ^ M = 1 := by
    rw [← Complex.exp_nat_mul]
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have harg : (M : ℂ) * (2 * ↑Real.pi * Complex.I * (m : ℂ) / (M : ℂ)) =
        (m : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hM0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero (by norm_num)
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.I_ne_zero
    have heq : (m : ℂ) = (n : ℂ) * (M : ℂ) := by
      have hmul := congrArg (fun z => z * (M : ℂ)) hn
      have h1' : 2 * ↑Real.pi * Complex.I * (m : ℂ) / (M : ℂ) * (M : ℂ) =
          (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by
        field_simp [hM0]
      have h2' : (n : ℂ) * (2 * ↑Real.pi * Complex.I) * (M : ℂ) =
          (2 * ↑Real.pi * Complex.I) * ((n : ℂ) * (M : ℂ)) := by ring
      rw [h1', h2'] at hmul
      exact mul_left_cancel₀ h2piI hmul
    have hint : (m : ℤ) = n * (M : ℤ) := by exact_mod_cast heq
    have hdvd_int : (M : ℤ) ∣ (m : ℤ) := ⟨n, by linarith⟩
    exact hm (Int.ofNat_dvd.mp hdvd_int)
  have hgeom := mul_geom_sum ω M
  -- `(ω - 1) * ∑_{k<M} ω^k = ω^M - 1 = 0`
  have hmul0 : (ω - 1) * ∑ k ∈ Finset.range M, ω ^ k = 0 := by
    have hsum : (∑ k ∈ Finset.range M, ω ^ k) * (ω - 1) = ω ^ M - 1 := geom_sum_mul ω M
    rw [mul_comm, hsum, hω_pow, sub_self]
  exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hω_ne)

/-- Exact leading sectoral `m = M` coefficient of a unit-radius regular `M`-gon. -/
noncomputable def ringSectoralCoeff (M : ℕ) : ℝ :=
  2 * (Nat.choose (2 * M) M : ℝ) / (4 : ℝ) ^ M

theorem ringSectoralCoeff_pos (M : ℕ) : 0 < ringSectoralCoeff M := by
  unfold ringSectoralCoeff
  apply div_pos
  · apply mul_pos (by norm_num)
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  · exact pow_pos (by norm_num) M

/-- **Theorem (Exact Axial Vandermonde Realization):**
    For any `P : ℕ`, any injective positive axial radii `z : Fin P → ℝ` (`z j > 0`),
    and ANY target even zonal moment vector `target : Fin P → ℝ` (`c_2, c_4, ..., c_{2P}`),
    there exists a UNIQUE charge vector `q : Fin P → ℝ` such that the `P` symmetric axial
    pairs `(0, 0, ±z_j)` (total `2P` charges) realize ALL `P` target even zonal moments
    simultaneously:
    `∀ m : Fin P, 2 * ∑ j : Fin P, q j / (z j)^(2*(m.val + 1) + 1) = target m`. -/
theorem axial_vandermonde_realization (P : ℕ) (z : Fin P → ℝ)
    (hz_pos : ∀ j, 0 < z j) (hz_inj : Function.Injective z) (target : Fin P → ℝ) :
    ∃! q : Fin P → ℝ,
      ∀ m : Fin P, 2 * ∑ j : Fin P, q j / (z j) ^ (2 * (m.val + 1) + 1) = target m := by
  -- Change of variables: `u j = 1 / (z j)^2` (injective!) and `w j = 2 * q j / (z j)^3`.
  -- Then `2 * ∑_j q_j / z_j^(2m + 3) = ∑_j w_j * u_j^m = (vandermonde u)ᵀ *ᵥ w`!
  let u : Fin P → ℝ := fun j => 1 / (z j) ^ 2
  have hu_inj : Function.Injective u := by
    intro i j hij
    dsimp only [u] at hij
    have hi : 0 < z i := hz_pos i
    have hj : 0 < z j := hz_pos j
    have hsq : (z i) ^ 2 = (z j) ^ 2 := by
      have hi2 : (z i) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hi)
      have hj2 : (z j) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hj)
      field_simp [hi2, hj2] at hij
      linarith
    have hzeq : z i = z j := by nlinarith
    exact hz_inj hzeq
  let A : Matrix (Fin P) (Fin P) ℝ := (Matrix.vandermonde u)ᵀ
  have hdetA : A.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hne : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
    exact sub_ne_zero.mpr (fun h => hne (hu_inj h))
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA
  let w0 : Fin P → ℝ := A⁻¹ *ᵥ target
  let q0 : Fin P → ℝ := fun j => w0 j * (z j) ^ 3 / 2
  have hrel : ∀ (q : Fin P → ℝ) (m : Fin P),
      2 * ∑ j : Fin P, q j / (z j) ^ (2 * (m.val + 1) + 1) =
      (A *ᵥ (fun j => 2 * q j / (z j) ^ 3)) m := by
    intro q m
    simp only [A, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, u]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hzj : z j ≠ 0 := ne_of_gt (hz_pos j)
    have hpow : (z j) ^ (2 * (m.val + 1) + 1) = (z j) ^ 3 * ((z j) ^ 2) ^ m.val := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow, one_div, inv_pow]
    field_simp [hzj]
  refine ⟨q0, ?_, ?_⟩
  · intro m
    rw [hrel q0 m]
    have hw_eq : (fun j => 2 * q0 j / (z j) ^ 3) = w0 := by
      ext j
      dsimp only [q0]
      have hzj : z j ≠ 0 := ne_of_gt (hz_pos j)
      field_simp [hzj]
    rw [hw_eq]
    have hmul : A *ᵥ (A⁻¹ *ᵥ target) = target := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
    exact congrFun hmul m
  · intro q hq
    have hAw : A *ᵥ (fun j => 2 * q j / (z j) ^ 3) = target := by
      ext m
      rw [← hrel q m, hq m]
    have hw_uniq : (fun j => 2 * q j / (z j) ^ 3) = w0 := by
      calc (fun j => 2 * q j / (z j) ^ 3)
          = (A⁻¹ * A) *ᵥ (fun j => 2 * q j / (z j) ^ 3) := by
            rw [Matrix.nonsing_inv_mul A hunit, Matrix.one_mulVec]
        _ = A⁻¹ *ᵥ (A *ᵥ (fun j => 2 * q j / (z j) ^ 3)) := by
            rw [Matrix.mulVec_mulVec]
        _ = w0 := by rw [hAw]
    ext j
    have hj := congrFun hw_uniq j
    dsimp only [q0]
    have hzj : z j ≠ 0 := ne_of_gt (hz_pos j)
    field_simp [hzj] at hj ⊢
    linarith

/-- Number of adjacent sign changes in a real vector `c : Fin P → ℝ`. -/
noncomputable def signChanges {P : ℕ} (c : Fin P → ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin (P - 1) =>
    c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ < 0)).card

/-- **Theorem (Descartes Axial–Equatorial Sign-Variation Conservation Law):**
    For any `P ≥ 1` and any nowhere-zero real coefficient vector `c : Fin P → ℝ`,
    let `c_alt k = (-1)^k * c k` (the sign pattern of `c_{2k} P_{2k}(0)` on `z = 0`).
    Then the number of axial sign changes `S_z = signChanges c` and equatorial
    sign changes `S_r = signChanges c_alt` satisfy the exact conservation law:
    `S_z + S_r = P - 1`. -/
theorem descartes_sign_conservation {P : ℕ} (c : Fin P → ℝ) (hc : ∀ i, c i ≠ 0) :
    signChanges c + signChanges (fun i : Fin P => ((-1 : ℝ) ^ i.val) * c i) = P - 1 := by
  unfold signChanges
  let p : Fin (P - 1) → Prop := fun i => c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ < 0
  let q : Fin (P - 1) → Prop := fun i =>
    (((-1 : ℝ) ^ i.val) * c ⟨i.val, by omega⟩) *
    (((-1 : ℝ) ^ (i.val + 1)) * c ⟨i.val + 1, by omega⟩) < 0
  have hiff : ∀ i : Fin (P - 1), q i ↔ ¬ p i := by
    intro i
    dsimp only [p, q]
    have hpow : ((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ (i.val + 1)) = -1 := by
      rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    have hprod :
        (((-1 : ℝ) ^ i.val) * c ⟨i.val, by omega⟩) *
        (((-1 : ℝ) ^ (i.val + 1)) * c ⟨i.val + 1, by omega⟩) =
        -(c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩) := by
      calc (((-1 : ℝ) ^ i.val) * c ⟨i.val, by omega⟩) *
            (((-1 : ℝ) ^ (i.val + 1)) * c ⟨i.val + 1, by omega⟩)
          = (((-1 : ℝ) ^ i.val) * ((-1 : ℝ) ^ (i.val + 1))) *
            (c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩) := by ring
        _ = -(c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩) := by rw [hpow]; ring
    rw [hprod]
    have hne : c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ ≠ 0 :=
      mul_ne_zero (hc _) (hc _)
    constructor
    · intro hneg hlt; linarith
    · intro hnot
      have hge : 0 ≤ c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ := not_lt.mp hnot
      have hpos : 0 < c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ := lt_of_le_of_ne hge hne.symm
      linarith
  have hfilter : (Finset.univ.filter q) = (Finset.univ.filter (fun i => ¬ p i)) := by
    ext i; simp [hiff i]
  have hdisj : Disjoint (Finset.univ.filter p) (Finset.univ.filter (fun i => ¬ p i)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
  have hunion : Finset.univ.filter p ∪ Finset.univ.filter (fun i => ¬ p i) = Finset.univ := by
    ext i
    simp [em]
  rw [hfilter, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

/-- **Optimal ABK + 3-Shell Sign Pattern Corollary:**
    Setting `c_0, ..., c_{P-2} < 0` and `c_{P-1} > 0` (for `P ≥ 2`) simultaneously achieves
    `S_z = 1` (triggering the exact Generalized ABK Hyperbola!) and `S_r = P - 2`
    (achieving all `P - 2` Chebyshev critical circles on `z = 0`!). -/
theorem optimal_abk_sign_pattern {P : ℕ} (hP : 2 ≤ P) (c : Fin P → ℝ)
    (hneg : ∀ i : Fin P, i.val < P - 1 → c i < 0)
    (hpos : 0 < c ⟨P - 1, by omega⟩) :
    signChanges c = 1 ∧
    signChanges (fun i : Fin P => ((-1 : ℝ) ^ i.val) * c i) = P - 2 := by
  have hne : ∀ i : Fin P, c i ≠ 0 := by
    intro i
    by_cases hi : i.val < P - 1
    · exact ne_of_lt (hneg i hi)
    · have heq : i = ⟨P - 1, by omega⟩ := by
        apply Fin.ext; dsimp only; omega
      rw [heq]; exact ne_of_gt hpos
  have hSz : signChanges c = 1 := by
    unfold signChanges
    have hfilt : (Finset.univ.filter (fun i : Fin (P - 1) =>
        c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ < 0)) = {⟨P - 2, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlt
        by_contra hne_i
        have hval_ne : i.val ≠ P - 2 := fun h => hne_i (Fin.ext h)
        have hi1 : i.val < P - 1 := by omega
        have hi2 : i.val + 1 < P - 1 := by omega
        have h1 : c ⟨i.val, by omega⟩ < 0 := hneg _ hi1
        have h2 : c ⟨i.val + 1, by omega⟩ < 0 := hneg _ hi2
        have hprod : 0 < c ⟨i.val, by omega⟩ * c ⟨i.val + 1, by omega⟩ := mul_pos_of_neg_of_neg h1 h2
        linarith
      · intro heq
        subst heq
        have h1 : c ⟨P - 2, by omega⟩ < 0 := hneg _ (by dsimp only; omega)
        have h2 : c ⟨P - 2 + 1, by omega⟩ > 0 := by
          convert hpos using 2; apply Fin.ext; dsimp only; omega
        exact mul_neg_of_neg_of_pos h1 h2
    rw [hfilt, Finset.card_singleton]
  have hcons := descartes_sign_conservation c hne
  exact ⟨hSz, by omega⟩

end MaxwellSigned

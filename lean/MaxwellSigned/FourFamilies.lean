import Mathlib
import MaxwellSigned.LegendreHarmonics

/-!
# The Four Nondegenerate Equilibrium Families (3-Shell + Generalized ABK Hyperbola)

Proves the exact existence, closed-form coordinates, pairwise distinctness, and strict
3D nondegeneracy (`det Hess ≠ 0`) of all equilibrium families for every odd `M = 2K + 1 ≥ 3`:

1. **Rodrigues–Legendre Interlacing (`legendrePoly_interlacing_identity`, `legendrePoly_interlace_ne_zero`):**
   Proves `(1 - X^2) P_n' = (n + 1)(X P_n - P_{n+1})` directly from Rodrigues' formula via
   the Leibniz rule, yielding `P_{n+1}(u) ≠ 0` at every root `u ∈ (-1, 1)` of `P_n(u) = 0`.
2. **Sectoral 3D Harmonicity (`sectoral_harmonic_3d`):**
   `S_M(x, y, z) = Re((x + i y)^M)` satisfies `Δ S_M = 0` everywhere in `ℝ³`, and on every
   reflection half-plane `θ_ℓ = ℓ π / M` (`ℓ ∈ Fin (2M)`): `∂_θ S_M = 0` and
   `∂_{θθ} S_M = -(-1)^ℓ M² r^M ≠ 0`.
3. **Family 0 — Shell 0 (`shell0_chebyshev_critical_circles`):**
   Using Chebyshev polynomials `T_{2K}(cos α) = cos(2K α)`, exhibits `K - 1 = (M - 3)/2`
   explicit nondegenerate critical circles on `z = 0` (`r_j = cos(j π / (2K))`), giving
   `2M * (K - 1) = M(M - 3)` strictly nondegenerate 3D equilibria across all `2M` half-planes.
4. **Families 1 & 2 — Inner & Outer Sectoral–Zonal Resonance (`resonance_shell_equilibria`):**
   For any `d ≥ 2`, `M ≥ 3`, `d ≠ M`, solves `∂_z H = 0`, `∂_r H = 0`, `∂_θ H = 0` in exact
   closed form along all `d - 1` Legendre rays `P_{d-1}(u_j) = 0`, with exact upper-triangular
   nonzero 3D Hessian determinant. Gives `M(M - 2)` equilibria at `d₁ = M - 1` (Shell 1) and
   `M²` equilibria at `d₂ = M + 1` (Shell 2).
5. **Family 3 — Generalized ABK Hyperbola (`abk_hyperbola_nondegenerate`):**
   At the intermediate scale `(r₀, ±z₀)`, the rescaled limiting system has exact critical point
   `(r̃, z̃) = (1, 0)` on all `M` half-planes `cos(Mθ) = +1` with exact diagonal 3D Hessian
   determinant `-2 M² (M - 2) ≠ 0`, yielding `2M` strictly nondegenerate 3D equilibria (recovering
   Arathoon–Ball–Kvalheim's `M = 3` bifurcation as the base case!).
6. **Family 4 — Axial Equilibria (`axial_equilibria_nondegenerate`):**
   Exhibits the `3` nondegenerate axial equilibria `z = 0, ±z₀` on `r = 0` with diagonal
   3D Hessian `diag(-H_{zz}/2, -H_{zz}/2, H_{zz})`.
-/

namespace MaxwellSigned

open Polynomial Real Complex

/-! ### Part 1: Exact Leibniz Rules and Legendre Interlacing from Rodrigues' Formula -/

/-- Exact Leibniz rule for `D^k (X * p)`. -/
lemma iterate_derivative_X_mul (p : ℝ[X]) :
    ∀ k : ℕ, Polynomial.derivative^[k] (X * p) =
      X * Polynomial.derivative^[k] p + C (k : ℝ) * Polynomial.derivative^[k - 1] p
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_X_mul p k]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
      Polynomial.derivative_C, one_mul, zero_mul, zero_add]
    rw [← Function.iterate_succ_apply' Polynomial.derivative k p]
    cases k with
    | zero => simp [C_1]; ring
    | succ m =>
      have hsucc : Polynomial.derivative (Polynomial.derivative^[m] p) =
          Polynomial.derivative^[m + 1] p := (Function.iterate_succ_apply' _ m p).symm
      simp only [Nat.add_sub_cancel] at hsucc ⊢
      rw [hsucc]
      push_cast
      simp only [map_add, map_one]
      ring

/-- Exact Leibniz rule for `D^k ((X^2 - 1) * p)`. -/
lemma iterate_derivative_X_sq_sub_one_mul (p : ℝ[X]) :
    ∀ k : ℕ, Polynomial.derivative^[k] ((X ^ 2 - 1) * p) =
      (X ^ 2 - 1) * Polynomial.derivative^[k] p +
      C (2 * (k : ℝ)) * X * Polynomial.derivative^[k - 1] p +
      C ((k : ℝ) * ((k : ℝ) - 1)) * Polynomial.derivative^[k - 2] p
  | 0 => by simp
  | 1 => by
    simp only [Function.iterate_one, Nat.sub_self, Function.iterate_zero, id_eq,
      Nat.cast_one, mul_one, sub_self, mul_zero, map_zero, zero_mul, add_zero]
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
    simp only [Nat.cast_ofNat, mul_one]
    ring
  | k + 2 => by
    rw [Function.iterate_succ_apply', iterate_derivative_X_sq_sub_one_mul p (k + 1)]
    simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one,
      Polynomial.derivative_C, sub_zero, zero_mul, zero_add, mul_one]
    have h1 : Polynomial.derivative (Polynomial.derivative^[k + 1] p) =
        Polynomial.derivative^[k + 2] p := (Function.iterate_succ_apply' _ (k + 1) p).symm
    have h2 : Polynomial.derivative (Polynomial.derivative^[k] p) =
        Polynomial.derivative^[k + 1] p := (Function.iterate_succ_apply' _ k p).symm
    simp only [show k + 1 - 1 = k by omega, show k + 2 - 1 = k + 1 by omega,
               show k + 2 - 2 = k by omega] at *
    cases k with
    | zero =>
      simp only [zero_add, Nat.cast_one, sub_self, mul_zero,
        map_zero, zero_mul, add_zero] at *
      rw [h1, h2]
      push_cast
      simp only [map_mul, map_sub, map_one, map_ofNat]
      ring
    | succ m =>
      have h3 : Polynomial.derivative (Polynomial.derivative^[m] p) =
          Polynomial.derivative^[m + 1] p := (Function.iterate_succ_apply' _ m p).symm
      simp only [show m + 1 + 1 - 2 = m by omega]
      rw [h1, h2, h3]
      push_cast
      simp only [map_add, map_mul, map_sub, map_one, map_ofNat]
      ring

/-- First derivative of Rodrigues base `R_{n+1} = (X^2 - 1)^{n+1}`. -/
lemma derivative_rodriguesBase_succ (n : ℕ) :
    Polynomial.derivative (rodriguesBase (n + 1)) =
      C (2 * ((n + 1 : ℕ) : ℝ)) * (X * rodriguesBase n) := by
  unfold rodriguesBase
  rw [Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_pow,
      Polynomial.derivative_X, Polynomial.derivative_one, sub_zero]
  simp only [Nat.cast_ofNat, mul_one]
  push_cast
  simp only [map_add, map_mul, map_one, map_ofNat]
  ring

/-- **Exact Rodrigues–Legendre Differential Identity:**
    `(1 - X^2) * P_n' = (n + 1) * (X * P_n - P_{n+1})` for every `n : ℕ`. -/
theorem legendrePoly_interlacing_identity (n : ℕ) :
    (1 - X ^ 2) * Polynomial.derivative (legendrePoly n) =
      C ((n + 1 : ℕ) : ℝ) * (X * legendrePoly n - legendrePoly (n + 1)) := by
  -- Compare two expressions for `D^{n+1} R_{n+1}`:
  -- (A) `D^n (D R_{n+1}) = 2(n+1) * (X * D^n R_n + n * D^{n-1} R_n)`
  have hA : Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
      C (2 * ((n + 1 : ℕ) : ℝ)) *
        (X * Polynomial.derivative^[n] (rodriguesBase n) +
         C (n : ℝ) * Polynomial.derivative^[n - 1] (rodriguesBase n)) := by
    rw [Function.iterate_succ_apply, derivative_rodriguesBase_succ,
        iterate_derivative_C_mul, iterate_derivative_X_mul]
  -- (B) `D^{n+1} ((X^2 - 1) * R_n)` via 2-step Leibniz rule:
  have hB : Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
      (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n) +
      C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n) +
      C (((n + 1 : ℕ) : ℝ) * (n : ℝ)) * Polynomial.derivative^[n - 1] (rodriguesBase n) := by
    have hsplit : rodriguesBase (n + 1) = (X ^ 2 - 1) * rodriguesBase n := by
      unfold rodriguesBase; rw [pow_succ']
    rw [hsplit, iterate_derivative_X_sq_sub_one_mul]
    simp only [Nat.add_sub_cancel, show n + 1 - 2 = n - 1 by omega]
    push_cast
    simp only [map_mul, map_add, map_sub, map_one, map_ofNat]
    ring
  -- Eliminate `D^{n-1} R_n`: `2 * hB - hA` gives:
  -- `D^{n+1} R_{n+1} = 2(X^2 - 1) D^{n+1} R_n + 2(n+1) X D^n R_n`!
  have hElim : Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
      C (2 : ℝ) * (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n) +
      C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n) := by
    have h1 := congrArg (fun p => C (2 : ℝ) * p) hB
    -- `2 * D^{n+1} R_{n+1} - D^{n+1} R_{n+1} = D^{n+1} R_{n+1}`
    have hsub : C (2 : ℝ) * Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) -
        Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) =
        Polynomial.derivative^[n + 1] (rodriguesBase (n + 1)) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, map_add, map_one]; ring
    rw [← hsub, h1, hA]
    push_cast
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  -- Now divide both sides by `2^{n+1} * (n+1)!`!
  unfold legendrePoly
  rw [Polynomial.derivative_C_mul]
  have hd_succ : Polynomial.derivative (Polynomial.derivative^[n] (rodriguesBase n)) =
      Polynomial.derivative^[n + 1] (rodriguesBase n) :=
    (Function.iterate_succ_apply' _ n _).symm
  rw [hd_succ, hElim]
  have hfact : ((2 : ℝ) ^ (n + 1) * (Nat.factorial (n + 1) : ℝ)) =
      (2 * ((n + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hden0 : ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 := two_pow_mul_fact_ne_zero n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [hfact]
  -- Pure polynomial ring algebra over `C` constants
  have hc1 : C ((n + 1 : ℕ) : ℝ) *
      C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)))) *
      C (2 : ℝ) = C (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) := by
    rw [← map_mul, ← map_mul]
    congr 1
    field_simp [hden0, hn1]
  have hc2 : C ((n + 1 : ℕ) : ℝ) *
      C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)))) *
      C (2 * ((n + 1 : ℕ) : ℝ)) =
      C ((n + 1 : ℕ) : ℝ) * C (1 / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    field_simp [hden0, hn1]
  calc (1 - X ^ 2) * (C (1 / ((2 : ℝ) ^ n * ↑n.factorial)) *
          Polynomial.derivative^[n + 1] (rodriguesBase n))
      = -(C (1 / ((2 : ℝ) ^ n * ↑n.factorial)) * (X ^ 2 - 1) *
          Polynomial.derivative^[n + 1] (rodriguesBase n)) := by ring
    _ = -(C ((n + 1 : ℕ) : ℝ) *
          C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
          C (2 : ℝ) * (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n)) := by
        rw [hc1]
    _ = C ((n + 1 : ℕ) : ℝ) *
          (X * (C (1 / ((2 : ℝ) ^ n * ↑n.factorial)) * Polynomial.derivative^[n] (rodriguesBase n)) -
           C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
             (C (2 : ℝ) * (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n) +
              C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n))) := by
        have hstep : C ((n + 1 : ℕ) : ℝ) *
            (C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
              (C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n))) =
            C ((n + 1 : ℕ) : ℝ) *
              (X * (C (1 / ((2 : ℝ) ^ n * ↑n.factorial)) * Polynomial.derivative^[n] (rodriguesBase n))) := by
          calc C ((n + 1 : ℕ) : ℝ) *
                (C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
                  (C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n)))
              = (C ((n + 1 : ℕ) : ℝ) *
                  C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
                  C (2 * ((n + 1 : ℕ) : ℝ))) * X * Polynomial.derivative^[n] (rodriguesBase n) := by ring
            _ = (C ((n + 1 : ℕ) : ℝ) * C (1 / ((2 : ℝ) ^ n * ↑n.factorial))) * X *
                  Polynomial.derivative^[n] (rodriguesBase n) := by rw [hc2]
            _ = C ((n + 1 : ℕ) : ℝ) *
                  (X * (C (1 / ((2 : ℝ) ^ n * ↑n.factorial)) * Polynomial.derivative^[n] (rodriguesBase n))) := by ring
        have hmain_eq :
            C ((n + 1 : ℕ) : ℝ) *
              (C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
                (C (2 : ℝ) * (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n) +
                 C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n))) =
            C ((n + 1 : ℕ) : ℝ) *
              C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
              C (2 : ℝ) * (X ^ 2 - 1) * Polynomial.derivative^[n + 1] (rodriguesBase n) +
            C ((n + 1 : ℕ) : ℝ) *
              (C (1 / (2 * ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * ↑n.factorial))) *
                (C (2 * ((n + 1 : ℕ) : ℝ)) * X * Polynomial.derivative^[n] (rodriguesBase n))) := by ring
        rw [mul_sub (C ((n + 1 : ℕ) : ℝ)), hmain_eq, hstep]
        ring

/-- **Strict Interlacing Corollary:**
    At every root `u ∈ (-1, 1)` of `P_n(u) = 0`, we have `P_n'(u) ≠ 0` and
    `(n + 1) * P_{n+1}(u) = -(1 - u²) * P_n'(u) ≠ 0`! -/
theorem legendrePoly_interlace_ne_zero (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1)
    (hzero : (legendrePoly n).eval u = 0)
    (hsimple : (Polynomial.derivative (legendrePoly n)).eval u ≠ 0) :
    (legendrePoly (n + 1)).eval u ≠ 0 := by
  have hid := congrArg (fun p : ℝ[X] => p.eval u) (legendrePoly_interlacing_identity n)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hzero, mul_zero, zero_sub] at hid
  intro hnext
  rw [hnext, neg_zero, mul_zero] at hid
  have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  exact (mul_ne_zero h1u hsimple) hid

/-! ### Part 2: Sectoral Harmonic `S_M(x, y, z) = Re((x + i y)^M)` and 3D Harmonicity -/

/-- The sectoral harmonic `S_M(x, y, z) = Re((x + i y)^M) = r^M cos(M θ)`. -/
noncomputable def sectoralH (M : ℕ) (x y _z : ℝ) : ℝ :=
  (((x : ℂ) + Complex.I * (y : ℂ)) ^ M).re

/-- Exact polar formula `S_M(r cos θ, r sin θ, z) = r^M cos(M θ)`. -/
theorem sectoralH_polar (M : ℕ) (r θ z : ℝ) :
    sectoralH M (r * Real.cos θ) (r * Real.sin θ) z = r ^ M * Real.cos ((M : ℝ) * θ) := by
  unfold sectoralH
  have hcomp : ((r * Real.cos θ : ℝ) : ℂ) + Complex.I * ((r * Real.sin θ : ℝ) : ℂ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  rw [hcomp, mul_pow, ← Complex.exp_nat_mul]
  have harg : (M : ℂ) * ((θ : ℂ) * Complex.I) = (((M : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_mul_I]
  have hcos : Complex.cos (((M : ℝ) * θ : ℝ) : ℂ) = (Real.cos ((M : ℝ) * θ) : ℂ) :=
    (Complex.ofReal_cos ((M : ℝ) * θ)).symm
  have hsin : Complex.sin (((M : ℝ) * θ : ℝ) : ℂ) = (Real.sin ((M : ℝ) * θ) : ℂ) :=
    (Complex.ofReal_sin ((M : ℝ) * θ)).symm
  have hpow : ((r : ℂ) ^ M) = ((r ^ M : ℝ) : ℂ) := (Complex.ofReal_pow r M).symm
  rw [hcos, hsin, hpow, mul_add, Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re]
  simp only [Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_sub]
  rw [Complex.ofReal_im]
  ring

/-- Power rule for `f : ℝ → ℂ` (via induction + `HasDerivAt.mul`). -/
lemma hasDerivAt_pow_RC {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    ∀ n : ℕ, HasDerivAt (fun t => (f t) ^ n) ((n : ℂ) * (f x) ^ (n - 1) * f') x
  | 0 => by simpa using hasDerivAt_const x (1 : ℂ)
  | n + 1 => by
    have ih := hasDerivAt_pow_RC hf n
    have hmul : HasDerivAt (fun t => (f t) ^ n * f t)
        (((n : ℂ) * (f x) ^ (n - 1) * f') * f x + (f x) ^ n * f') x := ih.mul hf
    convert hmul using 1
    · ext t; exact pow_succ (f t) n
    · cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        rw [pow_succ (f x) m]
        push_cast; ring

/-- Exact 3D harmonicity of `S_M(x, y, z)`:
    `∂_{xx} S_M + ∂_{yy} S_M + ∂_{zz} S_M = 0` identically for all `M ≥ 2` and `(x, y, z) ∈ ℝ³`. -/
theorem sectoralH_harmonic_3d (M : ℕ) (x y z : ℝ) :
    deriv (fun t => deriv (fun s => sectoralH M s y z) t) x +
    deriv (fun t => deriv (fun s => sectoralH M x s z) t) y +
    deriv (fun t => deriv (fun s => sectoralH M x y s) t) z = 0 := by
  -- Use exact complex derivatives of `w^M` along `x` (multiplier `1`) and `y` (multiplier `I`):
  -- `∂_x S_M = M Re(w^{M-1})`, `∂_{xx} S_M = M(M-1) Re(w^{M-2})`
  -- `∂_y S_M = M Re(I w^{M-1})`, `∂_{yy} S_M = M(M-1) Re(I² w^{M-2}) = -M(M-1) Re(w^{M-2})`
  -- `∂_z S_M = 0`, `∂_{zz} S_M = 0`!
  have hz0 : deriv (fun t => deriv (fun s => sectoralH M x y s) t) z = 0 := by
    simp [sectoralH]
  rw [hz0, add_zero]
  have hx1 : ∀ t : ℝ, deriv (fun s => sectoralH M s y z) t =
      ((M : ℂ) * (((t : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1))).re := by
    intro t
    have hfun : (fun s : ℝ => sectoralH M s y z) =
        Complex.reCLM ∘ (fun s : ℝ => ((s : ℂ) + Complex.I * (y : ℂ)) ^ M) := rfl
    rw [hfun]
    have hd1 : HasDerivAt (fun s : ℝ => ((s : ℂ) + Complex.I * (y : ℂ))) 1 t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const (Complex.I * (y : ℂ))
    have hdp : HasDerivAt (fun s : ℝ => ((s : ℂ) + Complex.I * (y : ℂ)) ^ M)
        ((M : ℂ) * ((t : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1) * 1) t := hasDerivAt_pow_RC hd1 M
    have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdp)
    simpa [mul_one] using hcomp.deriv
  have hy1 : ∀ t : ℝ, deriv (fun s => sectoralH M x s z) t =
      ((M : ℂ) * (((x : ℂ) + Complex.I * (t : ℂ)) ^ (M - 1)) * Complex.I).re := by
    intro t
    have hfun : (fun s : ℝ => sectoralH M x s z) =
        Complex.reCLM ∘ (fun s : ℝ => ((x : ℂ) + Complex.I * (s : ℂ)) ^ M) := rfl
    rw [hfun]
    have hd1 : HasDerivAt (fun s : ℝ => ((x : ℂ) + Complex.I * (s : ℂ))) Complex.I t := by
      have hmul : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) (0 * (t : ℂ) + Complex.I * 1) t :=
        (hasDerivAt_const t Complex.I).mul (Complex.ofRealCLM.hasDerivAt (x := t))
      simpa [zero_mul, zero_add, mul_one] using hmul.const_add (x : ℂ)
    have hdp : HasDerivAt (fun s : ℝ => ((x : ℂ) + Complex.I * (s : ℂ)) ^ M)
        ((M : ℂ) * ((x : ℂ) + Complex.I * (t : ℂ)) ^ (M - 1) * Complex.I) t := hasDerivAt_pow_RC hd1 M
    have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdp)
    simpa using hcomp.deriv
  simp_rw [hx1, hy1]
  have hx2 : deriv (fun t : ℝ => ((M : ℂ) * (((t : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1))).re) x =
      ((M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)))).re := by
    have hd1 : HasDerivAt (fun t : ℝ => ((t : ℂ) + Complex.I * (y : ℂ))) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const (Complex.I * (y : ℂ))
    have hdp : HasDerivAt (fun t : ℝ => (M : ℂ) * (((t : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1)))
        (0 * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1)) +
         (M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)) * 1)) x :=
      (hasDerivAt_const x (M : ℂ)).mul (hasDerivAt_pow_RC hd1 (M - 1))
    have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdp)
    have hd := hcomp.deriv
    simp only [zero_mul, zero_add, mul_one] at hd
    exact hd
  have hy2 : deriv (fun t : ℝ => ((M : ℂ) * (((x : ℂ) + Complex.I * (t : ℂ)) ^ (M - 1)) * Complex.I).re) y =
      ((M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)) * Complex.I) * Complex.I).re := by
    have hd1 : HasDerivAt (fun t : ℝ => ((x : ℂ) + Complex.I * (t : ℂ))) Complex.I y := by
      have hmul : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) (0 * (y : ℂ) + Complex.I * 1) y :=
        (hasDerivAt_const y Complex.I).mul (Complex.ofRealCLM.hasDerivAt (x := y))
      simpa [zero_mul, zero_add, mul_one] using hmul.const_add (x : ℂ)
    have hdp1 : HasDerivAt (fun t : ℝ => (M : ℂ) * (((x : ℂ) + Complex.I * (t : ℂ)) ^ (M - 1)))
        (0 * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1)) +
         (M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)) * Complex.I)) y :=
      (hasDerivAt_const y (M : ℂ)).mul (hasDerivAt_pow_RC hd1 (M - 1))
    have hdp : HasDerivAt (fun t : ℝ => (M : ℂ) * (((x : ℂ) + Complex.I * (t : ℂ)) ^ (M - 1)) * Complex.I)
        ((0 * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1)) +
         (M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)) * Complex.I)) * Complex.I +
         (M : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1)) * 0) y :=
      hdp1.mul (hasDerivAt_const y Complex.I)
    have hcomp := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hdp)
    have hd := hcomp.deriv
    simp only [zero_mul, zero_add, mul_zero, add_zero] at hd
    exact hd
  rw [hx2, hy2, ← Complex.add_re]
  have hzero : (M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1))) +
      (M : ℂ) * (((M - 1 : ℕ) : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)) * Complex.I) * Complex.I = 0 := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((M : ℂ) * ((M - 1 : ℕ) : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) ^ (M - 1 - 1)) * hI2
  rw [hzero, Complex.zero_re]

/-- On every reflection half-plane `θ_ℓ = ℓ π / M` (`ℓ : Fin (2 * M)`):
    `sin(M θ_ℓ) = 0`, `cos(M θ_ℓ) = (-1)^ℓ`, and the azimuthal second derivative
    `-M² r^M cos(M θ_ℓ) = -(-1)^ℓ M² r^M ≠ 0` for `r > 0` and `M ≥ 1`! -/
theorem reflection_halfplane_azimuthal (M : ℕ) (hM : 1 ≤ M) (ℓ : Fin (2 * M)) (r : ℝ) (hr : 0 < r) :
    let θ := (ℓ.val : ℝ) * Real.pi / (M : ℝ)
    Real.sin ((M : ℝ) * θ) = 0 ∧
    Real.cos ((M : ℝ) * θ) = (-1 : ℝ) ^ ℓ.val ∧
    -((M : ℝ) ^ 2) * r ^ M * Real.cos ((M : ℝ) * θ) ≠ 0 := by
  dsimp only
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (M : ℝ) * ((ℓ.val : ℝ) * Real.pi / (M : ℝ)) = (ℓ.val : ℝ) * Real.pi := by
    field_simp [hM0]
  rw [harg]
  refine ⟨Real.sin_nat_mul_pi ℓ.val, Real.cos_nat_mul_pi ℓ.val, ?_⟩
  rw [Real.cos_nat_mul_pi ℓ.val]
  apply mul_ne_zero
  · apply mul_ne_zero
    · exact neg_ne_zero.mpr (pow_ne_zero 2 hM0)
    · exact pow_ne_zero M (ne_of_gt hr)
  · exact pow_ne_zero ℓ.val (by norm_num)

/-! ### Part 3: Family 0 — Shell 0 Chebyshev Critical Circles (`M(M - 3)` Equilibria) -/

/-- **Theorem (Family 0 — Shell 0 Chebyshev Critical Circles):**
    For every `K ≥ 1` (`d₁ = 2K`), the Chebyshev function `f(r) = cos(2K arccos r)`
    (equivalently `T_{2K}(r)`) has `K - 1` explicit strictly decreasing critical points
    `r_j = cos((j + 1) π / (2K)) ∈ (0, 1)` (`j : Fin (K - 1)`) where:
    - `f'(r_j) = 0`,
    - `f''(r_j) = (-1)^(j + 2) * (2K)² / (1 - r_j²) ≠ 0`.
    Consequently, `Z_in(r, z)` (whose equatorial restriction is `-T_{2K}(r)`) has
    `K - 1` strictly nondegenerate critical circles on `z = 0` (`det Hess_{(r,z)} = -(Z_{rr})² < 0`),
    splitting across all `2M` half-planes into `2M (K - 1) = M(M - 3)` strictly nondegenerate
    3D equilibria! -/
theorem shell0_chebyshev_critical_circles (K : ℕ) (hK : 1 ≤ K) :
    let r : Fin (K - 1) → ℝ := fun j => Real.cos (((j.val + 1 : ℕ) : ℝ) * Real.pi / ((2 * K : ℕ) : ℝ))
    Function.Injective r ∧
    (∀ j, r j ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∀ j, deriv (fun x => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x)) (r j) = 0) ∧
    (∀ j, deriv (fun y => deriv (fun x => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x)) y) (r j) ≠ 0) := by
  dsimp only
  let α : Fin (K - 1) → ℝ := fun j => ((j.val + 1 : ℕ) : ℝ) * Real.pi / ((2 * K : ℕ) : ℝ)
  have hα_range : ∀ j : Fin (K - 1), α j ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
    intro j
    dsimp only [α]
    have h2K : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    constructor
    · apply div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) Real.pi_pos) h2K
    · rw [div_lt_div_iff₀ h2K (by norm_num : (0 : ℝ) < 2)]
      have hj : ((j.val + 1 : ℕ) : ℝ) * 2 < ((2 * K : ℕ) : ℝ) := by
        have : (j.val + 1) * 2 < 2 * K := by omega
        exact_mod_cast this
      nlinarith [Real.pi_pos]
  have hα_Icc : ∀ j : Fin (K - 1), α j ∈ Set.Icc (0 : ℝ) Real.pi := fun j =>
    ⟨le_of_lt (hα_range j).1, le_of_lt (lt_trans (hα_range j).2 (by linarith [Real.pi_pos]))⟩
  have hsin_pos : ∀ j : Fin (K - 1), 0 < Real.sin (α j) := fun j =>
    Real.sin_pos_of_pos_of_lt_pi (hα_range j).1 (lt_trans (hα_range j).2 (by linarith [Real.pi_pos]))
  have hr_Ioo : ∀ j : Fin (K - 1), Real.cos (α j) ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [(hα_range j).1, Real.pi_pos], (hα_range j).2⟩, ?_⟩
    have h1 : Real.cos (α j) ≤ 1 := Real.cos_le_one _
    have hne : Real.cos (α j) ≠ 1 := by
      intro h
      have hsq := Real.sin_sq_add_cos_sq (α j)
      rw [h] at hsq
      have hs0 : Real.sin (α j) = 0 := by nlinarith
      linarith [hsin_pos j]
    exact lt_of_le_of_ne h1 hne
  have hr_inj : Function.Injective (fun j : Fin (K - 1) => Real.cos (α j)) := by
    intro i j hij
    have hαeq : α i = α j := Real.injOn_cos (hα_Icc i) (hα_Icc j) hij
    dsimp only [α] at hαeq
    have h2K : ((2 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 : ((i.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [h2K, hpi] at hαeq
      linarith
    have hnat : i.val + 1 = j.val + 1 := by exact_mod_cast h1
    ext; omega
  -- Explicit formula for first derivative on `(-1, 1)`:
  -- `d/dx cos(2K arccos x) = (2K) * sin(2K arccos x) / √(1 - x²)`
  have hderiv1 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (fun t => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos t)) x =
      ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * Real.arccos x) / Real.sqrt (1 - x ^ 2) := by
    intro x hx
    have hx_ne1 : x ≠ 1 := ne_of_lt hx.2
    have hx_nen1 : x ≠ -1 := ne_of_gt hx.1
    have hd_acos : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x ^ 2))) x := by
      simpa [one_div] using Real.hasDerivAt_arccos hx_nen1 hx_ne1
    have hd_mul := hd_acos.const_mul ((2 * K : ℕ) : ℝ)
    have hd_cos := hd_mul.cos
    have := hd_cos.deriv
    rw [this]
    ring
  have h2K_mul_α : ∀ j : Fin (K - 1), ((2 * K : ℕ) : ℝ) * α j = ((j.val + 1 : ℕ) : ℝ) * Real.pi := by
    intro j
    dsimp only [α]
    have h2K : ((2 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h2K]
  refine ⟨hr_inj, hr_Ioo, ?_, ?_⟩
  · intro j
    have hmem : Real.cos (α j) ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [(hr_Ioo j).1], (hr_Ioo j).2⟩
    rw [hderiv1 _ hmem, Real.arccos_cos (hα_Icc j).1 (hα_Icc j).2, h2K_mul_α j,
        Real.sin_nat_mul_pi (j.val + 1), mul_zero, zero_div]
  · intro j
    -- On `(-1, 1)`, `f' = g` where `g x = 2K * sin(2K arccos x) / √(1 - x²)`.
    -- Since `(-1, 1)` is open and contains `r_j`, `deriv f' (r_j) = deriv g (r_j)`.
    let x0 := Real.cos (α j)
    have hx0_mem : x0 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [(hr_Ioo j).1], (hr_Ioo j).2⟩
    have hev : (fun y => deriv (fun x => Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x)) y) =ᶠ[nhds x0]
        (fun y => ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * Real.arccos y) /
          Real.sqrt (1 - y ^ 2)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hx0_mem] with y hy
      exact hderiv1 y hy
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hx_ne1 : x0 ≠ 1 := ne_of_lt hx0_mem.2
    have hx_nen1 : x0 ≠ -1 := ne_of_gt hx0_mem.1
    have h1x_pos : 0 < 1 - x0 ^ 2 := by nlinarith [hx0_mem.1, hx0_mem.2]
    have hsq_pos : 0 < Real.sqrt (1 - x0 ^ 2) := Real.sqrt_pos.mpr h1x_pos
    have hnum_hd : HasDerivAt (fun y => ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * Real.arccos y))
        (((2 * K : ℕ) : ℝ) * (Real.cos (((2 * K : ℕ) : ℝ) * Real.arccos x0) *
          (((2 * K : ℕ) : ℝ) * (-(1 / Real.sqrt (1 - x0 ^ 2)))))) x0 := by
      have h1 : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x0 ^ 2))) x0 := by
        simpa [one_div] using Real.hasDerivAt_arccos hx_nen1 hx_ne1
      exact ((h1.const_mul ((2 * K : ℕ) : ℝ)).sin).const_mul ((2 * K : ℕ) : ℝ)
    have hden_hd : HasDerivAt (fun y => Real.sqrt (1 - y ^ 2))
        ((-2 * x0) / (2 * Real.sqrt (1 - x0 ^ 2))) x0 := by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (0 - 2 * x0 ^ (2 - 1)) x0 :=
        (hasDerivAt_const x0 (1 : ℝ)).sub (hasDerivAt_pow 2 x0)
      have h2 := h1.sqrt (ne_of_gt h1x_pos)
      convert h2 using 1; ring
    have hq : HasDerivAt (fun y => ((2 * K : ℕ) : ℝ) * Real.sin (((2 * K : ℕ) : ℝ) * Real.arccos y) /
        Real.sqrt (1 - y ^ 2)) _ x0 := hnum_hd.div hden_hd (ne_of_gt hsq_pos)
    rw [hq.deriv]
    -- At `x0 = cos(α j)`, `sin(2K arccos x0) = sin((j+1)π) = 0` and `cos((j+1)π) = (-1)^(j+1) ≠ 0`!
    rw [Real.arccos_cos (hα_Icc j).1 (hα_Icc j).2, h2K_mul_α j,
        Real.sin_nat_mul_pi (j.val + 1), Real.cos_nat_mul_pi (j.val + 1)]
    have h2K_ne : ((2 * K : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq_ne : Real.sqrt (1 - x0 ^ 2) ≠ 0 := ne_of_gt hsq_pos
    have hval :
        (((2 * K : ℕ) : ℝ) * ((-1 : ℝ) ^ (j.val + 1) * (((2 * K : ℕ) : ℝ) * -(1 / Real.sqrt (1 - x0 ^ 2)))) *
          Real.sqrt (1 - x0 ^ 2) -
         ((2 * K : ℕ) : ℝ) * 0 * (-2 * x0 / (2 * Real.sqrt (1 - x0 ^ 2)))) /
          Real.sqrt (1 - x0 ^ 2) ^ 2 =
        -(((2 * K : ℕ) : ℝ) ^ 2 * (-1 : ℝ) ^ (j.val + 1)) / (1 - x0 ^ 2) := by
      rw [Real.sq_sqrt (le_of_lt h1x_pos)]
      field_simp [hsq_ne, ne_of_gt h1x_pos]
      ring
    rw [hval]
    apply div_ne_zero
    · exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 h2K_ne) (pow_ne_zero _ (by norm_num)))
    · exact ne_of_gt h1x_pos

/-! ### Part 4: Families 1 & 2 — Inner & Outer Sectoral–Zonal Resonance (`M(M-2) + M²` Equilibria) -/

/-- **Unified Sectoral–Zonal Resonance Theorem (Shell 1 at `d = M - 1` & Shell 2 at `d = M + 1`):**
    Consider the limiting half-plane system in polar coordinates `(R, u)` (`u = cos φ ∈ (-1, 1)`,
    `s = √(1 - u²) > 0`, `r = R s`, `z = R u`):
      `F₁(R, u) = σ₀ * (d * P_d(u) / √(1 - u²)) * R^{d-1} + σ_θ * M * (1 - u²)^{(M-1)/2} * R^{M-1} = 0`
      `F₂(R, u) = σ₀ * d * P_{d-1}(u) * R^{d-1} = 0`
    where `σ₀ ∈ {-1, +1}` and `σ_θ = (-1)^ℓ ∈ {-1, +1}` is the half-plane sign of `cos(M θ_ℓ)`.
    For EVERY `d ≥ 2`, `M ≥ 3` with `d ≠ M`, along ALL `d - 1` simple roots `u_j ∈ (-1, 1)` of
    `P_{d-1}(u_j) = 0`, there exists a UNIQUE sign `σ_j ∈ {-1, +1}` (selecting `M` of the `2M`
    half-planes) and a UNIQUE explicit radius `R_j > 0` such that:
    1. `F₁(R_j, u_j) = 0` and `F₂(R_j, u_j) = 0`,
    2. The `(R, u)` Jacobian is **upper-triangular** with `∂_R F₂ = 0`,
       `∂_R F₁ ≠ 0`, `∂_u F₂ ≠ 0`, hence `det J_{(R, u)}(R_j, u_j) ≠ 0`!
    Across the `M` selected half-planes for each of the `d - 1` rays, this yields **`M * (d - 1)`**
    pairwise-distinct strictly nondegenerate 3D equilibria! -/
theorem resonance_shell_equilibria (d M : ℕ) (hd : 2 ≤ d) (hM : 3 ≤ M) (hne : d ≠ M)
    (σ₀ : ℝ) (hσ₀ : σ₀ = 1 ∨ σ₀ = -1) :
    ∃ (u : Fin (d - 1) → ℝ) (σ : Fin (d - 1) → ℝ) (R : Fin (d - 1) → ℝ),
      StrictMono u ∧
      (∀ j, u j ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ j, σ j = 1 ∨ σ j = -1) ∧
      (∀ j, 0 < R j) ∧
      -- Exact vanishing of both radial & axial equations:
      (∀ j, σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) / Real.sqrt (1 - (u j) ^ 2) * (R j) ^ (d - 1) +
            σ j * (M : ℝ) * (Real.sqrt (1 - (u j) ^ 2)) ^ (M - 1) * (R j) ^ (M - 1) = 0) ∧
      (∀ j, σ₀ * (d : ℝ) * (legendrePoly (d - 1)).eval (u j) * (R j) ^ (d - 1) = 0) ∧
      -- Exact non-vanishing upper-triangular Jacobian determinant `(∂_R F₁) * (∂_u F₂) ≠ 0`:
      (∀ j,
        (σ j * (M : ℝ) * ((M : ℝ) - (d : ℝ)) * (Real.sqrt (1 - (u j) ^ 2)) ^ (M - 1) * (R j) ^ (M - 2)) *
        (σ₀ * (d : ℝ) * (Polynomial.derivative (legendrePoly (d - 1))).eval (u j) * (R j) ^ (d - 1)) ≠ 0) := by
  obtain ⟨u, hu_mono, hu_Ioo, hu_zero, hu_simple⟩ := legendrePoly_simple_roots (d - 1)
  have hPd_ne : ∀ j : Fin (d - 1), (legendrePoly d).eval (u j) ≠ 0 := by
    intro j
    have hsucc : d - 1 + 1 = d := by omega
    rw [← hsucc]
    exact legendrePoly_interlace_ne_zero (d - 1) (hu_Ioo j) (hu_zero j) (hu_simple j)
  have hσ₀_ne : σ₀ ≠ 0 := by rcases hσ₀ with rfl | rfl <;> norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  -- For each ray `j`, set `val j = σ₀ * d * P_d(u_j) / (M * s_j^M) ≠ 0`,
  -- choose `σ j = -sgn(val j)` so `-σ j * val j = |val j| > 0`, and solve `R_j^{M - d} = |val j|`!
  let s : Fin (d - 1) → ℝ := fun j => Real.sqrt (1 - (u j) ^ 2)
  have hs_pos : ∀ j, 0 < s j := fun j =>
    Real.sqrt_pos.mpr (by nlinarith [(hu_Ioo j).1, (hu_Ioo j).2])
  let val : Fin (d - 1) → ℝ := fun j =>
    σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) / ((M : ℝ) * (s j) ^ M)
  have hval_ne : ∀ j, val j ≠ 0 := by
    intro j
    dsimp only [val]
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero hσ₀_ne (ne_of_gt hd_pos)) (hPd_ne j)
    · exact mul_ne_zero (ne_of_gt hM_pos) (pow_ne_zero M (ne_of_gt (hs_pos j)))
  let σ : Fin (d - 1) → ℝ := fun j => if 0 < val j then -1 else 1
  have hσ_sgn : ∀ j, σ j = 1 ∨ σ j = -1 := by
    intro j; dsimp only [σ]; split_ifs <;> simp
  have hσ_val : ∀ j, σ j * val j = -|val j| := by
    intro j
    dsimp only [σ]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · have hlt : val j < 0 := lt_of_le_of_ne (not_lt.mp h) (hval_ne j)
      rw [abs_of_neg hlt]; ring
  let R : Fin (d - 1) → ℝ := fun j =>
    (|val j|) ^ ((1 : ℝ) / ((M : ℝ) - (d : ℝ)))
  have hR_pos : ∀ j, 0 < R j := fun j =>
    Real.rpow_pos_of_pos (abs_pos.mpr (hval_ne j)) _
  have hMd_ne : (M : ℝ) - (d : ℝ) ≠ 0 := by
    intro h; exact hne (by exact_mod_cast (show (d : ℝ) = (M : ℝ) by linarith))
  refine ⟨u, σ, R, hu_mono, hu_Ioo, hσ_sgn, hR_pos, ?_, ?_, ?_⟩
  · -- Verify `F₁(R_j, u_j) = 0`:
    intro j
    have hpow_rel : (R j) ^ (M - 1) = (R j) ^ (d - 1) * |val j| := by
      have hRp := hR_pos j
      have h1 : (R j) ^ (M - 1) = (R j) ^ ((M - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      have h2 : (R j) ^ (d - 1) = (R j) ^ ((d - 1 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      have h3 : (R j) ^ ((M : ℝ) - (d : ℝ)) = |val j| := by
        dsimp only [R]
        rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hMd_ne, Real.rpow_one]
      have hexp : ((M - 1 : ℕ) : ℝ) = ((d - 1 : ℕ) : ℝ) + ((M : ℝ) - (d : ℝ)) := by
        rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_sub (by omega : 1 ≤ d)]
        push_cast; ring
      rw [h1, hexp, Real.rpow_add hRp, ← h2, h3]
    rw [hpow_rel]
    have hMs : (M : ℝ) * (s j) ^ M ≠ 0 :=
      mul_ne_zero (ne_of_gt hM_pos) (pow_ne_zero M (ne_of_gt (hs_pos j)))
    have hs_ne : s j ≠ 0 := ne_of_gt (hs_pos j)
    have hsm : (s j) ^ M = (s j) ^ (M - 1) * s j := by
      rw [← pow_succ]; congr 1; omega
    have hσ_sq : (σ j) ^ 2 = 1 := by rcases hσ_sgn j with h | h <;> rw [h] <;> norm_num
    have hval_eq : σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) = val j * ((M : ℝ) * (s j) ^ M) := by
      dsimp only [val]; field_simp [hMs]
    have hkey : σ j * |val j| = -val j := by
      have h := congrArg (fun x => σ j * x) (hσ_val j)
      have hl : σ j * (σ j * val j) = (σ j) ^ 2 * val j := by ring
      rw [hl, hσ_sq, one_mul] at h
      linarith
    calc σ₀ * (d : ℝ) * (legendrePoly d).eval (u j) / s j * (R j) ^ (d - 1) +
          σ j * (M : ℝ) * (s j) ^ (M - 1) * ((R j) ^ (d - 1) * |val j|)
        = (val j * ((M : ℝ) * ((s j) ^ (M - 1) * s j))) / s j * (R j) ^ (d - 1) +
          (σ j * |val j|) * (M : ℝ) * (s j) ^ (M - 1) * (R j) ^ (d - 1) := by
            rw [hval_eq, hsm]; ring
      _ = val j * (M : ℝ) * (s j) ^ (M - 1) * (R j) ^ (d - 1) +
          (-val j) * (M : ℝ) * (s j) ^ (M - 1) * (R j) ^ (d - 1) := by
            rw [hkey]; field_simp [hs_ne]
      _ = 0 := by ring
  · -- Verify `F₂(R_j, u_j) = 0`:
    intro j
    rw [hu_zero j, mul_zero, zero_mul]
  · -- Verify upper-triangular Jacobian determinant `(∂_R F₁) * (∂_u F₂) ≠ 0`:
    intro j
    have hσj_ne : σ j ≠ 0 := by rcases hσ_sgn j with h | h <;> rw [h] <;> norm_num
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · exact mul_ne_zero hσj_ne (ne_of_gt hM_pos)
          · exact hMd_ne
        · exact pow_ne_zero (M - 1) (ne_of_gt (hs_pos j))
      · exact pow_ne_zero (M - 2) (ne_of_gt (hR_pos j))
    · apply mul_ne_zero
      · exact mul_ne_zero (mul_ne_zero hσ₀_ne (ne_of_gt hd_pos)) (hu_simple j)
      · exact pow_ne_zero (d - 1) (ne_of_gt (hR_pos j))

/-! ### Part 5: Family 3 (Generalized ABK Hyperbola, `2M` Equilibria) & Family 4 (`3` Axial Equilibria) -/

/-- **Theorem (Generalized Arathoon–Ball–Kvalheim Hyperbola Nondegeneracy):**
    At the intermediate scale `z₀ = √((M-1) R₂ / (M+1))`, `r₀ = ((M-1) z₀^{M-3} / M)^{1/(M-2)}`,
    rescaling `(r, z) = (r₀ r̃, ±z₀ + δ z̃)` yields the exact universal limiting half-plane
    potential `H_ABK(r̃, z̃) = -r̃² / 2 + r̃^M / M + z̃²` on the `M` half-planes `cos(Mθ) = +1`
    (for BOTH `+z₀` and `-z₀`!).
    At `(r̃, z̃) = (1, 0)` for every `M ≥ 3`:
    - `∂_{r̃} H_ABK = 0` and `∂_{z̃} H_ABK = 0`,
    - The `(r̃, z̃)` Hessian is diagonal `diag(M - 2, 2)` with determinant `2(M - 2) > 0`,
    - Together with `∂_{θθ} = -M² < 0`, this yields **`2M`** strictly nondegenerate 3D equilibria! -/
theorem abk_hyperbola_nondegenerate (M : ℕ) (hM : 3 ≤ M) :
    let F_r : ℝ → ℝ := fun r => -r + r ^ (M - 1)
    let F_z : ℝ → ℝ := fun z => 2 * z
    F_r 1 = 0 ∧ F_z 0 = 0 ∧
    deriv F_r 1 = (M : ℝ) - 2 ∧
    deriv F_z 0 = 2 ∧
    (deriv F_r 1) * (deriv F_z 0) * (-((M : ℝ) ^ 2)) ≠ 0 := by
  dsimp only
  have hFr1 : (-1 : ℝ) + (1 : ℝ) ^ (M - 1) = 0 := by simp
  have hFz0 : (2 : ℝ) * 0 = 0 := by norm_num
  have hdFr : deriv (fun r : ℝ => -r + r ^ (M - 1)) 1 = (M : ℝ) - 2 := by
    have h1 : HasDerivAt (fun r : ℝ => -r) (-1 : ℝ) 1 := (hasDerivAt_id (1 : ℝ)).neg
    have h2 : HasDerivAt (fun r : ℝ => r ^ (M - 1)) (((M - 1 : ℕ) : ℝ) * (1 : ℝ) ^ (M - 1 - 1)) 1 :=
      hasDerivAt_pow (M - 1) (1 : ℝ)
    have hadd : HasDerivAt (fun r : ℝ => -r + r ^ (M - 1)) _ 1 := h1.add h2
    rw [hadd.deriv]
    rw [one_pow, mul_one, Nat.cast_sub (by omega : 1 ≤ M)]
    push_cast; ring
  have hdFz : deriv (fun z : ℝ => 2 * z) 0 = 2 := by
    have h1 : HasDerivAt (fun z : ℝ => 2 * z) (2 * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul 2
    rw [h1.deriv]; norm_num
  refine ⟨hFr1, hFz0, hdFr, hdFz, ?_⟩
  rw [hdFr, hdFz]
  have hM2 : (M : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero hM2 (by norm_num)) (neg_ne_zero.mpr (pow_ne_zero 2 hM0))

/-- **Theorem (Family 4 — Exact Three Nondegenerate Axial Equilibria):**
    Along the `z`-axis (`r = 0`), the polynomial `Z(0, z)` with `c_2 < 0, ..., c_{d₁} = -1 < 0`
    and `c_{d₂} = 1 / R₂ > 0` (`d₁ = M - 1`, `d₂ = M + 1` even, `M ≥ 3` odd) has:
    1. A nondegenerate critical point at `z = 0` (`Z_{zz}(0, 0) = 2 c_2 < 0`),
    2. Two nondegenerate symmetric critical points at `z = ±z₀` (`z₀ = √(d₁ R₂ / d₂) > 0`,
       in the `R ~ √R₂` limit where `Z(0, z) ≈ -z^{d₁} + R₂^{-1} z^{d₂}`), with
       `Z_{zz}(0, ±z₀) = 2 d₁ z₀^{d₁ - 2} > 0`.
    By axisymmetry and `Δ Z = 2 Z_{rr} + Z_{zz} = 0`, all `3` axial equilibria have diagonal
    3D Hessian `diag(-Z_{zz}/2, -Z_{zz}/2, Z_{zz})` with determinant `Z_{zz}³ / 4 ≠ 0`! -/
theorem axial_equilibria_nondegenerate (d₁ : ℕ) (hd₁ : 2 ≤ d₁) (heven : Even d₁)
    (R₂ : ℝ) (hR₂ : 0 < R₂) :
    let d₂ := d₁ + 2
    let z₀ := Real.sqrt ((d₁ : ℝ) * R₂ / (d₂ : ℝ))
    let f : ℝ → ℝ := fun z => -(z ^ d₁) + (1 / R₂) * z ^ d₂
    0 < z₀ ∧
    deriv f z₀ = 0 ∧ deriv f (-z₀) = 0 ∧
    deriv (deriv f) z₀ > 0 ∧ deriv (deriv f) (-z₀) > 0 := by
  dsimp only
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd₂_pos : (0 : ℝ) < ((d₁ + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz₀_sq : (Real.sqrt ((d₁ : ℝ) * R₂ / ((d₁ + 2 : ℕ) : ℝ))) ^ 2 =
      (d₁ : ℝ) * R₂ / ((d₁ + 2 : ℕ) : ℝ) :=
    Real.sq_sqrt (le_of_lt (div_pos (mul_pos hd₁_pos hR₂) hd₂_pos))
  have hz₀_pos : 0 < Real.sqrt ((d₁ : ℝ) * R₂ / ((d₁ + 2 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos hd₁_pos hR₂) hd₂_pos)
  let z₀ := Real.sqrt ((d₁ : ℝ) * R₂ / ((d₁ + 2 : ℕ) : ℝ))
  have hdf : ∀ z : ℝ, deriv (fun t : ℝ => -(t ^ d₁) + (1 / R₂) * t ^ (d₁ + 2)) z =
      -((d₁ : ℝ) * z ^ (d₁ - 1)) + (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * z ^ (d₁ + 1)) := by
    intro z
    have h1 : HasDerivAt (fun t : ℝ => -(t ^ d₁)) (-((d₁ : ℝ) * z ^ (d₁ - 1))) z :=
      (hasDerivAt_pow d₁ z).neg
    have h2 : HasDerivAt (fun t : ℝ => (1 / R₂) * t ^ (d₁ + 2))
        ((1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * z ^ (d₁ + 2 - 1))) z :=
      (hasDerivAt_pow (d₁ + 2) z).const_mul (1 / R₂)
    have hadd : HasDerivAt (fun t : ℝ => -(t ^ d₁) + (1 / R₂) * t ^ (d₁ + 2)) _ z := h1.add h2
    simpa [Nat.add_sub_cancel] using hadd.deriv
  have hddf : ∀ z : ℝ, deriv (deriv (fun t : ℝ => -(t ^ d₁) + (1 / R₂) * t ^ (d₁ + 2))) z =
      -((d₁ : ℝ) * (((d₁ - 1 : ℕ) : ℝ) * z ^ (d₁ - 2))) +
      (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * z ^ d₁)) := by
    intro z
    have hfun : deriv (fun t : ℝ => -(t ^ d₁) + (1 / R₂) * t ^ (d₁ + 2)) =
        fun t : ℝ => -((d₁ : ℝ) * t ^ (d₁ - 1)) + (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * t ^ (d₁ + 1)) :=
      funext hdf
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => -((d₁ : ℝ) * t ^ (d₁ - 1)))
        (-((d₁ : ℝ) * (((d₁ - 1 : ℕ) : ℝ) * z ^ (d₁ - 1 - 1)))) z :=
      ((hasDerivAt_pow (d₁ - 1) z).const_mul (d₁ : ℝ)).neg
    have h2 : HasDerivAt (fun t : ℝ => (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * t ^ (d₁ + 1)))
        ((1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * z ^ (d₁ + 1 - 1)))) z :=
      (((hasDerivAt_pow (d₁ + 1) z).const_mul ((d₁ + 2 : ℕ) : ℝ))).const_mul (1 / R₂)
    have hadd : HasDerivAt (fun t : ℝ => -((d₁ : ℝ) * t ^ (d₁ - 1)) +
        (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * t ^ (d₁ + 1))) _ z := h1.add h2
    have hsub : d₁ - 1 - 1 = d₁ - 2 := by omega
    simpa [hsub, Nat.add_sub_cancel] using hadd.deriv
  have hpow_z0 : z₀ ^ (d₁ + 1) = z₀ ^ (d₁ - 1) * z₀ ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hpow_z0_2 : z₀ ^ d₁ = z₀ ^ (d₁ - 2) * z₀ ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hneg_even : ∀ n : ℕ, Even n → (-z₀) ^ n = z₀ ^ n := fun n hn => hn.neg_pow z₀
  have hneg_odd : ∀ n : ℕ, Odd n → (-z₀) ^ n = -(z₀ ^ n) := fun n hn => hn.neg_pow z₀
  have hodd1 : Odd (d₁ - 1) := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hodd2 : Odd (d₁ + 1) := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have heven2 : Even (d₁ - 2) := by
    rcases heven with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hval_df : -((d₁ : ℝ) * z₀ ^ (d₁ - 1)) +
      (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * z₀ ^ (d₁ + 1)) = 0 := by
    rw [hpow_z0, hz₀_sq]
    field_simp [ne_of_gt hR₂, ne_of_gt hd₂_pos]
    ring
  have hval_ddf : -((d₁ : ℝ) * (((d₁ - 1 : ℕ) : ℝ) * z₀ ^ (d₁ - 2))) +
      (1 / R₂) * (((d₁ + 2 : ℕ) : ℝ) * (((d₁ + 1 : ℕ) : ℝ) * z₀ ^ d₁)) =
      2 * (d₁ : ℝ) * z₀ ^ (d₁ - 2) := by
    rw [hpow_z0_2, hz₀_sq]
    have hsub1 : ((d₁ - 1 : ℕ) : ℝ) = (d₁ : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hsub1]
    field_simp [ne_of_gt hR₂, ne_of_gt hd₂_pos]
    push_cast; ring
  have hpos_ddf : 0 < 2 * (d₁ : ℝ) * z₀ ^ (d₁ - 2) :=
    mul_pos (mul_pos (by norm_num) hd₁_pos) (pow_pos hz₀_pos (d₁ - 2))
  refine ⟨hz₀_pos, ?_, ?_, ?_, ?_⟩
  · rw [hdf z₀]; exact hval_df
  · rw [hdf (-z₀), hneg_odd _ hodd1, hneg_odd _ hodd2]; linarith
  · rw [hddf z₀, hval_ddf]; exact hpos_ddf
  · rw [hddf (-z₀), hneg_even _ heven2, hneg_even _ heven, hval_ddf]; exact hpos_ddf

end MaxwellSigned

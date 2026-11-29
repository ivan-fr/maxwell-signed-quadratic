import Mathlib
import MaxwellSigned.HarmonicFamilies
import MaxwellSigned.AsymptoticBound

/-!
# Families C–F & Full `3M² - 3M + 3` Nondegenerate Harmonic Equilibrium Theorem

Completes the rigorous 3D construction of all `critCount M = 3M² - 3M + 3` strictly
nondegenerate critical points of `targetHarmonic M (cParam M ε₀ R₂)` for every odd `M ≥ 3`:

1. `targetHarmonic_split`: exact 4-term decomposition of `targetHarmonic M (cParam M ε₀ R₂)`
   into lower-degree inner zonal terms (`deg ≤ M - 3`), the Shell-1 zonal term `-solidZonal (M - 1) e3`,
   the sectoral harmonic `sectoralH M`, and the Shell-2 zonal term `(1 / R₂) * solidZonal (M + 1) e3`.
2. `smooth_persist_family`: unified Banach persistence helper for a finite family of strictly
   nondegenerate 3D equilibria under small `C²` perturbations.
3. **Family C (`family_shell1_nondeg`):** `M * (M - 2)` equilibria at `‖x‖ ~ 1`.
4. **Family D (`family_outer_axial_nondeg`):** `2` equilibria on the `z`-axis at `z = ±z* ≈ ±z₀`.
5. **Family E (`family_abk_nondeg`):** `2 * M` generalized ABK hyperbola equilibria near `(r₀, ±z₀)`.
6. **Family F (`family_shell2_nondeg`):** `M * M` equilibria at `‖x‖ ~ R₂`.
7. **Main Theorem (`signed_harmonic_3M2_equilibria`):** assembles all `critCount M = 3M² - 3M + 3`
   pairwise distinct strictly nondegenerate critical points of `targetHarmonic M c`!
-/

namespace MaxwellSigned

open Polynomial Real Complex

/-! ## Section 1: 3D Euclidean Triangle Inequality, `targetHarmonic_split`, and `smooth_persist_family` -/

/-- 3D Euclidean triangle inequality for `√(sqNorm3 ·)`. -/
lemma sqrt_sqNorm3_add_le (x y : Fin 3 → ℝ) :
    Real.sqrt (sqNorm3 (x + y)) ≤ Real.sqrt (sqNorm3 x) + Real.sqrt (sqNorm3 y) := by
  have hx : 0 ≤ sqNorm3 x := by unfold sqNorm3; positivity
  have hy : 0 ≤ sqNorm3 y := by unfold sqNorm3; positivity
  have hxy : 0 ≤ sqNorm3 (x + y) := by unfold sqNorm3; positivity
  have hcs : (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2 ≤ sqNorm3 x * sqNorm3 y := by
    unfold sqNorm3
    nlinarith [sq_nonneg (x 0 * y 1 - x 1 * y 0),
               sq_nonneg (x 0 * y 2 - x 2 * y 0),
               sq_nonneg (x 1 * y 2 - x 2 * y 1)]
  have hdot : x 0 * y 0 + x 1 * y 1 + x 2 * y 2 ≤ Real.sqrt (sqNorm3 x) * Real.sqrt (sqNorm3 y) := by
    rw [← Real.sqrt_mul hx]
    calc x 0 * y 0 + x 1 * y 1 + x 2 * y 2
        ≤ |x 0 * y 0 + x 1 * y 1 + x 2 * y 2| := le_abs_self _
      _ = Real.sqrt ((x 0 * y 0 + x 1 * y 1 + x 2 * y 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (sqNorm3 x * sqNorm3 y) := Real.sqrt_le_sqrt hcs
  have hsq : sqNorm3 (x + y) ≤ (Real.sqrt (sqNorm3 x) + Real.sqrt (sqNorm3 y)) ^ 2 := by
    have hexp : sqNorm3 (x + y) = sqNorm3 x + sqNorm3 y + 2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2) := by
      unfold sqNorm3; simp only [Pi.add_apply]; ring
    rw [hexp, add_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith
  calc Real.sqrt (sqNorm3 (x + y))
      ≤ Real.sqrt ((Real.sqrt (sqNorm3 x) + Real.sqrt (sqNorm3 y)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (sqNorm3 x) + Real.sqrt (sqNorm3 y) := Real.sqrt_sq (by positivity)

/-- Norm comparison between `dist u v` (`ℓ∞`) and `√(sqNorm3 (u - v))` (`ℓ₂`). -/
lemma sqrt_sqNorm3_sub_le_two_dist (u v : Fin 3 → ℝ) :
    Real.sqrt (sqNorm3 (u - v)) ≤ 2 * dist u v := by
  have hd : ∀ i : Fin 3, |u i - v i| ≤ dist u v := fun i => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist u v i
  have hsq : sqNorm3 (u - v) ≤ (2 * dist u v) ^ 2 := by
    unfold sqNorm3; simp only [Pi.sub_apply]
    have h0 : (u 0 - v 0) ^ 2 ≤ dist u v ^ 2 := by
      rw [← sq_abs (u 0 - v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd 0) 2
    have h1 : (u 1 - v 1) ^ 2 ≤ dist u v ^ 2 := by
      rw [← sq_abs (u 1 - v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd 1) 2
    have h2 : (u 2 - v 2) ^ 2 ≤ dist u v ^ 2 := by
      rw [← sq_abs (u 2 - v 2)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd 2) 2
    nlinarith [sq_nonneg (dist u v)]
  calc Real.sqrt (sqNorm3 (u - v))
      ≤ Real.sqrt ((2 * dist u v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = 2 * dist u v := Real.sqrt_sq (by positivity)

/-- `dist u 0 ≤ √(sqNorm3 u)`. -/
lemma dist_zero_le_sqrt_sqNorm3 (u : Fin 3 → ℝ) :
    dist u 0 ≤ Real.sqrt (sqNorm3 u) := by
  rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
  intro i
  rw [Pi.zero_apply, Real.dist_eq, sub_zero, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  unfold sqNorm3
  match i with
  | 0 => nlinarith [sq_nonneg (u 1), sq_nonneg (u 2)]
  | 1 => nlinarith [sq_nonneg (u 0), sq_nonneg (u 2)]
  | 2 => nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Exact 4-term decomposition of `targetHarmonic M (cParam M ε₀ R₂)` for odd `M ≥ 3`. -/
lemma targetHarmonic_split (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) (ε₀ R₂ : ℝ) (x : Fin 3 → ℝ) :
    let K := (M - 1) / 2
    targetHarmonic M (cParam M ε₀ R₂) x =
      (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        solidZonal (2 * (k.val + 1)) e3 x) +
      (-1 : ℝ) * solidZonal (M - 1) e3 x +
      sectoralH M (x 0) (x 1) (x 2) +
      (1 / R₂) * solidZonal (M + 1) e3 x := by
  dsimp only
  let K : ℕ := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have h2K : 2 * K = M - 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have hP : (M + 1) / 2 = K + 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  dsimp only [targetHarmonic]
  have hsum : (∑ m : Fin ((M + 1) / 2), cParam M ε₀ R₂ m * solidZonal (2 * (m.val + 1)) e3 x) =
      (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        solidZonal (2 * (k.val + 1)) e3 x) +
      (-1 : ℝ) * solidZonal (M - 1) e3 x +
      (1 / R₂) * solidZonal (M + 1) e3 x := by
    let idxK : Fin ((M + 1) / 2) := ⟨K, by omega⟩
    let idxK1 : Fin ((M + 1) / 2) := ⟨K - 1, by omega⟩
    have hne_K : idxK1 ≠ idxK := by intro h; have := congrArg Fin.val h; dsimp only [idxK, idxK1] at this; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idxK)]
    have hmem1 : idxK1 ∈ Finset.univ.erase idxK := Finset.mem_erase.mpr ⟨hne_K, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase idxK) _ hmem1]
    have htermK : cParam M ε₀ R₂ idxK * solidZonal (2 * (idxK.val + 1)) e3 x =
        (1 / R₂) * solidZonal (M + 1) e3 x := by
      dsimp only [cParam, idxK]
      have hnot : ¬ (K < (M - 1) / 2) := by omega
      simp only [hnot, ↓reduceDIte]
      rw [show 2 * (K + 1) = M + 1 by omega]
    have htermK1 : cParam M ε₀ R₂ idxK1 * solidZonal (2 * (idxK1.val + 1)) e3 x =
        (-1 : ℝ) * solidZonal (M - 1) e3 x := by
      dsimp only [cParam, idxK1]
      have hlt : K - 1 < (M - 1) / 2 := by omega
      simp only [hlt, ↓reduceDIte]
      have hch : chebCoeff ((M - 1) / 2) ⟨K - 1, hlt⟩ = chebCoeff K ⟨K - 1, by omega⟩ := rfl
      rw [hch, chebCoeff_last K hK, show 2 * (K - 1 + 1) = M - 1 by omega, Nat.sub_self, pow_zero, mul_one]
    have hrest : (∑ m ∈ (Finset.univ.erase idxK).erase idxK1,
          cParam M ε₀ R₂ m * solidZonal (2 * (m.val + 1)) e3 x) =
        ∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          solidZonal (2 * (k.val + 1)) e3 x := by
      by_cases hK2 : 2 ≤ K
      · refine Finset.sum_nbij' (fun m => if h : m.val < K - 1 then ⟨m.val, h⟩ else ⟨0, by omega⟩)
          (fun k => ⟨k.val, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro m _; exact Finset.mem_univ _
        · intro k _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          refine ⟨?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp only [idxK1] at this; omega
          · intro h; have := congrArg Fin.val h; dsimp only [idxK] at this; omega
        · intro m hm
          simp only [Finset.mem_erase] at hm
          have h1 : m.val ≠ K - 1 := fun h => hm.1 (Fin.ext h)
          have h2 : m.val ≠ K := fun h => hm.2.1 (Fin.ext h)
          have h3 : m.val < (M + 1) / 2 := m.isLt
          have hlt : m.val < K - 1 := by omega
          apply Fin.ext; simp [hlt]
        · intro k _; apply Fin.ext; simp [k.isLt]
        · intro m hm
          simp only [Finset.mem_erase] at hm
          have h1 : m.val ≠ K - 1 := fun h => hm.1 (Fin.ext h)
          have h2 : m.val ≠ K := fun h => hm.2.1 (Fin.ext h)
          have h3 : m.val < (M + 1) / 2 := m.isLt
          have hlt1 : m.val < K - 1 := by omega
          have hlt2 : m.val < (M - 1) / 2 := by omega
          dsimp only [cParam]
          simp only [hlt1, hlt2, ↓reduceDIte]
          rfl
      · have hK1 : K = 1 := by omega
        have hemp : (Finset.univ.erase idxK).erase idxK1 = ∅ := by
          ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          have h1' : m.val ≠ K - 1 := fun h => h1 (Fin.ext h)
          have h2' : m.val ≠ K := fun h => h2 (Fin.ext h)
          have h3 := m.isLt; omega
        rw [hemp, Finset.sum_empty]
        symm; apply Finset.sum_eq_zero; intro k _; have hk := k.isLt; omega
    rw [htermK, htermK1, hrest]; ring
  rw [hsum]; ring

private lemma isSmoothC2_gh_bound {F : (Fin 3 → ℝ) → ℝ} (hF : IsSmoothC2 F) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) R,
      (∀ i : Fin 3, |grad3D F x i| ≤ B) ∧ (∀ i l : Fin 3, |hess3D F x i l| ≤ B) := by
  obtain ⟨B, hB_nn, hB⟩ := isSmoothC2_bound_on_box hF R
  exact ⟨B, hB_nn, fun x hx => ⟨(hB x hx).2.1, (hB x hx).2.2⟩⟩

/-- Unified Banach persistence helper for a finite family of `N` pairwise distinct strictly
    nondegenerate critical points of `H_lim` in `{x | R_lo ≤ √(sqNorm3 x) ≤ R_hi}`:
    produces a single `δ > 0` such that ANY `IsSmoothC2` perturbation `E` bounded by `δ` in
    `C¹` and `C²` on `closedBall 0 (2 * R_hi)` yields `N` pairwise distinct strictly nondegenerate
    critical points of `H_lim + E` inside `{x | R_lo / 2 ≤ √(sqNorm3 x) ≤ 2 * R_hi}` and within
    distance `≤ ρ_cap` of `p_lim k`! -/
theorem smooth_persist_family
    {H_lim : (Fin 3 → ℝ) → ℝ} (hH : IsSmoothC2 H_lim)
    {N : ℕ} {p_lim : Fin N → Fin 3 → ℝ} {R_lo R_hi ρ_cap : ℝ}
    (hRlo : 0 < R_lo) (hlo_hi : R_lo ≤ R_hi) (hρ_cap : 0 < ρ_cap)
    (hinj : Function.Injective p_lim)
    (hnorm : ∀ k : Fin N, R_lo ≤ Real.sqrt (sqNorm3 (p_lim k)) ∧ Real.sqrt (sqNorm3 (p_lim k)) ≤ R_hi)
    (hgrad : ∀ k : Fin N, ∀ i : Fin 3, grad3D H_lim (p_lim k) i = 0)
    (hhess : ∀ k : Fin N, Matrix.det (hess3D H_lim (p_lim k)) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (E : (Fin 3 → ℝ) → ℝ), IsSmoothC2 E →
        (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R_hi),
          (∀ i : Fin 3, |grad3D E x i| ≤ δ) ∧ (∀ i l : Fin 3, |hess3D E x i l| ≤ δ)) →
        ∃ p : Fin N → Fin 3 → ℝ,
          Function.Injective p ∧
          (∀ k : Fin N, dist (p k) (p_lim k) ≤ ρ_cap) ∧
          (∀ k : Fin N, R_lo / 2 ≤ Real.sqrt (sqNorm3 (p k)) ∧ Real.sqrt (sqNorm3 (p k)) ≤ 2 * R_hi) ∧
          (∀ k : Fin N, ∀ i : Fin 3, grad3D (fun x => H_lim x + E x) (p k) i = 0) ∧
          (∀ k : Fin N, Matrix.det (hess3D (fun x => H_lim x + E x) (p k)) ≠ 0) := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨1, zero_lt_one, fun _ _ _ =>
      ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩⟩
  -- For each `k : Fin N`, choose `ρ_max k > 0` small enough for pairwise disjointness, radial bounds, and `ρ_cap`:
  have hlocal : ∀ k : Fin N,
      let sep_k : ℝ := if h : (Finset.univ.erase k).Nonempty then
        Finset.inf' (Finset.univ.erase k) h (fun k' => dist (p_lim k) (p_lim k') / 3) else 1
      let ρ_max : ℝ := min (min sep_k (R_lo / 4)) ρ_cap
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ_max ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (E : (Fin 3 → ℝ) → ℝ), IsSmoothC2 E →
            (∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R_hi),
              (∀ i : Fin 3, |grad3D E x i| ≤ δ) ∧ (∀ i l : Fin 3, |hess3D E x i l| ≤ δ)) →
            ∃ u ∈ Metric.closedBall (p_lim k) ρ,
              (∀ i : Fin 3, grad3D (fun x => H_lim x + E x) u i = 0) ∧
              Matrix.det (hess3D (fun x => H_lim x + E x) u) ≠ 0 := by
    intro k
    dsimp only
    let sep_k : ℝ := if h : (Finset.univ.erase k).Nonempty then
      Finset.inf' (Finset.univ.erase k) h (fun k' => dist (p_lim k) (p_lim k') / 3) else 1
    have hsep_pos : 0 < sep_k := by
      dsimp only [sep_k]
      split_ifs with h
      · rw [Finset.lt_inf'_iff]; intro k' hk'
        have hne : k' ≠ k := (Finset.mem_erase.mp hk').1
        exact div_pos (dist_pos.mpr (fun heq => hne (hinj heq.symm))) (by norm_num)
      · norm_num
    let ρ_max : ℝ := min (min sep_k (R_lo / 4)) ρ_cap
    have hρmax_pos : 0 < ρ_max := lt_min (lt_min hsep_pos (by linarith)) hρ_cap
    obtain ⟨ρ, hρ_pos, hρ_le, δ, hδ_pos, hpers⟩ :=
      smooth_banach_persistence_local (G := grad3D H_lim) (JG := hess3D H_lim) (p₀ := p_lim k)
        hρmax_pos (hgrad k) (hhess k)
        (fun z _ i l => hH.hasDeriv2 z i l)
        (fun i l => (hH.cont2 i l).continuousAt)
    refine ⟨ρ, hρ_pos, hρ_le, δ, hδ_pos, fun E hE hEbnd => ?_⟩
    have hball_sub : Metric.closedBall (p_lim k) ρ ⊆ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R_hi) := by
      intro x hx
      rw [Metric.mem_closedBall] at hx ⊢
      have hx_norm : Real.sqrt (sqNorm3 x) ≤ 2 * R_hi := by
        have htri := sqrt_sqNorm3_add_le (p_lim k) (x - p_lim k)
        have heq : p_lim k + (x - p_lim k) = x := by ext i; simp
        rw [heq] at htri
        have hsub : Real.sqrt (sqNorm3 (x - p_lim k)) ≤ 2 * ρ :=
          le_trans (sqrt_sqNorm3_sub_le_two_dist x (p_lim k)) (mul_le_mul_of_nonneg_left hx (by norm_num))
        have hρ4 : ρ ≤ R_lo / 4 := le_trans hρ_le (le_trans (min_le_left _ _) (min_le_right _ _))
        linarith [(hnorm k).2]
      exact le_trans (dist_zero_le_sqrt_sqNorm3 x) hx_norm
    have hp0_mem : p_lim k ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R_hi) :=
      hball_sub (Metric.mem_closedBall_self (le_of_lt hρ_pos))
    obtain ⟨u, hu_mem, hu_g, hu_h⟩ := hpers (grad3D E) (hess3D E)
      (fun z _ i l => hE.hasDeriv2 z i l)
      (fun i => (hEbnd (p_lim k) hp0_mem).1 i)
      (fun z hz i l => (hEbnd z (hball_sub hz)).2 i l)
    have hgrad_add : ∀ x i, grad3D (fun w => H_lim w + E w) x i = grad3D H_lim x i + grad3D E x i :=
      fun x i => ((hH.hasDeriv1 x i).fun_add (hE.hasDeriv1 x i)).deriv
    have hhess_add : hess3D (fun w => H_lim w + E w) u = hess3D H_lim u + hess3D E u := by
      ext i l
      change deriv (fun s => grad3D (fun w => H_lim w + E w) (Function.update u l s) i) (u l) = _
      simp_rw [hgrad_add]
      exact ((hH.hasDeriv2 u i l).fun_add (hE.hasDeriv2 u i l)).deriv
    refine ⟨u, hu_mem, fun i => ?_, ?_⟩
    · rw [hgrad_add u i]; exact hu_g i
    · rw [hhess_add]; exact hu_h
  choose ρ hρ_pos hρ_le δ hδ_pos hpers using hlocal
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ_min : ℝ := Finset.inf' Finset.univ hne δ
  have hδmin_pos : 0 < δ_min := by rw [Finset.lt_inf'_iff]; intro k _; exact hδ_pos k
  refine ⟨δ_min, hδmin_pos, fun E hE hEbnd => ?_⟩
  have hper_k : ∀ k : Fin N, ∃ u ∈ Metric.closedBall (p_lim k) (ρ k),
      (∀ i : Fin 3, grad3D (fun x => H_lim x + E x) u i = 0) ∧
      Matrix.det (hess3D (fun x => H_lim x + E x) u) ≠ 0 := by
    intro k
    have hle : δ_min ≤ δ k := Finset.inf'_le δ (Finset.mem_univ k)
    exact hpers k E hE (fun x hx => ⟨fun i => le_trans ((hEbnd x hx).1 i) hle, fun i l => le_trans ((hEbnd x hx).2 i l) hle⟩)
  choose p hp_mem hp_grad hp_hess using hper_k
  have hp_cap : ∀ k : Fin N, dist (p k) (p_lim k) ≤ ρ_cap := fun k =>
    le_trans (Metric.mem_closedBall.mp (hp_mem k)) (le_trans (hρ_le k) (min_le_right _ _))
  have hp_inj : Function.Injective p := by
    intro a b hab
    by_contra hne_ab
    have ha_d : dist (p a) (p_lim a) ≤ dist (p_lim a) (p_lim b) / 3 := by
      have h1 : dist (p a) (p_lim a) ≤ ρ a := Metric.mem_closedBall.mp (hp_mem a)
      have h2 : ρ a ≤ (if h : (Finset.univ.erase a).Nonempty then
          Finset.inf' (Finset.univ.erase a) h (fun k' => dist (p_lim a) (p_lim k') / 3) else 1) :=
        le_trans (hρ_le a) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne_ab, Finset.mem_univ b⟩
      have hne_a : (Finset.univ.erase a).Nonempty := ⟨b, hmem⟩
      simp only [hne_a, ↓reduceDIte] at h2
      exact le_trans h1 (le_trans h2 (Finset.inf'_le (fun k' => dist (p_lim a) (p_lim k') / 3) hmem))
    have hb_d : dist (p b) (p_lim b) ≤ dist (p_lim b) (p_lim a) / 3 := by
      have h1 : dist (p b) (p_lim b) ≤ ρ b := Metric.mem_closedBall.mp (hp_mem b)
      have h2 : ρ b ≤ (if h : (Finset.univ.erase b).Nonempty then
          Finset.inf' (Finset.univ.erase b) h (fun k' => dist (p_lim b) (p_lim k') / 3) else 1) :=
        le_trans (hρ_le b) (le_trans (min_le_left _ _) (min_le_left _ _))
      have hmem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hne_ab, Finset.mem_univ a⟩
      have hne_b : (Finset.univ.erase b).Nonempty := ⟨a, hmem⟩
      simp only [hne_b, ↓reduceDIte] at h2
      exact le_trans h1 (le_trans h2 (Finset.inf'_le (fun k' => dist (p_lim b) (p_lim k') / 3) hmem))
    have htri := dist_triangle (p_lim a) (p a) (p_lim b)
    rw [dist_comm (p_lim a) (p a), hab] at htri
    rw [hab] at ha_d
    rw [dist_comm (p_lim b) (p_lim a)] at hb_d
    have hpos : 0 < dist (p_lim a) (p_lim b) := dist_pos.mpr (fun heq => hne_ab (hinj heq))
    linarith
  have hp_norm : ∀ k : Fin N, R_lo / 2 ≤ Real.sqrt (sqNorm3 (p k)) ∧ Real.sqrt (sqNorm3 (p k)) ≤ 2 * R_hi := by
    intro k
    have hρ4 : ρ k ≤ R_lo / 4 := le_trans (hρ_le k) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hsub : Real.sqrt (sqNorm3 (p k - p_lim k)) ≤ R_lo / 2 := by
      have h1 := sqrt_sqNorm3_sub_le_two_dist (p k) (p_lim k)
      have h2 : dist (p k) (p_lim k) ≤ ρ k := Metric.mem_closedBall.mp (hp_mem k)
      linarith
    have hsub_sym : Real.sqrt (sqNorm3 (p_lim k - p k)) ≤ R_lo / 2 := by
      have heq : sqNorm3 (p_lim k - p k) = sqNorm3 (p k - p_lim k) := by
        unfold sqNorm3; simp only [Pi.sub_apply]; ring
      rw [heq]; exact hsub
    constructor
    · have htri := sqrt_sqNorm3_add_le (p k) (p_lim k - p k)
      have heq : p k + (p_lim k - p k) = p_lim k := by ext i; simp
      rw [heq] at htri
      linarith [(hnorm k).1]
    · have htri := sqrt_sqNorm3_add_le (p_lim k) (p k - p_lim k)
      have heq : p_lim k + (p k - p_lim k) = p k := by ext i; simp
      rw [heq] at htri
      linarith [(hnorm k).2]
  exact ⟨p, hp_inj, hp_cap, hp_norm, hp_grad, hp_hess⟩

/-! ## Section 2: Family C — Shell 1 (`M * (M - 2)` equilibria at `‖x‖ ~ 1`) -/

/-- **Family C (Shell 1, `M * (M - 2)` equilibria at `‖x‖ ~ 1`):**
    There exist `0 < R1_lo ≤ R1_hi`, `ε_max1 > 0`, and `R₂_min1 ≥ 1` such that for ALL
    `0 < ε₀ ≤ ε_max1` and ALL `R₂ ≥ R₂_min1`, `targetHarmonic M (cParam M ε₀ R₂)` has
    `M * (M - 2)` pairwise distinct strictly nondegenerate critical points with
    `R1_lo / 2 ≤ √(sqNorm3 x) ≤ 2 * R1_hi`! -/
theorem family_shell1_nondeg (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (R1_lo R1_hi ε_max1 R₂_min1 : ℝ),
      0 < R1_lo ∧ R1_lo ≤ R1_hi ∧ 0 < ε_max1 ∧ 1 ≤ R₂_min1 ∧
      ∀ (ε₀ R₂ : ℝ), 0 < ε₀ → ε₀ ≤ ε_max1 → R₂_min1 ≤ R₂ →
        let H := targetHarmonic M (cParam M ε₀ R₂)
        ∃ p : Fin (M * (M - 2)) → Fin 3 → ℝ,
          Function.Injective p ∧
          (∀ idx, R1_lo / 2 ≤ Real.sqrt (sqNorm3 (p idx)) ∧ Real.sqrt (sqNorm3 (p idx)) ≤ 2 * R1_hi) ∧
          (∀ idx, ∀ i : Fin 3, grad3D H (p idx) i = 0) ∧
          (∀ idx, Matrix.det (hess3D H (p idx)) ≠ 0) := by
  let K : ℕ := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have h2K : 2 * K = M - 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  -- Grab the limiting Shell-1 equilibria for `H_lim x = -solidZonal (M - 1) e3 x + sectoralH M x`:
  have hM1_ge2 : 2 ≤ M - 1 := by omega
  have hM1_ne : M - 1 ≠ M := by omega
  obtain ⟨p_lim, R1_lo, R1_hi, hRlo, hlo_hi, hinj_lim, hnorm_lim, hgrad_lim, hhess_lim⟩ :=
    resonance_shell_3d_nondeg (M - 1) M hM1_ge2 hM hM1_ne (-1) (Or.inr rfl)
  have hcard : M * (M - 1 - 1) = M * (M - 2) := by congr 1
  let p_lim' : Fin (M * (M - 2)) → Fin 3 → ℝ := fun idx => p_lim (finCongr hcard.symm idx)
  let H_lim : (Fin 3 → ℝ) → ℝ := fun x => (-1 : ℝ) * solidZonal (M - 1) e3 x + sectoralH M (x 0) (x 1) (x 2)
  have hH_sm : IsSmoothC2 H_lim :=
    isSmoothC2_add (isSmoothC2_const_mul (-1) (isSmoothC2_solidZonal (M - 1) e3)) (isSmoothC2_sectoralH M)
  obtain ⟨δ, hδ_pos, hpersist⟩ := smooth_persist_family hH_sm hRlo hlo_hi zero_lt_one
    (hinj_lim.comp (finCongr hcard.symm).injective)
    (fun k => hnorm_lim _) (fun k => hgrad_lim _) (fun k => hhess_lim _)
  -- Uniform `C²` bounds on `closedBall 0 (2 * R1_hi)` for each perturbing zonal harmonic:
  have hB_in_ex : ∀ k : Fin (K - 1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R1_hi),
        (∀ i : Fin 3, |grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) x i| ≤ B) ∧
        (∀ i l : Fin 3, |hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) x i l| ≤ B) := fun k =>
    isSmoothC2_gh_bound (isSmoothC2_solidZonal _ e3) (2 * R1_hi)
  choose B_in hBin_nn hBin_bnd using hB_in_ex
  obtain ⟨B_hi, hBhi_nn, hBhi_bnd⟩ :=
    isSmoothC2_gh_bound (isSmoothC2_solidZonal (M + 1) e3) (2 * R1_hi)
  let C_in : ℝ := (∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩| * B_in k) + 1
  have hCin_pos : 0 < C_in := by
    have hnn : 0 ≤ ∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩| * B_in k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hBin_nn k)
    dsimp only [C_in]; linarith
  let ε_max1 : ℝ := min 1 (δ / (2 * C_in))
  let R₂_min1 : ℝ := max 1 (2 * (B_hi + 1) / δ)
  have hεmax_pos : 0 < ε_max1 := lt_min zero_lt_one (by positivity)
  have hR₂min_ge1 : 1 ≤ R₂_min1 := le_max_left _ _
  refine ⟨R1_lo, R1_hi, ε_max1, R₂_min1, hRlo, hlo_hi, hεmax_pos, hR₂min_ge1,
    fun ε₀ R₂ hε₀ hε₀_le hR₂ => ?_⟩
  have hε₀_le1 : ε₀ ≤ 1 := le_trans hε₀_le (min_le_left _ _)
  have hR₂_pos : 0 < R₂ := by linarith
  let E : (Fin 3 → ℝ) → ℝ := fun x =>
    (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
      solidZonal (2 * (k.val + 1)) e3 x) +
    (1 / R₂) * solidZonal (M + 1) e3 x
  have hE_sm : IsSmoothC2 E :=
    isSmoothC2_add
      (isSmoothC2_sum _ _ (fun k _ => isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3)))
      (isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
  have hH_eq : targetHarmonic M (cParam M ε₀ R₂) = fun x => H_lim x + E x := by
    ext x; rw [targetHarmonic_split M hM hodd ε₀ R₂ x]; dsimp only [H_lim, E]; ring
  have hE_grad_eq : ∀ x i, grad3D E x i =
      (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
        grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) x i) +
      (1 / R₂) * grad3D (fun w => solidZonal (M + 1) e3 w) x i := by
    intro x i
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
      ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv1 x i).const_mul
        (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))))
    have h2 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv1 x i).const_mul (1 / R₂)
    exact (h1.fun_add h2).deriv
  have hE_hess_eq : ∀ x i l, hess3D E x i l =
      (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
        hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) x i l) +
      (1 / R₂) * hess3D (fun w => solidZonal (M + 1) e3 w) x i l := by
    intro x i l
    change deriv (fun s => grad3D E (Function.update x l s) i) (x l) = _
    simp_rw [hE_grad_eq]
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
      ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv2 x i l).const_mul
        (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))))
    have h2 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv2 x i l).const_mul (1 / R₂)
    exact (h1.fun_add h2).deriv
  have hE_bnd : ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R1_hi),
      (∀ i : Fin 3, |grad3D E x i| ≤ δ) ∧ (∀ i l : Fin 3, |hess3D E x i l| ≤ δ) := by
    intro x hx
    have hε_pow : ∀ k : Fin (K - 1), ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤ ε₀ := by
      intro k
      have hexp : 1 ≤ M - 1 - 2 * (k.val + 1) := by have := k.isLt; omega
      calc ε₀ ^ (M - 1 - 2 * (k.val + 1))
          = ε₀ * ε₀ ^ (M - 1 - 2 * (k.val + 1) - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ ε₀ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hε₀) hε₀_le1) (le_of_lt hε₀)
        _ = ε₀ := mul_one _
    have hε_δ : ε₀ * C_in ≤ δ / 2 := by
      have h1 : ε₀ ≤ δ / (2 * C_in) := le_trans hε₀_le (min_le_right _ _)
      rw [le_div_iff₀ (by positivity : 0 < 2 * C_in)] at h1; linarith
    have hR_δ : (1 / R₂) * B_hi ≤ δ / 2 := by
      have h1 : 2 * (B_hi + 1) / δ ≤ R₂ := le_trans (le_max_right _ _) hR₂
      rw [div_le_iff₀ hδ_pos] at h1
      rw [one_div_mul_eq_div, div_le_iff₀ hR₂_pos]
      linarith
    have hgeneric : ∀ (f_in : Fin (K - 1) → ℝ) (f_hi : ℝ),
        (∀ k, |f_in k| ≤ B_in k) → |f_hi| ≤ B_hi →
        |(∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) * f_in k) +
          (1 / R₂) * f_hi| ≤ δ := by
      intro f_in f_hi hfin hfhi
      calc |(∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) * f_in k) +
            (1 / R₂) * f_hi|
          ≤ |∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) * f_in k| +
            |(1 / R₂) * f_hi| := abs_add_le _ _
        _ ≤ (∑ k : Fin (K - 1), |(chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) * f_in k|) +
            (1 / R₂) * B_hi := by
            apply add_le_add (Finset.abs_sum_le_sum_abs _ _)
            rw [abs_mul, abs_of_pos (one_div_pos.mpr hR₂_pos)]
            exact mul_le_mul_of_nonneg_left hfhi (le_of_lt (one_div_pos.mpr hR₂_pos))
        _ ≤ (∑ k : Fin (K - 1), ε₀ * (|chebCoeff K ⟨k.val, by omega⟩| * B_in k)) + (1 / R₂) * B_hi := by
            refine add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε₀ _)]
            have h1 := mul_le_mul (hε_pow k) (hfin k) (abs_nonneg _) (le_of_lt hε₀)
            have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (chebCoeff K ⟨k.val, by omega⟩))
            linarith
        _ ≤ ε₀ * C_in + (1 / R₂) * B_hi := by
            rw [← Finset.mul_sum]; dsimp only [C_in]; nlinarith [hε₀]
        _ ≤ δ := by linarith
    refine ⟨fun i => ?_, fun i l => ?_⟩
    · rw [hE_grad_eq x i]
      exact hgeneric _ _ (fun k => (hBin_bnd k x hx).1 i) ((hBhi_bnd x hx).1 i)
    · rw [hE_hess_eq x i l]
      exact hgeneric _ _ (fun k => (hBin_bnd k x hx).2 i l) ((hBhi_bnd x hx).2 i l)
  obtain ⟨p, hp_inj, _, hp_norm, hp_grad, hp_hess⟩ := hpersist E hE_sm hE_bnd
  rw [hH_eq]
  exact ⟨p, hp_inj, hp_norm, hp_grad, hp_hess⟩

/-! ## Section 3: Exact `z`-Axis Gradient & Hessian of `solidZonal (2m) e3` & Family D (Outer Axial) -/

/-- Along the `z`-axis `![0, 0, z]`, `solidZonal (2m) e3` has exact gradient `![0, 0, 2m z^(2m-1)]`
    and exact diagonal Hessian `diag(-m(2m-1) z^(2m-2), -m(2m-1) z^(2m-2), 2m(2m-1) z^(2m-2))`! -/
lemma solidZonal_e3_zaxis_grad_hess (m : ℕ) (hm : 1 ≤ m) (z : ℝ) :
    (∀ i : Fin 3, grad3D (fun w => solidZonal (2 * m) e3 w) ![0, 0, z] i =
      if i = 2 then (2 * (m : ℝ)) * z ^ (2 * m - 1) else 0) ∧
    (hess3D (fun w => solidZonal (2 * m) e3 w) ![0, 0, z] =
      Matrix.diagonal ![-(m : ℝ) * (2 * (m : ℝ) - 1) * z ^ (2 * m - 2),
                        -(m : ℝ) * (2 * (m : ℝ) - 1) * z ^ (2 * m - 2),
                        2 * (m : ℝ) * (2 * (m : ℝ) - 1) * z ^ (2 * m - 2)]) := by
  obtain ⟨a, ha0, ha1, hrep⟩ := solidZonal_e3_cyl_coeffs m hm
  -- Explicit formula for `grad3D (solidZonal (2m) e3) x i` everywhere via `hrep`!
  have hg0 : ∀ x : Fin 3 → ℝ, grad3D (fun w => solidZonal (2 * m) e3 w) x 0 =
      ∑ s ∈ Finset.range (m + 1),
        a s * (x 2 ^ 2) ^ (m - s) * ((s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) * (2 * x 0)) := by
    intro x; unfold grad3D
    have hfn : (fun t => solidZonal (2 * m) e3 (Function.update x 0 t)) =
        (fun t => ∑ s ∈ Finset.range (m + 1), (a s * (x 2 ^ 2) ^ (m - s)) * (t ^ 2 + x 1 ^ 2) ^ s) := by
      ext t; rw [hrep]; apply Finset.sum_congr rfl; intro s _
      simp [Function.update]; ring
    rw [hfn]
    have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
      (((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).fun_pow s).const_mul (a s * (x 2 ^ 2) ^ (m - s)))
    rw [hd.deriv]; apply Finset.sum_congr rfl; intro s _; ring
  have hg1 : ∀ x : Fin 3 → ℝ, grad3D (fun w => solidZonal (2 * m) e3 w) x 1 =
      ∑ s ∈ Finset.range (m + 1),
        a s * (x 2 ^ 2) ^ (m - s) * ((s : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ (s - 1) * (2 * x 1)) := by
    intro x; unfold grad3D
    have hfn : (fun t => solidZonal (2 * m) e3 (Function.update x 1 t)) =
        (fun t => ∑ s ∈ Finset.range (m + 1), (a s * (x 2 ^ 2) ^ (m - s)) * (x 0 ^ 2 + t ^ 2) ^ s) := by
      ext t; rw [hrep]; apply Finset.sum_congr rfl; intro s _
      simp [Function.update]; ring
    rw [hfn]
    have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
      (((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).fun_pow s).const_mul (a s * (x 2 ^ 2) ^ (m - s)))
    rw [hd.deriv]; apply Finset.sum_congr rfl; intro s _; ring
  have hg2 : ∀ x : Fin 3 → ℝ, grad3D (fun w => solidZonal (2 * m) e3 w) x 2 =
      ∑ s ∈ Finset.range (m + 1),
        a s * (x 0 ^ 2 + x 1 ^ 2) ^ s * ((2 * (m - s) : ℕ) : ℝ) * x 2 ^ (2 * (m - s) - 1) := by
    intro x; unfold grad3D
    have hfn : (fun t => solidZonal (2 * m) e3 (Function.update x 2 t)) =
        (fun t => ∑ s ∈ Finset.range (m + 1), (a s * (x 0 ^ 2 + x 1 ^ 2) ^ s) * t ^ (2 * (m - s))) := by
      ext t; rw [hrep]; apply Finset.sum_congr rfl; intro s _
      simp [Function.update, ← pow_mul]
    rw [hfn]
    have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
      (hasDerivAt_pow (2 * (m - s)) (x 2)).const_mul (a s * (x 0 ^ 2 + x 1 ^ 2) ^ s))
    rw [hd.deriv]; apply Finset.sum_congr rfl; intro s _; ring
  have hm_ge1 : 1 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have hm_ge0 : 0 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  refine ⟨?_, ?_⟩
  · intro i
    match i with
    | 0 => rw [hg0]; simp
    | 1 => rw [hg1]; simp
    | 2 =>
      rw [hg2]; simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.sum_eq_single 0]
      · simp [ha0]
      · intro s _ hs0; simp [zero_pow hs0]
      · intro hnot; exact absurd hm_ge0 hnot
  · ext i l
    change deriv (fun t => grad3D (fun w => solidZonal (2 * m) e3 w) (Function.update ![0, 0, z] l t) i) (![0, 0, z] l) = _
    match i, l with
    | 0, 0 =>
      simp_rw [hg0]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 2 ^ 2) ^ (m - s) *
            ((s : ℝ) * (Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 0 ^ 2 +
              Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 1 ^ 2) ^ (s - 1) *
              (2 * Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 0))) =
          (fun t => ∑ s ∈ Finset.range (m + 1),
            (2 * (s : ℝ) * a s * (z ^ 2) ^ (m - s)) * t ^ (2 * (s - 1) + 1)) := by
        ext t; apply Finset.sum_congr rfl; intro s _
        simp [Function.update, ← pow_mul, pow_succ]; ring
      rw [hfn]
      have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
        (hasDerivAt_pow (2 * (s - 1) + 1) (0 : ℝ)).const_mul (2 * (s : ℝ) * a s * (z ^ 2) ^ (m - s)))
      simp only [Matrix.cons_val_zero, Matrix.diagonal_apply_eq]
      rw [hd.deriv, Finset.sum_eq_single 1]
      · simp only [Nat.cast_one, mul_one, ha1, Nat.sub_self, mul_zero, zero_add, pow_zero, ← pow_mul,
          show 2 * (m - 1) = 2 * m - 2 by omega]; ring
      · intro s _ hs1
        cases s with
        | zero => simp
        | succ s' =>
          have hpos : 2 * s' ≠ 0 := by omega
          simp [zero_pow hpos]
      · intro hnot; exact absurd hm_ge1 hnot
    | 0, 1 =>
      simp_rw [hg0]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 2 ^ 2) ^ (m - s) *
            ((s : ℝ) * (Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 0 ^ 2 +
              Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 1 ^ 2) ^ (s - 1) *
              (2 * Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 0))) = (fun _ => 0) := by
        ext t; simp [Function.update]
      rw [hfn, deriv_const]; simp
    | 0, 2 =>
      simp_rw [hg0]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 2 ^ 2) ^ (m - s) *
            ((s : ℝ) * (Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 0 ^ 2 +
              Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 1 ^ 2) ^ (s - 1) *
              (2 * Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 0))) = (fun _ => 0) := by
        ext t; simp [Function.update]
      rw [hfn, deriv_const]; simp
    | 1, 0 =>
      simp_rw [hg1]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 2 ^ 2) ^ (m - s) *
            ((s : ℝ) * (Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 0 ^ 2 +
              Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 1 ^ 2) ^ (s - 1) *
              (2 * Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 1))) = (fun _ => 0) := by
        ext t; simp [Function.update]
      rw [hfn, deriv_const]; simp
    | 1, 1 =>
      simp_rw [hg1]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 2 ^ 2) ^ (m - s) *
            ((s : ℝ) * (Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 0 ^ 2 +
              Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 1 ^ 2) ^ (s - 1) *
              (2 * Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 1))) =
          (fun t => ∑ s ∈ Finset.range (m + 1),
            (2 * (s : ℝ) * a s * (z ^ 2) ^ (m - s)) * t ^ (2 * (s - 1) + 1)) := by
        ext t; apply Finset.sum_congr rfl; intro s _
        simp [Function.update, ← pow_mul, pow_succ]; ring
      rw [hfn]
      have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
        (hasDerivAt_pow (2 * (s - 1) + 1) (0 : ℝ)).const_mul (2 * (s : ℝ) * a s * (z ^ 2) ^ (m - s)))
      have h10 : (![0, 0, z] : Fin 3 → ℝ) 1 = 0 := rfl
      rw [h10, hd.deriv, Matrix.diagonal_apply_eq, Finset.sum_eq_single 1]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, mul_one, ha1, Nat.sub_self,
          mul_zero, zero_add, pow_zero, ← pow_mul, show 2 * (m - 1) = 2 * m - 2 by omega]; ring
      · intro s _ hs1
        cases s with
        | zero => simp
        | succ s' =>
          have hpos : 2 * s' ≠ 0 := by omega
          simp [zero_pow hpos]
      · intro hnot; exact absurd hm_ge1 hnot
    | 1, 2 =>
      simp_rw [hg1]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 2 ^ 2) ^ (m - s) *
            ((s : ℝ) * (Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 0 ^ 2 +
              Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 1 ^ 2) ^ (s - 1) *
              (2 * Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 1))) = (fun _ => 0) := by
        ext t; simp [Function.update]
      rw [hfn, deriv_const]; simp
    | 2, 0 =>
      simp_rw [hg2]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 0 ^ 2 +
            Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 1 ^ 2) ^ s *
            ((2 * (m - s) : ℕ) : ℝ) * Function.update (![0, 0, z] : Fin 3 → ℝ) 0 t 2 ^ (2 * (m - s) - 1)) =
          (fun t => ∑ s ∈ Finset.range (m + 1),
            (a s * ((2 * (m - s) : ℕ) : ℝ) * z ^ (2 * (m - s) - 1)) * t ^ (2 * s)) := by
        ext t; apply Finset.sum_congr rfl; intro s _
        simp [Function.update, ← pow_mul]; ring
      rw [hfn]
      have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
        (hasDerivAt_pow (2 * s) (0 : ℝ)).const_mul (a s * ((2 * (m - s) : ℕ) : ℝ) * z ^ (2 * (m - s) - 1)))
      have h00 : (![0, 0, z] : Fin 3 → ℝ) 0 = 0 := rfl
      rw [h00, hd.deriv, Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0)]
      apply Finset.sum_eq_zero; intro s _
      cases s with
      | zero => simp
      | succ s' => simp [zero_pow (show 2 * (s' + 1) - 1 ≠ 0 by omega)]
    | 2, 1 =>
      simp_rw [hg2]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 0 ^ 2 +
            Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 1 ^ 2) ^ s *
            ((2 * (m - s) : ℕ) : ℝ) * Function.update (![0, 0, z] : Fin 3 → ℝ) 1 t 2 ^ (2 * (m - s) - 1)) =
          (fun t => ∑ s ∈ Finset.range (m + 1),
            (a s * ((2 * (m - s) : ℕ) : ℝ) * z ^ (2 * (m - s) - 1)) * t ^ (2 * s)) := by
        ext t; apply Finset.sum_congr rfl; intro s _
        simp [Function.update, ← pow_mul]; ring
      rw [hfn]
      have hd := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun s _ =>
        (hasDerivAt_pow (2 * s) (0 : ℝ)).const_mul (a s * ((2 * (m - s) : ℕ) : ℝ) * z ^ (2 * (m - s) - 1)))
      have h10 : (![0, 0, z] : Fin 3 → ℝ) 1 = 0 := rfl
      rw [h10, hd.deriv, Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1)]
      apply Finset.sum_eq_zero; intro s _
      cases s with
      | zero => simp
      | succ s' => simp [zero_pow (show 2 * (s' + 1) - 1 ≠ 0 by omega)]
    | 2, 2 =>
      simp_rw [hg2]
      have hfn : (fun t => ∑ s ∈ Finset.range (m + 1),
          a s * (Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 0 ^ 2 +
            Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 1 ^ 2) ^ s *
            ((2 * (m - s) : ℕ) : ℝ) * Function.update (![0, 0, z] : Fin 3 → ℝ) 2 t 2 ^ (2 * (m - s) - 1)) =
          (fun t => ((2 * m : ℕ) : ℝ) * t ^ (2 * m - 1)) := by
        ext t
        rw [Finset.sum_eq_single 0]
        · simp [Function.update, ha0]
        · intro s _ hs0; simp [Function.update, zero_pow hs0]
        · intro hnot; exact absurd hm_ge0 hnot
      rw [hfn]
      have hd := (hasDerivAt_pow (2 * m - 1) z).const_mul ((2 * m : ℕ) : ℝ)
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.diagonal_apply_eq]
      rw [hd.deriv, show 2 * m - 1 - 1 = 2 * m - 2 by omega]
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring

/-- Homogeneity of `sectoralH M` of degree `M`. -/
lemma sectoralH_homog' (M : ℕ) (r : ℝ) (x : Fin 3 → ℝ) :
    sectoralH M ((r • x) 0) ((r • x) 1) ((r • x) 2) = r ^ M * sectoralH M (x 0) (x 1) (x 2) := by
  unfold sectoralH; simp only [Pi.smul_apply, smul_eq_mul]
  have h : ((r * x 0 : ℝ) : ℂ) + Complex.I * ((r * x 1 : ℝ) : ℂ) =
      (r : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) := by push_cast; ring
  rw [h, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Affine shift + scaling preserves `IsSmoothC2` and scales gradient by `r` and Hessian by `r²`. -/
lemma isSmoothC2_affine_shift {F : (Fin 3 → ℝ) → ℝ} (hF : IsSmoothC2 F) (x₀ : Fin 3 → ℝ) (r : ℝ) :
    IsSmoothC2 (fun u => F (x₀ + r • u)) ∧
    (∀ u i, grad3D (fun w => F (x₀ + r • w)) u i = r * grad3D F (x₀ + r • u) i) ∧
    (∀ u i l, hess3D (fun w => F (x₀ + r • w)) u i l = r ^ 2 * hess3D F (x₀ + r • u) i l) := by
  have hcont_aff : Continuous (fun u : Fin 3 → ℝ => x₀ + r • u) :=
    continuous_const.add (continuous_id.const_smul r)
  have hg : ∀ u i, HasDerivAt (fun s => F (x₀ + r • Function.update u i s))
      (r * grad3D F (x₀ + r • u) i) (u i) := by
    intro u i
    have hfn : (fun s => F (x₀ + r • Function.update u i s)) =
        (fun s => F (Function.update (x₀ + r • u) i (x₀ i + r * s))) := by
      ext s; congr 1; ext j; by_cases hj : j = i <;> simp [Function.update, hj]
    rw [hfn]
    have hcomp := (hF.hasDeriv1 (x₀ + r • u) i).comp (u i) (((hasDerivAt_id' (u i)).const_mul r).const_add (x₀ i))
    exact hcomp.congr_deriv (by ring)
  have hg_eq : ∀ u i, grad3D (fun w => F (x₀ + r • w)) u i = r * grad3D F (x₀ + r • u) i :=
    fun u i => (hg u i).deriv
  have hh : ∀ u i l, HasDerivAt (fun s => grad3D (fun w => F (x₀ + r • w)) (Function.update u l s) i)
      (r ^ 2 * hess3D F (x₀ + r • u) i l) (u l) := by
    intro u i l; simp_rw [hg_eq]
    have hfn : (fun s => r * grad3D F (x₀ + r • Function.update u l s) i) =
        (fun s => r * grad3D F (Function.update (x₀ + r • u) l (x₀ l + r * s)) i) := by
      ext s; congr 2; ext j; by_cases hj : j = l <;> simp [Function.update, hj]
    rw [hfn]
    have hcomp := ((hF.hasDeriv2 (x₀ + r • u) i l).comp (u l) (((hasDerivAt_id' (u l)).const_mul r).const_add (x₀ l))).const_mul r
    exact hcomp.congr_deriv (by ring)
  have hh_eq : ∀ u i l, hess3D (fun w => F (x₀ + r • w)) u i l = r ^ 2 * hess3D F (x₀ + r • u) i l :=
    fun u i l => (hh u i l).deriv
  refine ⟨⟨hF.cont.comp hcont_aff,
    fun u i => by rw [hg_eq]; exact hg u i,
    fun i => by simp_rw [hg_eq]; exact continuous_const.mul ((hF.cont1 i).comp hcont_aff),
    fun u i l => by rw [hh_eq]; exact hh u i l,
    fun i l => by simp_rw [hh_eq]; exact continuous_const.mul ((hF.cont2 i l).comp hcont_aff)⟩,
    hg_eq, hh_eq⟩

/-- On the `z`-axis `![0, 0, z]`, `sectoralH M` (`M ≥ 3`) has zero gradient and zero Hessian! -/
lemma sectoralH_zaxis_grad_hess (M : ℕ) (hM : 3 ≤ M) (z : ℝ) :
    (∀ i : Fin 3, grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) ![0, 0, z] i = 0) ∧
    (∀ i l : Fin 3, hess3D (fun w => sectoralH M (w 0) (w 1) (w 2)) ![0, 0, z] i l = 0) := by
  have hsm := isSmoothC2_sectoralH M
  have hg_hom : ∀ (r : ℝ) (x : Fin 3 → ℝ) (i : Fin 3),
      grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (r • x) i =
        r ^ (M - 1) * grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) x i := by
    intro r x i
    by_cases hr : r = 0
    · subst hr; rw [zero_smul, zero_pow (by omega), zero_mul]
      unfold grad3D
      have hfn : (fun s => sectoralH M (Function.update (0 : Fin 3 → ℝ) i s 0)
          (Function.update (0 : Fin 3 → ℝ) i s 1) (Function.update (0 : Fin 3 → ℝ) i s 2)) =
          (fun s => s ^ M * sectoralH M (Function.update (0 : Fin 3 → ℝ) i 1 0)
            (Function.update (0 : Fin 3 → ℝ) i 1 1) (Function.update (0 : Fin 3 → ℝ) i 1 2)) := by
        ext s
        have hup : Function.update (0 : Fin 3 → ℝ) i s = s • Function.update (0 : Fin 3 → ℝ) i 1 := by
          ext j; by_cases hj : j = i <;> simp [Function.update, hj]
        rw [hup, sectoralH_homog']
      have h0i : (0 : Fin 3 → ℝ) i = 0 := rfl
      rw [hfn, h0i, ((hasDerivAt_pow M (0 : ℝ)).mul_const _).deriv, zero_pow (by omega)]; ring
    · have h1 := (isSmoothC2_affine_shift hsm 0 r).2.1 x i
      simp only [zero_add] at h1
      have h2 : grad3D (fun w => sectoralH M ((r • w) 0) ((r • w) 1) ((r • w) 2)) x i =
          r ^ M * grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) x i := by
        have hfn : (fun (w : Fin 3 → ℝ) => sectoralH M ((r • w) 0) ((r • w) 1) ((r • w) 2)) =
            (fun (w : Fin 3 → ℝ) => r ^ M * sectoralH M (w 0) (w 1) (w 2)) := funext (sectoralH_homog' M r)
        rw [hfn]; exact ((hsm.hasDeriv1 x i).const_mul (r ^ M)).deriv
      rw [h1] at h2
      have hpow : r ^ M = r * r ^ (M - 1) := by rw [← pow_succ']; congr 1; omega
      rw [hpow, mul_assoc] at h2
      exact mul_left_cancel₀ hr h2
  have h0_grad : ∀ i : Fin 3, grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) 0 i = 0 := by
    intro i; have h := hg_hom 0 0 i; simpa [zero_pow (by omega : M - 1 ≠ 0)] using h
  have h0_hess : ∀ i l : Fin 3, hess3D (fun w => sectoralH M (w 0) (w 1) (w 2)) 0 i l = 0 := by
    intro i l; unfold hess3D; simp only [Matrix.of_apply]
    have hfn : (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update 0 l s) i) =
        (fun s => s ^ (M - 1) * grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update 0 l 1) i) := by
      ext s
      have hup : Function.update (0 : Fin 3 → ℝ) l s = s • Function.update (0 : Fin 3 → ℝ) l 1 := by
        ext j; by_cases hj : j = l <;> simp [Function.update, hj]
      rw [hup, hg_hom]
    have h0l : (0 : Fin 3 → ℝ) l = 0 := rfl
    rw [hfn, h0l, ((hasDerivAt_pow (M - 1) (0 : ℝ)).mul_const _).deriv, zero_pow (by omega)]; ring
  have hg_indep : ∀ (a b c : ℝ) (i : Fin 3),
      grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) ![a, b, c] i =
      grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) ![a, b, 0] i := by
    intro a b c i; unfold grad3D
    match i with
    | 0 =>
      have hfn : (fun s => sectoralH M (Function.update (![a, b, c] : Fin 3 → ℝ) 0 s 0)
          (Function.update (![a, b, c] : Fin 3 → ℝ) 0 s 1) (Function.update (![a, b, c] : Fin 3 → ℝ) 0 s 2)) =
          (fun s => sectoralH M (Function.update (![a, b, 0] : Fin 3 → ℝ) 0 s 0)
          (Function.update (![a, b, 0] : Fin 3 → ℝ) 0 s 1) (Function.update (![a, b, 0] : Fin 3 → ℝ) 0 s 2)) := by
        ext s; simp [Function.update, sectoralH]
      simp only [Matrix.cons_val_zero]; rw [hfn]
    | 1 =>
      have hfn : (fun s => sectoralH M (Function.update (![a, b, c] : Fin 3 → ℝ) 1 s 0)
          (Function.update (![a, b, c] : Fin 3 → ℝ) 1 s 1) (Function.update (![a, b, c] : Fin 3 → ℝ) 1 s 2)) =
          (fun s => sectoralH M (Function.update (![a, b, 0] : Fin 3 → ℝ) 1 s 0)
          (Function.update (![a, b, 0] : Fin 3 → ℝ) 1 s 1) (Function.update (![a, b, 0] : Fin 3 → ℝ) 1 s 2)) := by
        ext s; simp [Function.update, sectoralH]
      have h1a : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
      have h1b : (![a, b, 0] : Fin 3 → ℝ) 1 = b := rfl
      rw [h1a, h1b, hfn]
    | 2 =>
      have h1 : (fun s => sectoralH M (Function.update (![a, b, c] : Fin 3 → ℝ) 2 s 0)
          (Function.update (![a, b, c] : Fin 3 → ℝ) 2 s 1) (Function.update (![a, b, c] : Fin 3 → ℝ) 2 s 2)) =
          (fun _ => sectoralH M a b 0) := by ext s; simp [Function.update, sectoralH]
      have h2 : (fun s => sectoralH M (Function.update (![a, b, 0] : Fin 3 → ℝ) 2 s 0)
          (Function.update (![a, b, 0] : Fin 3 → ℝ) 2 s 1) (Function.update (![a, b, 0] : Fin 3 → ℝ) 2 s 2)) =
          (fun _ => sectoralH M a b 0) := by ext s; simp [Function.update, sectoralH]
      rw [h1, h2, deriv_const, deriv_const]
  have hzero_vec : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> simp
  refine ⟨fun i => by rw [hg_indep 0 0 z i, hzero_vec]; exact h0_grad i, fun i l => ?_⟩
  change deriv (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update ![0, 0, z] l s) i) (![0, 0, z] l) = 0
  match l with
  | 0 =>
    have hfn : (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update ![0, 0, z] 0 s) i) =
        (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update 0 0 s) i) := by
      ext s
      have h1 : Function.update (![0, 0, z] : Fin 3 → ℝ) 0 s = ![s, 0, z] := by ext j; fin_cases j <;> simp [Function.update]
      have h2 : Function.update (0 : Fin 3 → ℝ) 0 s = ![s, 0, 0] := by ext j; fin_cases j <;> simp [Function.update]
      rw [h1, h2, hg_indep s 0 z i]
    rw [hfn]; exact h0_hess i 0
  | 1 =>
    have hfn : (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update ![0, 0, z] 1 s) i) =
        (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update 0 1 s) i) := by
      ext s
      have h1 : Function.update (![0, 0, z] : Fin 3 → ℝ) 1 s = ![0, s, z] := by ext j; fin_cases j <;> simp [Function.update]
      have h2 : Function.update (0 : Fin 3 → ℝ) 1 s = ![0, s, 0] := by ext j; fin_cases j <;> simp [Function.update]
      rw [h1, h2, hg_indep 0 s z i]
    rw [hfn]; exact h0_hess i 1
  | 2 =>
    have hfn : (fun s => grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) (Function.update ![0, 0, z] 2 s) i) =
        (fun _ => 0) := by
      ext s
      have h1 : Function.update (![0, 0, z] : Fin 3 → ℝ) 2 s = ![0, 0, s] := by ext j; fin_cases j <;> simp [Function.update]
      rw [h1, hg_indep 0 0 s i, hzero_vec]; exact h0_grad i
    rw [hfn, deriv_const]

set_option maxHeartbeats 600000 in
/-- **Family D (Outer Axial, `2` equilibria on the `z`-axis at `![0, 0, ±z*]`):**
    For fixed odd `M ≥ 3` and `0 < ε₀ ≤ 1`, there exists `R₂_min_ax ≥ 1` such that for ALL
    `R₂ ≥ R₂_min_ax`, letting `z₀ = √((M - 1) * R₂ / (M + 1))`, `targetHarmonic M (cParam M ε₀ R₂)`
    has `2` distinct strictly nondegenerate critical points `p : Fin 2 → ℝ³` on the `z`-axis
    (`p s 0 = 0`, `p s 1 = 0`) with `z₀ / 2 ≤ √(sqNorm3 (p s)) ≤ 2 * z₀`! -/
theorem family_outer_axial_nondeg (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) :
    ∃ R₂_min_ax : ℝ, 1 ≤ R₂_min_ax ∧
      ∀ R₂ : ℝ, R₂_min_ax ≤ R₂ →
        let z₀ : ℝ := Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ))
        let H := targetHarmonic M (cParam M ε₀ R₂)
        ∃ p : Fin 2 → Fin 3 → ℝ,
          Function.Injective p ∧
          (∀ s, p s 0 = 0 ∧ p s 1 = 0) ∧
          (∀ s, z₀ / 2 ≤ Real.sqrt (sqNorm3 (p s)) ∧ Real.sqrt (sqNorm3 (p s)) ≤ 2 * z₀) ∧
          (∀ s, ∀ i : Fin 3, grad3D H (p s) i = 0) ∧
          (∀ s, Matrix.det (hess3D H (p s)) ≠ 0) := by
  let K : ℕ := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have h2K : 2 * K = M - 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMp1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Tail bound constant `C_tail` for lower-degree terms `k < K - 1` (`2*(k+1) ≤ M - 3`):
  let C_tail : ℝ := (∑ k : Fin (K - 1),
    |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ))) + 1
  have hCtail_pos : 0 < C_tail := by
    have hnn : 0 ≤ ∑ k : Fin (K - 1),
        |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ)) :=
      Finset.sum_nonneg fun k _ => by positivity
    dsimp only [C_tail]; linarith
  -- Choose `R₂_min_ax ≥ 1` so `z₀ ≥ max 4 (4 * √(M * C_tail))`:
  let Z_req : ℝ := max 4 (4 * Real.sqrt ((M : ℝ) * C_tail))
  have hZreq_pos : 0 < Z_req := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let R₂_min_ax : ℝ := max 1 (Z_req ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) + 1)
  refine ⟨R₂_min_ax, le_max_left _ _, fun R₂ hR₂ => ?_⟩
  dsimp only
  have hR₂_pos : 0 < R₂ := by linarith [le_max_left (1 : ℝ) (Z_req ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) + 1)]
  let z₀ : ℝ := Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ))
  have hz₀_sq : z₀ ^ 2 = ((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hz₀_ge_Zreq : Z_req ≤ z₀ := by
    have h1 : Z_req ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ R₂ := by
      have := le_trans (le_max_right 1 _) hR₂; linarith
    have h2 : Z_req ^ 2 ≤ ((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hMm1_pos] at h1
      rw [le_div_iff₀ hMp1_pos]; linarith
    calc Z_req = Real.sqrt (Z_req ^ 2) := (Real.sqrt_sq (le_of_lt hZreq_pos)).symm
      _ ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h2
  have hz₀_ge4 : 4 ≤ z₀ := le_trans (le_max_left _ _) hz₀_ge_Zreq
  have hz₀_pos : 0 < z₀ := by linarith
  let H := targetHarmonic M (cParam M ε₀ R₂)
  -- Explicit `z`-axis gradient and Hessian of `H` via `targetHarmonic_split`, `solidZonal_e3_zaxis_grad_hess`, `sectoralH_zaxis_grad_hess`:
  let φ1 : ℝ → ℝ := fun z =>
    (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
      (2 * ((k.val + 1 : ℕ) : ℝ)) * z ^ (2 * (k.val + 1) - 1)) -
    ((M - 1 : ℕ) : ℝ) * z ^ (M - 2) +
    (((M + 1 : ℕ) : ℝ) / R₂) * z ^ M
  let φ2 : ℝ → ℝ := fun z =>
    (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
      (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)) -
    ((M - 1 : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) - 1) * z ^ (M - 3) +
    (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z ^ (M - 1)
  have hH_zaxis_g : ∀ z : ℝ, ∀ i : Fin 3, grad3D H ![0, 0, z] i = if i = 2 then φ1 z else 0 := by
    intro z i
    have hsplit : H = fun x =>
        (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          solidZonal (2 * (k.val + 1)) e3 x) +
        (-1 : ℝ) * solidZonal (M - 1) e3 x +
        sectoralH M (x 0) (x 1) (x 2) +
        (1 / R₂) * solidZonal (M + 1) e3 x := funext (targetHarmonic_split M hM hodd ε₀ R₂)
    rw [hsplit]
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
      ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv1 ![0, 0, z] i).const_mul
        (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))))
    have hd2 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv1 ![0, 0, z] i).const_mul (-1 : ℝ)
    have hd3 := (isSmoothC2_sectoralH M).hasDeriv1 ![0, 0, z] i
    have hd4 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv1 ![0, 0, z] i).const_mul (1 / R₂)
    have hgd : grad3D (fun x =>
        (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          solidZonal (2 * (k.val + 1)) e3 x) +
        (-1 : ℝ) * solidZonal (M - 1) e3 x +
        sectoralH M (x 0) (x 1) (x 2) +
        (1 / R₂) * solidZonal (M + 1) e3 x) ![0, 0, z] i =
        (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) ![0, 0, z] i) +
        (-1 : ℝ) * grad3D (fun w => solidZonal (M - 1) e3 w) ![0, 0, z] i +
        grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) ![0, 0, z] i +
        (1 / R₂) * grad3D (fun w => solidZonal (M + 1) e3 w) ![0, 0, z] i :=
      (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv
    rw [hgd, (sectoralH_zaxis_grad_hess M hM z).1 i, add_zero]
    have hsum_i : (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
        grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) ![0, 0, z] i) =
        ∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          (if i = 2 then (2 * ((k.val + 1 : ℕ) : ℝ)) * z ^ (2 * (k.val + 1) - 1) else 0) := by
      apply Finset.sum_congr rfl; intro k _
      rw [(solidZonal_e3_zaxis_grad_hess (k.val + 1) (by omega) z).1 i]
    rw [hsum_i, show solidZonal (M - 1) e3 = solidZonal (2 * K) e3 by rw [h2K],
        show solidZonal (M + 1) e3 = solidZonal (2 * (K + 1)) e3 by rw [show M + 1 = 2 * (K + 1) by omega],
        (solidZonal_e3_zaxis_grad_hess K hK z).1 i,
        (solidZonal_e3_zaxis_grad_hess (K + 1) (by omega) z).1 i]
    by_cases hi : i = 2
    · simp only [hi, ↓reduceIte]; dsimp only [φ1]
      rw [show 2 * K - 1 = M - 2 by omega, show 2 * (K + 1) - 1 = M by omega]
      have hK_c : 2 * (K : ℝ) = ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h2K
      have hK1_c : 2 * ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by
        have : 2 * (K + 1) = M + 1 := by omega
        exact_mod_cast this
      rw [hK_c, hK1_c]
      have hsum_assoc : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ) * z ^ (2 * (k.val + 1) - 1))) =
          ∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            (2 * ((k.val + 1 : ℕ) : ℝ)) * z ^ (2 * (k.val + 1) - 1) := by
        apply Finset.sum_congr rfl; intro k _; ring
      rw [hsum_assoc]; ring
    · simp [hi]
  have hH_zaxis_h : ∀ z : ℝ, hess3D H ![0, 0, z] = Matrix.diagonal ![-(φ2 z) / 2, -(φ2 z) / 2, φ2 z] := by
    intro z
    have hsplit : H = fun x =>
        (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          solidZonal (2 * (k.val + 1)) e3 x) +
        (-1 : ℝ) * solidZonal (M - 1) e3 x +
        sectoralH M (x 0) (x 1) (x 2) +
        (1 / R₂) * solidZonal (M + 1) e3 x := funext (targetHarmonic_split M hM hodd ε₀ R₂)
    have hgrad_all : ∀ x i, grad3D H x i =
        (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) x i) +
        (-1 : ℝ) * grad3D (fun w => solidZonal (M - 1) e3 w) x i +
        grad3D (fun w => sectoralH M (w 0) (w 1) (w 2)) x i +
        (1 / R₂) * grad3D (fun w => solidZonal (M + 1) e3 w) x i := by
      intro x i; rw [hsplit]
      have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
        ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv1 x i).const_mul
          (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))))
      have hd2 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv1 x i).const_mul (-1 : ℝ)
      have hd3 := (isSmoothC2_sectoralH M).hasDeriv1 x i
      have hd4 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv1 x i).const_mul (1 / R₂)
      exact (((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv
    ext i l
    change deriv (fun s => grad3D H (Function.update ![0, 0, z] l s) i) (![0, 0, z] l) = _
    simp_rw [hgrad_all]
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
      ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv2 ![0, 0, z] i l).const_mul
        (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))))
    have hd2 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv2 ![0, 0, z] i l).const_mul (-1 : ℝ)
    have hd3 := (isSmoothC2_sectoralH M).hasDeriv2 ![0, 0, z] i l
    have hd4 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv2 ![0, 0, z] i l).const_mul (1 / R₂)
    rw [(((hd1.fun_add hd2).fun_add hd3).fun_add hd4).deriv, (sectoralH_zaxis_grad_hess M hM z).2 i l, add_zero]
    have hsum_il : (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
        hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) ![0, 0, z] i l) =
        ∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1))) *
          (Matrix.diagonal ![-((k.val + 1 : ℕ) : ℝ) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2),
                             -((k.val + 1 : ℕ) : ℝ) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2),
                             2 * ((k.val + 1 : ℕ) : ℝ) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)] i l) := by
      apply Finset.sum_congr rfl; intro k _
      rw [congrFun (congrFun (solidZonal_e3_zaxis_grad_hess (k.val + 1) (by omega) z).2 i) l]
    have hK_mat := congrFun (congrFun (solidZonal_e3_zaxis_grad_hess K hK z).2 i) l
    have hK1_mat := congrFun (congrFun (solidZonal_e3_zaxis_grad_hess (K + 1) (by omega) z).2 i) l
    rw [hsum_il, show solidZonal (M - 1) e3 = solidZonal (2 * K) e3 by rw [h2K],
        show solidZonal (M + 1) e3 = solidZonal (2 * (K + 1)) e3 by rw [show M + 1 = 2 * (K + 1) by omega],
        hK_mat, hK1_mat]
    have hK_c : 2 * (K : ℝ) = ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h2K
    have hK1_c : 2 * ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by
      have : 2 * (K + 1) = M + 1 := by omega
      exact_mod_cast this
    have h2K1_c : 2 * ((K + 1 : ℕ) : ℝ) - 1 = (M : ℝ) := by
      rw [hK1_c]; push_cast; ring
    by_cases hil : i = l
    · subst hil
      simp only [Matrix.diagonal_apply_eq]
      match i with
      | 0 =>
        simp only [Matrix.cons_val_zero]
        dsimp only [φ2]
        rw [show 2 * K - 2 = M - 3 by omega, show 2 * (K + 1) - 2 = M - 1 by omega]
        have hsum0 : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            (-((k.val + 1 : ℕ) : ℝ) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2))) =
            -(1 / 2 : ℝ) * (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hsum0]
        have hKc2 : (K : ℝ) = ((M - 1 : ℕ) : ℝ) / 2 := by linarith
        have hK1c2 : ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) / 2 := by linarith
        rw [h2K1_c, hK_c, hKc2, hK1c2]; ring
      | 1 =>
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        dsimp only [φ2]
        rw [show 2 * K - 2 = M - 3 by omega, show 2 * (K + 1) - 2 = M - 1 by omega]
        have hsum1 : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            (-((k.val + 1 : ℕ) : ℝ) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2))) =
            -(1 / 2 : ℝ) * (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
        rw [hsum1]
        have hKc2 : (K : ℝ) = ((M - 1 : ℕ) : ℝ) / 2 := by linarith
        have hK1c2 : ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) / 2 := by linarith
        rw [h2K1_c, hK_c, hKc2, hK1c2]; ring
      | 2 =>
        simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        dsimp only [φ2]
        rw [show 2 * K - 2 = M - 3 by omega, show 2 * (K + 1) - 2 = M - 1 by omega]
        have hsum2 : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            (2 * ((k.val + 1 : ℕ) : ℝ) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2))) =
            ∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2) := by
          apply Finset.sum_congr rfl; intro k _; ring
        rw [hsum2, h2K1_c, hK_c, hK1_c]; ring
    · simp [Matrix.diagonal_apply_ne _ hil]
  -- IVT for `φ1` on `[z_lo, z_hi] := [(1 - 1/(4M)) z₀, (1 + 1/(4M)) z₀]`!
  let δM : ℝ := 1 / (4 * (M : ℝ))
  let z_lo : ℝ := (1 - δM) * z₀
  let z_hi : ℝ := (1 + δM) * z₀
  have hδM_pos : 0 < δM := by positivity
  have hδM_le : δM ≤ 1 / 12 := by
    dsimp only [δM]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hzlo_ge : z₀ / 2 ≤ z_lo := by dsimp only [z_lo]; nlinarith [hz₀_pos, hδM_le]
  have hzlo_ge2 : 2 ≤ z_lo := by linarith
  have hzlo_pos : 0 < z_lo := by linarith
  have hzhi_le : z_hi ≤ 2 * z₀ := by dsimp only [z_hi]; nlinarith [hz₀_pos, hδM_le]
  -- Tail estimates for any `z ≥ z₀ / 2`:
  have htail1 : ∀ z : ℝ, z₀ / 2 ≤ z →
      |∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        (2 * ((k.val + 1 : ℕ) : ℝ)) * z ^ (2 * (k.val + 1) - 1)| ≤ C_tail * z ^ (M - 2) / z ^ 2 := by
    intro z hz
    have hz_ge2 : 2 ≤ z := by linarith
    have hz_pos : 0 < z := by linarith
    calc |∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ)) * z ^ (2 * (k.val + 1) - 1)|
        ≤ ∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ)) * z ^ (2 * (k.val + 1) - 1)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (K - 1), (|chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) *
          (2 * ((k.val + 1 : ℕ) : ℝ))) * (z ^ (M - 2) / z ^ 2) := by
          apply Finset.sum_le_sum; intro k _
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hε₀ _),
              abs_of_pos (by positivity : 0 < 2 * ((k.val + 1 : ℕ) : ℝ)),
              abs_of_pos (pow_pos hz_pos _)]
          have hε1 : ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hε₀) hε₀_le1
          have h2k_ge1 : (1 : ℝ) ≤ 2 * ((k.val + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k.val)
            linarith
          have hz_pow : z ^ (2 * (k.val + 1) - 1) ≤ z ^ (M - 2) / z ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hz_pos), ← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by have := k.isLt; omega)
          have h1 : |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) * (2 * ((k.val + 1 : ℕ) : ℝ)) ≤
              |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ)) := by
            have ha : |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤
                |chebCoeff K ⟨k.val, by omega⟩| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
            have hb : |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) ≤
                |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ)) := by
              have hnn : 0 ≤ |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) := by positivity
              nlinarith [h2k_ge1]
            have hc := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 2 * ((k.val + 1 : ℕ) : ℝ))
            linarith
          exact mul_le_mul h1 hz_pow (by positivity) (by positivity)
      _ ≤ C_tail * z ^ (M - 2) / z ^ 2 := by
          rw [← Finset.sum_mul, mul_div_assoc]; dsimp only [C_tail]
          have hpos : 0 ≤ z ^ (M - 2) / z ^ 2 := by positivity
          nlinarith
  have htail2 : ∀ z : ℝ, z₀ / 2 ≤ z →
      |∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)| ≤
      C_tail * z ^ (M - 3) / z ^ 2 := by
    intro z hz
    have hz_ge2 : 2 ≤ z := by linarith
    have hz_pos : 0 < z := by linarith
    calc |∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)|
        ≤ ∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z ^ (2 * (k.val + 1) - 2)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (K - 1), (|chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) *
          (2 * ((k.val + 1 : ℕ) : ℝ))) * (z ^ (M - 3) / z ^ 2) := by
          apply Finset.sum_le_sum; intro k _
          have h2k_ge2 : (2 : ℝ) ≤ 2 * ((k.val + 1 : ℕ) : ℝ) := by
            have : (1 : ℝ) ≤ ((k.val + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k.val)
            linarith
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hε₀ _),
              abs_of_pos (by linarith : 0 < 2 * ((k.val + 1 : ℕ) : ℝ)),
              abs_of_pos (by linarith : 0 < 2 * ((k.val + 1 : ℕ) : ℝ) - 1),
              abs_of_pos (pow_pos hz_pos _)]
          have hε1 : ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hε₀) hε₀_le1
          have hz_pow : z ^ (2 * (k.val + 1) - 2) ≤ z ^ (M - 3) / z ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hz_pos), ← pow_add]
            exact pow_le_pow_right₀ (by linarith) (by have := k.isLt; omega)
          have h1 : |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) ≤
              |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ)) := by
            have ha : |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤
                |chebCoeff K ⟨k.val, by omega⟩| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
            have hb : |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) ≤
                |chebCoeff K ⟨k.val, by omega⟩| * (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have hfac_nn : 0 ≤ (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) :=
              mul_nonneg (by linarith) (by linarith)
            have hc := mul_le_mul_of_nonneg_right ha hfac_nn
            linarith
          exact mul_le_mul h1 hz_pow (by positivity) (by positivity)
      _ ≤ C_tail * z ^ (M - 3) / z ^ 2 := by
          rw [← Finset.sum_mul, mul_div_assoc]; dsimp only [C_tail]
          have hpos : 0 ≤ z ^ (M - 3) / z ^ 2 := by positivity
          nlinarith
  -- Key smallness: `C_tail / (z₀ / 2)² ≤ 1 / (4 * M) ≤ (M - 1) / (4 * M)`!
  have hC_small : C_tail / (z₀ / 2) ^ 2 ≤ 1 / (4 * (M : ℝ)) := by
    have h1 : 4 * Real.sqrt ((M : ℝ) * C_tail) ≤ z₀ := le_trans (le_max_right _ _) hz₀_ge_Zreq
    have h2 : 16 * ((M : ℝ) * C_tail) ≤ z₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  -- Sign of `φ1 z_lo ≤ 0` and `φ1 z_hi ≥ 0`:
  have hφ1_lo : φ1 z_lo ≤ 0 := by
    dsimp only [φ1]
    have ht := (abs_le.mp (htail1 z_lo hzlo_ge)).2
    have hpowM : z_lo ^ M = z_lo ^ (M - 2) * z_lo ^ 2 := by rw [← pow_add]; congr 1; omega
    have hlead : (((M + 1 : ℕ) : ℝ) / R₂) * z_lo ^ 2 - ((M - 1 : ℕ) : ℝ) =
        ((M - 1 : ℕ) : ℝ) * ((1 - δM) ^ 2 - 1) := by
      dsimp only [z_lo]; rw [mul_pow, hz₀_sq]; field_simp [ne_of_gt hR₂_pos, ne_of_gt hMp1_pos]
    have hneg : (1 - δM) ^ 2 - 1 ≤ -1 / (3 * (M : ℝ)) := by
      dsimp only [δM]
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      field_simp [hne]; nlinarith
    have hcz : C_tail / z_lo ^ 2 ≤ 1 / (4 * (M : ℝ)) := by
      calc C_tail / z_lo ^ 2 ≤ C_tail / (z₀ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hCtail_pos) (by positivity) (pow_le_pow_left₀ (by positivity) hzlo_ge 2)
        _ ≤ 1 / (4 * (M : ℝ)) := hC_small
    have hMm1_ge2 : (2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
    have hcomb : C_tail / z_lo ^ 2 + ((M - 1 : ℕ) : ℝ) * ((1 - δM) ^ 2 - 1) ≤ 0 := by
      have h1 : ((M - 1 : ℕ) : ℝ) * ((1 - δM) ^ 2 - 1) ≤ 2 * (-1 / (3 * (M : ℝ))) := by
        have hpos3 : 0 < 1 / (3 * (M : ℝ)) := div_pos zero_lt_one (mul_pos (by norm_num) hM_pos)
        have hneg'' : -1 / (3 * (M : ℝ)) = -(1 / (3 * (M : ℝ))) := neg_div _ _
        have hneg' : 1 / (3 * (M : ℝ)) ≤ -((1 - δM) ^ 2 - 1) := by linarith [hneg, hneg'']
        have hmul := mul_le_mul hMm1_ge2 hneg' (le_of_lt hpos3) (le_of_lt hMm1_pos)
        linarith [hmul, hneg'']
      have h2 : 1 / (4 * (M : ℝ)) + 2 * (-1 / (3 * (M : ℝ))) ≤ 0 := by
        have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
        rw [show 1 / (4 * (M : ℝ)) + 2 * (-1 / (3 * (M : ℝ))) = -(5 / (12 * (M : ℝ))) by field_simp [hne]; ring]
        exact neg_nonpos.mpr (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hzlo_pos) (M - 2))
    rw [zero_mul] at hmul
    rw [hpowM]
    have heq : (((M + 1 : ℕ) : ℝ) / R₂) * (z_lo ^ (M - 2) * z_lo ^ 2) - ((M - 1 : ℕ) : ℝ) * z_lo ^ (M - 2) =
        (((M + 1 : ℕ) : ℝ) / R₂ * z_lo ^ 2 - ((M - 1 : ℕ) : ℝ)) * z_lo ^ (M - 2) := by ring
    rw [hlead] at heq
    have heq2 : C_tail * z_lo ^ (M - 2) / z_lo ^ 2 = (C_tail / z_lo ^ 2) * z_lo ^ (M - 2) := by ring
    linarith
  have hφ1_hi : 0 ≤ φ1 z_hi := by
    dsimp only [φ1]
    have hzhi_ge : z₀ / 2 ≤ z_hi := by dsimp only [z_hi]; nlinarith [hz₀_pos, hδM_pos]
    have hzhi_pos : 0 < z_hi := by linarith
    have ht := (abs_le.mp (htail1 z_hi hzhi_ge)).1
    have hpowM : z_hi ^ M = z_hi ^ (M - 2) * z_hi ^ 2 := by rw [← pow_add]; congr 1; omega
    have hlead : (((M + 1 : ℕ) : ℝ) / R₂) * z_hi ^ 2 - ((M - 1 : ℕ) : ℝ) =
        ((M - 1 : ℕ) : ℝ) * ((1 + δM) ^ 2 - 1) := by
      dsimp only [z_hi]; rw [mul_pow, hz₀_sq]; field_simp [ne_of_gt hR₂_pos, ne_of_gt hMp1_pos]
    have hpos_d : 1 / (2 * (M : ℝ)) ≤ (1 + δM) ^ 2 - 1 := by
      dsimp only [δM]; have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
      have hdiff : (1 + 1 / (4 * (M : ℝ))) ^ 2 - 1 - 1 / (2 * (M : ℝ)) = 1 / (16 * (M : ℝ) ^ 2) := by
        field_simp [hne]; ring
      have hpos' : 0 < 1 / (16 * (M : ℝ) ^ 2) := by positivity
      linarith
    have hcz : C_tail / z_hi ^ 2 ≤ 1 / (4 * (M : ℝ)) := by
      calc C_tail / z_hi ^ 2 ≤ C_tail / (z₀ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hCtail_pos) (by positivity) (pow_le_pow_left₀ (by positivity) hzhi_ge 2)
        _ ≤ 1 / (4 * (M : ℝ)) := hC_small
    have hMm1_ge2 : (2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
    have hcomb : 0 ≤ ((M - 1 : ℕ) : ℝ) * ((1 + δM) ^ 2 - 1) - C_tail / z_hi ^ 2 := by
      have h1 : 2 * (1 / (2 * (M : ℝ))) ≤ ((M - 1 : ℕ) : ℝ) * ((1 + δM) ^ 2 - 1) :=
        mul_le_mul hMm1_ge2 hpos_d (by positivity) (by positivity)
      have h2 : 1 / (4 * (M : ℝ)) ≤ 2 * (1 / (2 * (M : ℝ))) := by
        have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
        have hdiff : 2 * (1 / (2 * (M : ℝ))) - 1 / (4 * (M : ℝ)) = 3 / (4 * (M : ℝ)) := by
          field_simp [hne]; ring
        have hpos' : 0 < 3 / (4 * (M : ℝ)) := by positivity
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hzhi_pos) (M - 2))
    rw [zero_mul] at hmul
    rw [hpowM]
    have heq : (((M + 1 : ℕ) : ℝ) / R₂) * (z_hi ^ (M - 2) * z_hi ^ 2) - ((M - 1 : ℕ) : ℝ) * z_hi ^ (M - 2) =
        (((M + 1 : ℕ) : ℝ) / R₂ * z_hi ^ 2 - ((M - 1 : ℕ) : ℝ)) * z_hi ^ (M - 2) := by ring
    rw [hlead] at heq
    have heq2 : C_tail * z_hi ^ (M - 2) / z_hi ^ 2 = (C_tail / z_hi ^ 2) * z_hi ^ (M - 2) := by ring
    linarith
  -- Apply IVT to continuous `φ1` on `[z_lo, z_hi]`:
  have hφ1_cont : ContinuousOn φ1 (Set.Icc z_lo z_hi) := by
    dsimp only [φ1]; fun_prop
  obtain ⟨z_star, hz_mem, hz_zero⟩ := intermediate_value_Icc (by dsimp only [z_lo, z_hi]; nlinarith [hz₀_pos, hδM_pos])
    hφ1_cont ⟨hφ1_lo, hφ1_hi⟩
  have hz_pos : 0 < z_star := lt_of_lt_of_le hzlo_pos hz_mem.1
  have hz_ge : z₀ / 2 ≤ z_star := le_trans hzlo_ge hz_mem.1
  -- Show `φ2 z_star > 0`!
  have hφ2_pos : 0 < φ2 z_star := by
    dsimp only [φ2]
    have ht := (abs_le.mp (htail2 z_star hz_ge)).1
    have hpowM : z_star ^ (M - 1) = z_star ^ (M - 3) * z_star ^ 2 := by rw [← pow_add]; congr 1; omega
    have hcz : C_tail / z_star ^ 2 ≤ 1 / (4 * (M : ℝ)) := by
      calc C_tail / z_star ^ 2 ≤ C_tail / (z₀ / 2) ^ 2 :=
            div_le_div_of_nonneg_left (le_of_lt hCtail_pos) (by positivity) (pow_le_pow_left₀ (by positivity) hz_ge 2)
        _ ≤ 1 / (4 * (M : ℝ)) := hC_small
    have hlead_ge : (3 / 2 : ℝ) * ((M - 1 : ℕ) : ℝ) ≤
        (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z_star ^ 2 - ((M - 1 : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) - 1) := by
      have hsq_ge : z_lo ^ 2 ≤ z_star ^ 2 := pow_le_pow_left₀ (le_of_lt hzlo_pos) hz_mem.1 2
      have h1 : (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z_lo ^ 2 =
          ((M - 1 : ℕ) : ℝ) * (M : ℝ) * (1 - δM) ^ 2 := by
        dsimp only [z_lo]; rw [mul_pow, hz₀_sq]; field_simp [ne_of_gt hR₂_pos, ne_of_gt hMp1_pos]
      have h2 : (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z_lo ^ 2 ≤ (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z_star ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      have h3 : (3 / 2 : ℝ) ≤ (M : ℝ) * (1 - δM) ^ 2 - (((M - 1 : ℕ) : ℝ) - 1) := by
        have hMm1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
        rw [hMm1]; dsimp only [δM]
        have hne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
        have hdiff : (M : ℝ) * (1 - 1 / (4 * (M : ℝ))) ^ 2 - ((M : ℝ) - 1 - 1) - 3 / 2 =
            1 / (16 * (M : ℝ)) := by field_simp [hne]; ring
        have hpos' : 0 < 1 / (16 * (M : ℝ)) := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hMm1_pos)
      linarith
    have hMm1_ge2 : (2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M - 1)
    have h14M_le1 : 1 / (4 * (M : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [show (3 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]
    have hcomb : 1 ≤ (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z_star ^ 2 -
        ((M - 1 : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) - 1) - C_tail / z_star ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb (pow_nonneg (le_of_lt hz_pos) (M - 3))
    have hpow_pos : 0 < z_star ^ (M - 3) := pow_pos hz_pos (M - 3)
    rw [hpowM]
    have heq : (((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * (z_star ^ (M - 3) * z_star ^ 2) -
        ((M - 1 : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) - 1) * z_star ^ (M - 3) =
        ((((M + 1 : ℕ) : ℝ) * (M : ℝ) / R₂) * z_star ^ 2 -
          ((M - 1 : ℕ) : ℝ) * (((M - 1 : ℕ) : ℝ) - 1)) * z_star ^ (M - 3) := by ring
    have heq2 : C_tail * z_star ^ (M - 3) / z_star ^ 2 = (C_tail / z_star ^ 2) * z_star ^ (M - 3) := by ring
    linarith
  -- Parity: `φ1 (-z) = -φ1 z` (all odd powers) and `φ2 (-z) = φ2 z` (all even powers)!
  have hφ1_odd : φ1 (-z_star) = -φ1 z_star := by
    dsimp only [φ1]
    have hM2_odd : Odd (M - 2) := by rcases hodd with ⟨t, rfl⟩; exact ⟨t - 1, by omega⟩
    have hsum_neg : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        (2 * ((k.val + 1 : ℕ) : ℝ)) * (-z_star) ^ (2 * (k.val + 1) - 1)) =
        -(∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ)) * z_star ^ (2 * (k.val + 1) - 1)) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro k _
      have hko : Odd (2 * (k.val + 1) - 1) := ⟨k.val, by omega⟩
      rw [hko.neg_pow]; ring
    rw [hsum_neg, hM2_odd.neg_pow, hodd.neg_pow]; ring
  have hφ2_even : φ2 (-z_star) = φ2 z_star := by
    dsimp only [φ2]
    have hM3_even : Even (M - 3) := by rcases hodd with ⟨t, rfl⟩; exact ⟨t - 1, by omega⟩
    have hM1_even : Even (M - 1) := by rcases hodd with ⟨t, rfl⟩; exact ⟨t, by omega⟩
    have hsum_ev : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * (-z_star) ^ (2 * (k.val + 1) - 2)) =
        ∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          (2 * ((k.val + 1 : ℕ) : ℝ)) * (2 * ((k.val + 1 : ℕ) : ℝ) - 1) * z_star ^ (2 * (k.val + 1) - 2) := by
      apply Finset.sum_congr rfl; intro k _
      have hke : Even (2 * (k.val + 1) - 2) := ⟨k.val, by omega⟩
      rw [hke.neg_pow]
    rw [hsum_ev, hM3_even.neg_pow, hM1_even.neg_pow]
  -- Assemble the `2` outer axial equilibria `![0, 0, z_star]` and `![0, 0, -z_star]`:
  let p : Fin 2 → Fin 3 → ℝ := fun s => if s = 0 then ![0, 0, z_star] else ![0, 0, -z_star]
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · have h2 := congrFun hab 2; simp [p] at h2; linarith
    · have h2 := congrFun hab 2; simp [p] at h2; linarith
    · rfl
  · intro s; fin_cases s <;> simp [p]
  · intro s
    have hsq : sqNorm3 (p s) = z_star ^ 2 := by
      fin_cases s <;> simp [p, sqNorm3]
    rw [hsq, Real.sqrt_sq (le_of_lt hz_pos)]
    exact ⟨hz_ge, le_trans hz_mem.2 hzhi_le⟩
  · intro s i
    match s with
    | 0 => simp only [p, ↓reduceIte]; rw [hH_zaxis_g z_star i, hz_zero]; split_ifs <;> rfl
    | 1 =>
      simp only [p, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      rw [hH_zaxis_g (-z_star) i, hφ1_odd, hz_zero, neg_zero]; split_ifs <;> rfl
  · intro s
    have hdet_of : ∀ z : ℝ, 0 < φ2 z → Matrix.det (hess3D H ![0, 0, z]) ≠ 0 := by
      intro z hpos
      rw [hH_zaxis_h z, Matrix.det_diagonal, Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hne : φ2 z ≠ 0 := ne_of_gt hpos
      have hhalf : -(φ2 z) / 2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hne) (by norm_num)
      exact mul_ne_zero (mul_ne_zero hhalf hhalf) hne
    match s with
    | 0 => simp only [p, ↓reduceIte]; exact hdet_of z_star hφ2_pos
    | 1 =>
      simp only [p, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact hdet_of (-z_star) (by rwa [hφ2_even])

/-! ## Section 4: Family E — Generalized ABK Hyperbola (`2 * M` equilibria near `(r₀, ±z₀)`) -/

/-- Helper: any smooth function `f : ℝ³ → ℝ` whose `C²` partials are `C¹` (`IsSmoothC2` on `grad3D` and `hess3D`,
    specifically `ContDiff ℝ 3 f`) with `grad3D f 0 = 0` and `hess3D f 0 = 0` satisfies quadratic gradient
    and linear Hessian bounds on `closedBall 0 1`! -/
private lemma taylor_order3_bounds {f : (Fin 3 → ℝ) → ℝ} (hf_sm : IsSmoothC2 f)
    (hhess_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
      ∀ i l : Fin 3, |hess3D f v i l - hess3D f 0 i l| ≤ L * dist v 0)
    (hg0 : ∀ i : Fin 3, grad3D f 0 i = 0)
    (hh0 : ∀ i l : Fin 3, hess3D f 0 i l = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
      (∀ i l : Fin 3, |hess3D f v i l| ≤ L * dist v 0) ∧
      (∀ i : Fin 3, |grad3D f v i| ≤ 3 * L * (dist v 0) ^ 2) := by
  obtain ⟨L, hL_nn, hL⟩ := hhess_lip
  refine ⟨L, hL_nn, fun v hv => ⟨fun i l => ?_, fun i => ?_⟩⟩
  · have h := hL v hv i l; rwa [hh0 i l, sub_zero] at h
  · -- 3-step axis MVT from `0` to `v`: `p0 = 0`, `p1 = ![v 0, 0, 0]`, `p2 = ![v 0, v 1, 0]`, `p3 = v`!
    let p0 : Fin 3 → ℝ := 0
    let p1 : Fin 3 → ℝ := Function.update p0 0 (v 0)
    let p2 : Fin 3 → ℝ := Function.update p1 1 (v 1)
    let p3 : Fin 3 → ℝ := Function.update p2 2 (v 2)
    have hp3 : p3 = v := by ext j; fin_cases j <;> simp [p3, p2, p1, p0, Function.update]
    have hstep : ∀ (base : Fin 3 → ℝ) (k : Fin 3),
        base k = 0 →
        (∀ t ∈ Set.uIcc (0 : ℝ) (v k), Function.update base k t ∈ Metric.closedBall (0 : Fin 3 → ℝ) (dist v 0)) →
        |grad3D f (Function.update base k (v k)) i - grad3D f base i| ≤ L * (dist v 0) ^ 2 := by
      intro base k hbk hseg
      have hdv : |v k| ≤ dist v 0 := by
        have h := dist_le_pi_dist v 0 k; simpa [Real.dist_eq] using h
      by_cases hvk : v k = 0
      · rw [hvk, ← hbk, Function.update_eq_self, sub_self, abs_zero]; positivity
      · have hdist_le1 : dist v 0 ≤ 1 := Metric.mem_closedBall.mp hv
        have hmv : ∀ a b : ℝ, a < b → Set.Icc a b = Set.uIcc 0 (v k) →
            |grad3D f (Function.update base k b) i - grad3D f (Function.update base k a) i| ≤
              L * (dist v 0) ^ 2 := by
          intro a b hab heq_icc
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope
            (fun t => grad3D f (Function.update base k t) i)
            (fun t => hess3D f (Function.update base k t) i k) hab
            (fun t _ => ((hf_sm.cont1 i).comp (by
              rw [continuous_pi_iff]; intro j
              by_cases hj : j = k
              · subst hj; simpa [Function.update] using continuous_id'
              · simpa [Function.update, hj] using continuous_const)).continuousAt.continuousWithinAt)
            (fun t _ => by
              have h := hf_sm.hasDeriv2 (Function.update base k t) i k
              simpa [Function.update_idem, Function.update_self] using h)
          have hξ_mem : Function.update base k ξ ∈ Metric.closedBall (0 : Fin 3 → ℝ) (dist v 0) :=
            hseg ξ (by rw [← heq_icc]; exact ⟨le_of_lt hξ.1, le_of_lt hξ.2⟩)
          have hξ_1 : Function.update base k ξ ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1 :=
            Metric.closedBall_subset_closedBall hdist_le1 hξ_mem
          have hξ_bnd : |hess3D f (Function.update base k ξ) i k| ≤ L * dist v 0 := by
            have h1 := hL (Function.update base k ξ) hξ_1 i k
            rw [hh0 i k, sub_zero] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hξ_mem) hL_nn)
          have hba : b - a = |v k| := by
            rcases lt_or_gt_of_ne hvk with hneg | hpos
            · rw [Set.uIcc_of_ge (le_of_lt hneg)] at heq_icc
              have ha' : a = v k := by
                have := congrArg sInf heq_icc; rw [csInf_Icc (le_of_lt hab), csInf_Icc (le_of_lt hneg)] at this; exact this
              have hb' : b = 0 := by
                have := congrArg sSup heq_icc; rw [csSup_Icc (le_of_lt hab), csSup_Icc (le_of_lt hneg)] at this; exact this
              rw [ha', hb', abs_of_neg hneg]; ring
            · rw [Set.uIcc_of_le (le_of_lt hpos)] at heq_icc
              have ha' : a = 0 := by
                have := congrArg sInf heq_icc; rw [csInf_Icc (le_of_lt hab), csInf_Icc (le_of_lt hpos)] at this; exact this
              have hb' : b = v k := by
                have := congrArg sSup heq_icc; rw [csSup_Icc (le_of_lt hab), csSup_Icc (le_of_lt hpos)] at this; exact this
              rw [ha', hb', abs_of_pos hpos]; ring
          have hne : b - a ≠ 0 := by linarith
          rw [eq_div_iff hne] at hslope
          rw [← hslope, abs_mul, abs_of_pos (by linarith : 0 < b - a), hba]
          calc |hess3D f (Function.update base k ξ) i k| * |v k|
              ≤ (L * dist v 0) * dist v 0 := mul_le_mul hξ_bnd hdv (abs_nonneg _) (by positivity)
            _ = L * (dist v 0) ^ 2 := by ring
        rcases lt_or_gt_of_ne hvk with hneg | hpos
        · have h := hmv (v k) 0 hneg (Set.uIcc_of_ge (le_of_lt hneg)).symm
          rw [← hbk, Function.update_eq_self, abs_sub_comm] at h; exact h
        · have h := hmv 0 (v k) hpos (Set.uIcc_of_le (le_of_lt hpos)).symm
          rw [← hbk, Function.update_eq_self] at h; exact h
    have hmem_seg : ∀ (base : Fin 3 → ℝ) (k : Fin 3),
        (∀ j, j ≠ k → |base j| ≤ dist v 0) →
        ∀ t ∈ Set.uIcc (0 : ℝ) (v k), Function.update base k t ∈ Metric.closedBall (0 : Fin 3 → ℝ) (dist v 0) := by
      intro base k hbase t ht
      rw [Metric.mem_closedBall, dist_pi_le_iff dist_nonneg]
      intro j; rw [Pi.zero_apply, Real.dist_eq, sub_zero]
      by_cases hj : j = k
      · subst hj; simp only [Function.update_self]
        have hdv : |v j| ≤ dist v 0 := by have h := dist_le_pi_dist v 0 j; simpa [Real.dist_eq] using h
        rw [Set.mem_uIcc] at ht
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg h1]; exact le_trans h2 (le_trans (le_abs_self _) hdv)
        · rw [abs_of_nonpos h2]; have := neg_le_abs (v j); linarith
      · simp only [Function.update_of_ne hj]; exact hbase j hj
    have hd_coord : ∀ j : Fin 3, |v j| ≤ dist v 0 := fun j => by
      have h := dist_le_pi_dist v 0 j; simpa [Real.dist_eq] using h
    have hs1 : |grad3D f p1 i - grad3D f p0 i| ≤ L * (dist v 0) ^ 2 :=
      hstep p0 0 rfl (hmem_seg p0 0 (fun j _ => by simp [p0, dist_nonneg]))
    have hs2 : |grad3D f p2 i - grad3D f p1 i| ≤ L * (dist v 0) ^ 2 :=
      hstep p1 1 (by simp [p1, p0, Function.update]) (hmem_seg p1 1 (fun j hj => by
        by_cases hj0 : j = 0
        · subst hj0; simpa [p1, Function.update] using hd_coord 0
        · simp [p1, p0, Function.update, hj0, dist_nonneg]))
    have hs3 : |grad3D f p3 i - grad3D f p2 i| ≤ L * (dist v 0) ^ 2 :=
      hstep p2 2 (by simp [p2, p1, p0, Function.update]) (hmem_seg p2 2 (fun j hj => by
        match j with
        | 0 => simpa [p2, p1, Function.update] using hd_coord 0
        | 1 => simpa [p2, Function.update] using hd_coord 1
        | 2 => exact absurd rfl hj))
    rw [hp3] at hs3
    have h0 : grad3D f p0 i = 0 := hg0 i
    calc |grad3D f v i|
        = |(grad3D f v i - grad3D f p2 i) + ((grad3D f p2 i - grad3D f p1 i) + (grad3D f p1 i - grad3D f p0 i))| := by
            rw [h0]; ring_nf
      _ ≤ |grad3D f v i - grad3D f p2 i| + |(grad3D f p2 i - grad3D f p1 i) + (grad3D f p1 i - grad3D f p0 i)| :=
            abs_add_le _ _
      _ ≤ |grad3D f v i - grad3D f p2 i| + (|grad3D f p2 i - grad3D f p1 i| + |grad3D f p1 i - grad3D f p0 i|) :=
            add_le_add le_rfl (abs_add_le _ _)
      _ ≤ 3 * L * (dist v 0) ^ 2 := by linarith

/-- Any smooth `C^∞` function `f : ℝ³ → ℝ` (`ContDiff ℝ ⊤ f`) has Lipschitz Hessian on `closedBall 0 1`! -/
private lemma hess3D_lip_of_contDiff {f : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
      ∀ i l : Fin 3, |hess3D f v i l - hess3D f 0 i l| ≤ L * dist v 0 := by
  have hg_eq : ∀ i : Fin 3, (fun x => grad3D f x i) =
      (fun x => fderiv ℝ f x (Pi.single i 1)) := by
    intro i; ext x
    have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact (hf.differentiable (by simp) x).hasFDerivAt
    have hup : HasDerivAt (fun s => Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]; intro j
      by_cases hj : j = i
      · subst hj; simpa [Function.update, Pi.single_eq_same] using hasDerivAt_id' (x j)
      · simpa [Function.update, hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x i) (x j)
    have hcomp := hfd.comp_hasDerivAt (x i) hup
    have h1 : (fun s => f (Function.update x i s)) = f ∘ (fun s => Function.update x i s) := rfl
    change deriv (fun s => f (Function.update x i s)) (x i) = _
    rw [h1]; exact hcomp.deriv
  have hh_cd : ∀ i l : Fin 3, ContDiff ℝ 1 (fun x => hess3D f x i l) := by
    intro i l
    have hgi_cd : ContDiff ℝ 2 (fun x => grad3D f x i) := by
      rw [hg_eq i]
      have hfd_cd : ContDiff ℝ 2 (fderiv ℝ f) := hf.fderiv_right (by simp)
      exact hfd_cd.clm_apply contDiff_const
    have hheq : (fun x => hess3D f x i l) = (fun x => fderiv ℝ (fun w => grad3D f w i) x (Pi.single l 1)) := by
      ext x
      have hfd : HasFDerivAt (fun w => grad3D f w i) (fderiv ℝ (fun w => grad3D f w i) x) (Function.update x l (x l)) := by
        rw [Function.update_eq_self]
        exact (hgi_cd.differentiable (by norm_num) x).hasFDerivAt
      have hup : HasDerivAt (fun s => Function.update x l s) (Pi.single l (1 : ℝ)) (x l) := by
        rw [hasDerivAt_pi]; intro j
        by_cases hj : j = l
        · subst hj; simpa [Function.update, Pi.single_eq_same] using hasDerivAt_id' (x j)
        · simpa [Function.update, hj, Pi.single_eq_of_ne hj] using hasDerivAt_const (x l) (x j)
      have hcomp := hfd.comp_hasDerivAt (x l) hup
      change deriv (fun s => grad3D f (Function.update x l s) i) (x l) = _
      exact hcomp.deriv
    rw [hheq]
    exact (hgi_cd.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hlip_each : ∀ i l : Fin 3, ∃ L : NNReal,
      LipschitzOnWith L (fun x => hess3D f x i l) (Metric.closedBall (0 : Fin 3 → ℝ) 1) := by
    intro i l
    exact (hh_cd i l).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  choose L_each hL_each using hlip_each
  let L : ℝ := ∑ i : Fin 3, ∑ l : Fin 3, (L_each i l : ℝ)
  refine ⟨L, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _, fun v hv i l => ?_⟩
  have h1 := (hL_each i l).dist_le_mul v hv 0 (Metric.mem_closedBall_self zero_le_one)
  rw [Real.dist_eq] at h1
  have hle : (L_each i l : ℝ) ≤ L := by
    have ha : (L_each i l : ℝ) ≤ ∑ l' : Fin 3, (L_each i l' : ℝ) :=
      Finset.single_le_sum (f := fun l' => (L_each i l' : ℝ)) (fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ l)
    have hb : (∑ l' : Fin 3, (L_each i l' : ℝ)) ≤ ∑ i' : Fin 3, ∑ l' : Fin 3, (L_each i' l' : ℝ) :=
      Finset.single_le_sum (f := fun i' => ∑ l' : Fin 3, (L_each i' l' : ℝ))
        (fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _) (Finset.mem_univ i)
    exact le_trans ha hb
  exact le_trans h1 (mul_le_mul_of_nonneg_right hle dist_nonneg)

/-- `solidZonal (2 * m) e3` (`m ≥ 1`) is `ContDiff ℝ ⊤` everywhere on `ℝ³`! -/
private lemma contDiff_solidZonal_even (m : ℕ) (hm : 1 ≤ m) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => solidZonal (2 * m) e3 x) := by
  obtain ⟨a, _, _, hrep⟩ := solidZonal_e3_cyl_coeffs m hm
  have hfn : (fun x : Fin 3 → ℝ => solidZonal (2 * m) e3 x) =
      (fun x => ∑ s ∈ Finset.range (m + 1), a s * (x 0 ^ 2 + x 1 ^ 2) ^ s * (x 2 ^ 2) ^ (m - s)) :=
    funext hrep
  rw [hfn]
  apply ContDiff.sum; intro s _
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => x 0) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => x 1) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ => x 2) := contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 2
  exact ((contDiff_const.mul (((h0.pow 2).add (h1.pow 2)).pow s)).mul ((h2.pow 2).pow (m - s)))

set_option maxHeartbeats 1200000 in
/-- **Family E (Generalized ABK Hyperbola, `2 * M` equilibria near `(r₀, ±z₀)`):**
    For fixed odd `M ≥ 3` and `0 < ε₀ ≤ 1`, there exists `R₂_min_abk ≥ 1` such that for ALL
    `R₂ ≥ R₂_min_abk`, letting `z₀ = √((M - 1) * R₂ / (M + 1))`, `targetHarmonic M (cParam M ε₀ R₂)`
    has `2 * M` pairwise distinct strictly nondegenerate critical points `p : Fin (2 * M) → ℝ³`
    off the `z`-axis (`0 < p k 0 ^ 2 + p k 1 ^ 2`) with `z₀ / 2 ≤ √(sqNorm3 (p k)) ≤ 2 * z₀`! -/
theorem family_abk_nondeg (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) :
    ∃ R₂_min_abk : ℝ, 1 ≤ R₂_min_abk ∧
      ∀ R₂ : ℝ, R₂_min_abk ≤ R₂ →
        let z₀ : ℝ := Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ))
        let H := targetHarmonic M (cParam M ε₀ R₂)
        ∃ p : Fin (2 * M) → Fin 3 → ℝ,
          Function.Injective p ∧
          (∀ idx, 0 < (p idx 0) ^ 2 + (p idx 1) ^ 2) ∧
          (∀ idx, z₀ / 2 ≤ Real.sqrt (sqNorm3 (p idx)) ∧ Real.sqrt (sqNorm3 (p idx)) ≤ 2 * z₀) ∧
          (∀ idx, ∀ i : Fin 3, grad3D H (p idx) i = 0) ∧
          (∀ idx, Matrix.det (hess3D H (p idx)) ≠ 0) := by
  let K : ℕ := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have h2K : 2 * K = M - 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMp1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMm2_pos : (0 : ℝ) < ((M - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Limiting ABK harmonic polynomial `H_ABK` and its `M` nondegenerate critical points `uPt`:
  let H_ABK : (Fin 3 → ℝ) → ℝ := fun u =>
    -(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2 + (1 / (M : ℝ)) * sectoralH M (u 0) (u 1) (u 2)
  let uPt : Fin M → Fin 3 → ℝ := fun k =>
    ![Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ)), Real.sin (2 * Real.pi * (k.val : ℝ) / (M : ℝ)), 0]
  obtain ⟨hu_inj, hu_grad, hu_hess⟩ := abk_limit_3d_nondeg M hM
  have hHABK_sm : IsSmoothC2 H_ABK := by
    have hsz2_eq : ∀ u : Fin 3 → ℝ, -(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2 = solidZonal 2 e3 u := by
      intro u
      obtain ⟨a, ha0, ha1, hrep⟩ := solidZonal_e3_cyl_coeffs 1 (le_refl 1)
      rw [hrep u, Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1]; norm_num; ring
    have hfn : H_ABK = fun u => solidZonal 2 e3 u + (1 / (M : ℝ)) * sectoralH M (u 0) (u 1) (u 2) := by
      ext u; dsimp only [H_ABK]; rw [hsz2_eq u]
    rw [hfn]
    exact isSmoothC2_add (isSmoothC2_solidZonal 2 e3) (isSmoothC2_const_mul _ (isSmoothC2_sectoralH M))
  have hu_norm : ∀ k : Fin M, 1 ≤ Real.sqrt (sqNorm3 (uPt k)) ∧ Real.sqrt (sqNorm3 (uPt k)) ≤ 1 := by
    intro k
    have hsq : sqNorm3 (uPt k) = 1 := by
      unfold sqNorm3; dsimp only [uPt]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linarith [Real.cos_sq_add_sin_sq (2 * Real.pi * (k.val : ℝ) / (M : ℝ))]
    rw [hsq, Real.sqrt_one]; exact ⟨le_rfl, le_rfl⟩
  -- Persist `uPt` with `ρ_cap = 1 / 6`!
  obtain ⟨δ_abk, hδ_pos, hpersist⟩ := smooth_persist_family hHABK_sm zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 1 / 6)
    hu_inj hu_norm hu_grad hu_hess
  -- Fixed polynomial `Q(v) := -solidZonal (M - 1) e3 v + ((M - 1)/(M + 1)) * solidZonal (M + 1) e3 v`
  -- and its two shifted order-3 Taylor remainders `R_tail s_z v` at `s_z ∈ {1, -1}`!
  let Q : (Fin 3 → ℝ) → ℝ := fun v =>
    (-1 : ℝ) * solidZonal (M - 1) e3 v + (((M - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * solidZonal (M + 1) e3 v
  have hQ_sm : IsSmoothC2 Q :=
    isSmoothC2_add (isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
      (isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
  have hQ_cd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    dsimp only [Q]
    rw [show M - 1 = 2 * K by omega, show M + 1 = 2 * (K + 1) by omega]
    exact (contDiff_const.mul (contDiff_solidZonal_even K hK)).add
      (contDiff_const.mul (contDiff_solidZonal_even (K + 1) (by omega)))
  let R_tail : ℝ → (Fin 3 → ℝ) → ℝ := fun sz v =>
    Q (![0, 0, sz] + v) - Q ![0, 0, sz] - ((M - 1 : ℕ) : ℝ) * (v 2 ^ 2 - (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2))
  -- For `sz ∈ {1, -1}`, `R_tail sz` has zero gradient and zero Hessian at `0` AND is `ContDiff ℝ ⊤`!
  have hRtail_props : ∀ sz : ℝ, sz = 1 ∨ sz = -1 →
      ∃ L : ℝ, 0 ≤ L ∧ ∀ v ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1,
        (∀ i l : Fin 3, |hess3D (R_tail sz) v i l| ≤ L * dist v 0) ∧
        (∀ i : Fin 3, |grad3D (R_tail sz) v i| ≤ 3 * L * (dist v 0) ^ 2) := by
    intro sz hsz
    have hsz_sq : sz ^ 2 = 1 := by rcases hsz with rfl | rfl <;> norm_num
    have hsz2 : ∀ v : Fin 3 → ℝ, v 2 ^ 2 - (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) = solidZonal 2 e3 v := by
      intro v
      obtain ⟨a, ha0, ha1, hrep⟩ := solidZonal_e3_cyl_coeffs 1 (le_refl 1)
      rw [hrep v, Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1]; norm_num; ring
    have hR_cd : ContDiff ℝ (⊤ : ℕ∞) (R_tail sz) := by
      have hfn : R_tail sz = fun v => Q (![0, 0, sz] + v) - Q ![0, 0, sz] -
          ((M - 1 : ℕ) : ℝ) * solidZonal 2 e3 v := by
        ext v; dsimp only [R_tail]; rw [hsz2 v]
      rw [hfn]
      exact ((hQ_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
        (contDiff_const.mul (contDiff_solidZonal_even 1 (le_refl 1)))
    have hR_sm : IsSmoothC2 (R_tail sz) := by
      have hfn : R_tail sz = fun v => Q (![0, 0, sz] + (1 : ℝ) • v) + (-Q ![0, 0, sz] + (-((M - 1 : ℕ) : ℝ)) * solidZonal 2 e3 v) := by
        ext v; dsimp only [R_tail]; rw [one_smul, hsz2 v]; ring
      rw [hfn]
      exact isSmoothC2_add (isSmoothC2_affine_shift hQ_sm ![0, 0, sz] 1).1
        (isSmoothC2_add (isSmoothC2_const _) (isSmoothC2_const_mul _ (isSmoothC2_solidZonal 2 e3)))
    -- Verify `grad3D (R_tail sz) 0 = 0` and `hess3D (R_tail sz) 0 = 0`!
    have hQ_g0 : ∀ i : Fin 3, grad3D Q ![0, 0, sz] i = 0 := by
      intro i
      have hd1 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv1 ![0, 0, sz] i).const_mul (-1 : ℝ)
      have hd2 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv1 ![0, 0, sz] i).const_mul (((M - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
      have hg : grad3D Q ![0, 0, sz] i =
          (-1 : ℝ) * grad3D (fun w => solidZonal (M - 1) e3 w) ![0, 0, sz] i +
          (((M - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * grad3D (fun w => solidZonal (M + 1) e3 w) ![0, 0, sz] i :=
        (hd1.fun_add hd2).deriv
      rw [hg, show solidZonal (M - 1) e3 = solidZonal (2 * K) e3 by rw [h2K],
          show solidZonal (M + 1) e3 = solidZonal (2 * (K + 1)) e3 by rw [show M + 1 = 2 * (K + 1) by omega],
          (solidZonal_e3_zaxis_grad_hess K hK sz).1 i,
          (solidZonal_e3_zaxis_grad_hess (K + 1) (by omega) sz).1 i]
      by_cases hi : i = 2
      · simp only [hi, ↓reduceIte]
        have hK_c : 2 * (K : ℝ) = ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h2K
        have hK1_c : 2 * ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by
          have : 2 * (K + 1) = M + 1 := by omega
          exact_mod_cast this
        have hsz_pow : sz ^ (2 * (K + 1) - 1) = sz ^ (2 * K - 1) * sz ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [hK_c, hK1_c, hsz_pow, hsz_sq]; field_simp [ne_of_gt hMp1_pos]; ring
      · simp [hi]
    have hQ_h0 : hess3D Q ![0, 0, sz] = ((M - 1 : ℕ) : ℝ) • Matrix.diagonal ![-1, -1, 2] := by
      have hQ_gall : ∀ x i, grad3D Q x i =
          (-1 : ℝ) * grad3D (fun w => solidZonal (M - 1) e3 w) x i +
          (((M - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) * grad3D (fun w => solidZonal (M + 1) e3 w) x i := fun x i =>
        (((isSmoothC2_solidZonal (M - 1) e3).hasDeriv1 x i).const_mul (-1 : ℝ) |>.fun_add
          (((isSmoothC2_solidZonal (M + 1) e3).hasDeriv1 x i).const_mul (((M - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)))).deriv
      ext i l
      change deriv (fun s => grad3D Q (Function.update ![0, 0, sz] l s) i) (![0, 0, sz] l) = _
      simp_rw [hQ_gall]
      have hd1 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv2 ![0, 0, sz] i l).const_mul (-1 : ℝ)
      have hd2 := ((isSmoothC2_solidZonal (M + 1) e3).hasDeriv2 ![0, 0, sz] i l).const_mul (((M - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ))
      rw [(hd1.fun_add hd2).deriv,
          show solidZonal (M - 1) e3 = solidZonal (2 * K) e3 by rw [h2K],
          show solidZonal (M + 1) e3 = solidZonal (2 * (K + 1)) e3 by rw [show M + 1 = 2 * (K + 1) by omega]]
      rw [congrFun (congrFun (solidZonal_e3_zaxis_grad_hess K hK sz).2 i) l,
          congrFun (congrFun (solidZonal_e3_zaxis_grad_hess (K + 1) (by omega) sz).2 i) l]
      have hsz_ev1 : sz ^ (2 * K - 2) = 1 := by
        have : 2 * K - 2 = 2 * (K - 1) := by omega
        rw [this, pow_mul, hsz_sq, one_pow]
      have hsz_ev2 : sz ^ (2 * (K + 1) - 2) = 1 := by
        have : 2 * (K + 1) - 2 = 2 * K := by omega
        rw [this, pow_mul, hsz_sq, one_pow]
      rw [hsz_ev1, hsz_ev2]
      have hK_c : 2 * (K : ℝ) = ((M - 1 : ℕ) : ℝ) := by exact_mod_cast h2K
      have hK1_c : 2 * ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) := by
        have : 2 * (K + 1) = M + 1 := by omega
        exact_mod_cast this
      have hKc2 : (K : ℝ) = ((M - 1 : ℕ) : ℝ) / 2 := by linarith
      have hK1c2 : ((K + 1 : ℕ) : ℝ) = ((M + 1 : ℕ) : ℝ) / 2 := by linarith
      have hMp1_eq : ((M + 1 : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ) = 2 := by
        rw [Nat.cast_sub (by omega : 1 ≤ M)]; push_cast; ring
      by_cases hil : i = l
      · subst hil
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply_eq]
        match i with
        | 0 =>
          simp only [Matrix.cons_val_zero]
          rw [hK_c, hK1_c, hKc2, hK1c2]; field_simp [ne_of_gt hMp1_pos]
          rw [show ((M + 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) + 2 by linarith [hMp1_eq]]; ring
        | 1 =>
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [hK_c, hK1_c, hKc2, hK1c2]; field_simp [ne_of_gt hMp1_pos]
          rw [show ((M + 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) + 2 by linarith [hMp1_eq]]; ring
        | 2 =>
          simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          rw [hK_c, hK1_c]; field_simp [ne_of_gt hMp1_pos]
          rw [show ((M + 1 : ℕ) : ℝ) = ((M - 1 : ℕ) : ℝ) + 2 by linarith [hMp1_eq]]; ring
      · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hil]
    have hQshift := isSmoothC2_affine_shift hQ_sm ![0, 0, sz] 1
    have hR_g_all : ∀ v i, grad3D (R_tail sz) v i =
        grad3D Q (![0, 0, sz] + v) i + (-((M - 1 : ℕ) : ℝ)) * grad3D (fun w => solidZonal 2 e3 w) v i := by
      intro v i
      have hfn : R_tail sz = fun w => Q (![0, 0, sz] + (1 : ℝ) • w) + (-Q ![0, 0, sz] + (-((M - 1 : ℕ) : ℝ)) * solidZonal 2 e3 w) := by
        ext w; dsimp only [R_tail]; rw [one_smul, hsz2 w]; ring
      rw [hfn]
      have hd1 := hQshift.1.hasDeriv1 v i
      have hd2 := ((isSmoothC2_solidZonal 2 e3).hasDeriv1 v i).const_mul (-((M - 1 : ℕ) : ℝ)) |>.const_add (-Q ![0, 0, sz])
      change deriv (fun s => _) (v i) = _
      rw [(hd1.fun_add hd2).deriv, hQshift.2.1 v i, one_mul, one_smul]
    have hR_g0 : ∀ i : Fin 3, grad3D (R_tail sz) 0 i = 0 := by
      intro i
      rw [hR_g_all 0 i, add_zero, hQ_g0 i]
      have h := (solidZonal_e3_zaxis_grad_hess 1 (le_refl 1) 0).1 i
      have h0v : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> simp
      rw [h0v] at h; rw [h]; split_ifs <;> simp
    have hR_h0 : ∀ i l : Fin 3, hess3D (R_tail sz) 0 i l = 0 := by
      intro i l
      change deriv (fun s => grad3D (R_tail sz) (Function.update (0 : Fin 3 → ℝ) l s) i) ((0 : Fin 3 → ℝ) l) = 0
      simp_rw [hR_g_all]
      have hd1 : HasDerivAt (fun s => grad3D Q (![0, 0, sz] + Function.update (0 : Fin 3 → ℝ) l s) i)
          (hess3D Q ![0, 0, sz] i l) ((0 : Fin 3 → ℝ) l) := by
        have h := hQshift.1.hasDeriv2 0 i l
        rw [hQshift.2.2 0 i l, one_pow, one_mul, smul_zero, add_zero] at h
        simp_rw [hQshift.2.1, one_mul, one_smul] at h
        exact h
      have hd2 := ((isSmoothC2_solidZonal 2 e3).hasDeriv2 0 i l).const_mul (-((M - 1 : ℕ) : ℝ))
      rw [(hd1.fun_add hd2).deriv, congrFun (congrFun hQ_h0 i) l]
      have hsz2_h0 : hess3D (fun w => solidZonal 2 e3 w) 0 = Matrix.diagonal ![-1, -1, 2] := by
        have h := (solidZonal_e3_zaxis_grad_hess 1 (le_refl 1) 0).2
        have h0v : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext j; fin_cases j <;> simp
        rw [h0v] at h; rw [h]; ext a b; by_cases hab : a = b
        · subst hab; match a with | 0 => simp; norm_num | 1 => simp; norm_num | 2 => simp; norm_num
        · simp [Matrix.diagonal_apply_ne _ hab]
      rw [congrFun (congrFun hsz2_h0 i) l]; simp [Matrix.smul_apply]
    exact taylor_order3_bounds hR_sm (hess3D_lip_of_contDiff hR_cd) hR_g0 hR_h0
  obtain ⟨L_pos, hLp_nn, hLp⟩ := hRtail_props 1 (Or.inl rfl)
  obtain ⟨L_neg, hLn_nn, hLn⟩ := hRtail_props (-1) (Or.inr rfl)
  let L_tail : ℝ := max L_pos L_neg + 1
  have hLtail_pos : 0 < L_tail := by dsimp only [L_tail]; linarith [le_max_left L_pos L_neg]
  -- Uniform `C²` bounds for lower-degree zonal harmonics `k < K - 1` on `closedBall 0 2`:
  have hBlow_ex : ∀ k : Fin (K - 1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ v ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2,
        (∀ i : Fin 3, |grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) v i| ≤ B) ∧
        (∀ i l : Fin 3, |hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) v i l| ≤ B) := fun k =>
    isSmoothC2_gh_bound (isSmoothC2_solidZonal _ e3) 2
  choose B_low hBlow_nn hBlow_bnd using hBlow_ex
  let C_low : ℝ := (∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩| * B_low k) + 1
  have hClow_pos : 0 < C_low := by
    have hnn : 0 ≤ ∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩| * B_low k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hBlow_nn k)
    dsimp only [C_low]; linarith
  -- Choose `Z_req` large enough so that `τ = ((M - 1) / (M * z₀))^(1 / (M - 2))` satisfies:
  -- 1. `τ ≤ 1 / 4` (so `2 * τ ≤ 1 / 2 ≤ 1`),
  -- 2. `12 * L_tail * τ / (M - 1) ≤ δ_abk / 2`,
  -- 3. `C_low / ((M - 1) * z₀) ≤ δ_abk / 2` and `C_low / ((M - 1) * z₀^2 * τ) ≤ δ_abk / 2`!
  -- Note `τ^(M - 2) = (M - 1) / (M * z₀) ≤ 1 / z₀`, and `1 / (z₀^2 * τ) = 1 / (z₀ * (z₀ * τ))`:
  -- since `M ≥ 3`, `τ = ((M - 1) / (M * z₀))^(1/(M - 2)) ≥ (M - 1) / (M * z₀)` (when `(M-1)/(M*z₀) ≤ 1`),
  -- so `z₀ * τ ≥ (M - 1) / M ≥ 2 / 3`, hence `1 / (z₀^2 * τ) ≤ 3 / (2 * z₀)`!!
  let τ_req : ℝ := min (1 / 4) (δ_abk * ((M - 1 : ℕ) : ℝ) / (24 * L_tail))
  have hτreq_pos : 0 < τ_req := lt_min (by norm_num) (by positivity)
  have hτreq_le1 : τ_req ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let Z_req : ℝ := max (max 4 (1 / τ_req ^ (M - 2))) (4 * C_low / (δ_abk * ((M - 1 : ℕ) : ℝ)) + 1)
  have hZreq_pos : 0 < Z_req := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  let R₂_min_abk : ℝ := max 1 (Z_req ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) + 1)
  refine ⟨R₂_min_abk, le_max_left _ _, fun R₂ hR₂ => ?_⟩
  dsimp only
  have hR₂_pos : 0 < R₂ := by linarith [le_max_left (1 : ℝ) (Z_req ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) + 1)]
  let z₀ : ℝ := Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ))
  have hz₀_sq : z₀ ^ 2 = ((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hz₀_ge_Zreq : Z_req ≤ z₀ := by
    have h1 : Z_req ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) ≤ R₂ := by
      have := le_trans (le_max_right 1 _) hR₂; linarith
    have h2 : Z_req ^ 2 ≤ ((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hMm1_pos] at h1; rw [le_div_iff₀ hMp1_pos]; linarith
    calc Z_req = Real.sqrt (Z_req ^ 2) := (Real.sqrt_sq (le_of_lt hZreq_pos)).symm
      _ ≤ Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ)) := Real.sqrt_le_sqrt h2
  have hz₀_ge4 : 4 ≤ z₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz₀_ge_Zreq
  have hz₀_pos : 0 < z₀ := by linarith
  -- Define `τ := ((M - 1) / (M * z₀)) ^ (1 / (M - 2 : ℝ))`, `r₀ := τ * z₀`, `lam := (M - 1) * z₀^(M - 1) * τ^2`!
  let base : ℝ := ((M - 1 : ℕ) : ℝ) / ((M : ℝ) * z₀)
  have hbase_pos : 0 < base := by positivity
  have hbase_le1 : base ≤ 1 := by
    dsimp only [base]; rw [div_le_one (by positivity)]
    have h1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    nlinarith
  let τ : ℝ := base ^ (1 / ((M - 2 : ℕ) : ℝ))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hbase_pos _
  have hτ_pow : τ ^ (M - 2) = base := by
    dsimp only [τ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos), one_div_mul_cancel (ne_of_gt hMm2_pos), Real.rpow_one]
  have hτ_le_req : τ ≤ τ_req := by
    have hpow_le : τ ^ (M - 2) ≤ τ_req ^ (M - 2) := by
      rw [hτ_pow]
      have h1 : 1 / τ_req ^ (M - 2) ≤ z₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz₀_ge_Zreq
      have h2 : 1 / z₀ ≤ τ_req ^ (M - 2) := by
        rw [div_le_iff₀ (pow_pos hτreq_pos _)] at h1
        rw [div_le_iff₀ hz₀_pos]; linarith
      have h3 : base ≤ 1 / z₀ := by
        dsimp only [base]; rw [div_le_div_iff₀ (by positivity) hz₀_pos]
        have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        nlinarith
      exact le_trans h3 h2
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt (le_of_lt hτreq_pos) (by omega : M - 2 ≠ 0)
    linarith
  have hτ_le_quarter : τ ≤ 1 / 4 := le_trans hτ_le_req (min_le_left _ _)
  have hτ_ge_base : base ≤ τ := by
    have h1 : base ^ (M - 2) ≤ base := by
      calc base ^ (M - 2) = base * base ^ (M - 2 - 1) := by rw [← pow_succ']; congr 1; omega
        _ ≤ base * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hbase_pos) hbase_le1) (le_of_lt hbase_pos)
        _ = base := mul_one _
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt (le_of_lt hτ_pos) (by omega : M - 2 ≠ 0)
    rw [hτ_pow] at this; linarith
  have hz₀τ_ge : (2 / 3 : ℝ) ≤ z₀ * τ := by
    have h1 : z₀ * base ≤ z₀ * τ := mul_le_mul_of_nonneg_left hτ_ge_base (le_of_lt hz₀_pos)
    have h2 : z₀ * base = ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by dsimp only [base]; field_simp [ne_of_gt hz₀_pos, ne_of_gt hM_pos]
    have h3 : (2 / 3 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hM_pos]
      have hMm1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
      have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      rw [hMm1]; linarith
    linarith
  let r₀ : ℝ := τ * z₀
  have hr₀_pos : 0 < r₀ := mul_pos hτ_pos hz₀_pos
  let lam : ℝ := ((M - 1 : ℕ) : ℝ) * z₀ ^ (M - 1) * τ ^ 2
  have hlam_pos : 0 < lam := by positivity
  have hr₀M_div_lam : r₀ ^ M / lam = 1 / (M : ℝ) := by
    have hpowM : r₀ ^ M = z₀ ^ M * (τ ^ 2 * τ ^ (M - 2)) := by
      dsimp only [r₀]; rw [mul_pow, ← pow_add, show 2 + (M - 2) = M by omega]; ring
    have hzM : z₀ ^ M = z₀ ^ (M - 1) * z₀ := by rw [← pow_succ]; congr 1; omega
    rw [hpowM, hτ_pow, hzM]; dsimp only [lam, base]
    field_simp [ne_of_gt hMm1_pos, ne_of_gt hM_pos, ne_of_gt hz₀_pos, ne_of_gt hτ_pos]
  let H := targetHarmonic M (cParam M ε₀ R₂)
  -- Construct `M` equilibria for a given sign `sz ∈ {1, -1}`!
  have hbranch : ∀ sz : ℝ, sz = 1 ∨ sz = -1 →
      ∃ p_s : Fin M → Fin 3 → ℝ,
        Function.Injective p_s ∧
        (∀ k, 0 < (p_s k 0) ^ 2 + (p_s k 1) ^ 2) ∧
        (∀ k, (if sz = 1 then 0 < p_s k 2 else p_s k 2 < 0)) ∧
        (∀ k, z₀ / 2 ≤ Real.sqrt (sqNorm3 (p_s k)) ∧ Real.sqrt (sqNorm3 (p_s k)) ≤ 2 * z₀) ∧
        (∀ k, ∀ i : Fin 3, grad3D H (p_s k) i = 0) ∧
        (∀ k, Matrix.det (hess3D H (p_s k)) ≠ 0) := by
    intro sz hsz
    let c₀ : ℝ := z₀ ^ (M - 1) * Q ![0, 0, sz]
    let E_abk : (Fin 3 → ℝ) → ℝ := fun u =>
      (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2)) * R_tail sz (τ • u) +
      (1 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u))
    have hrescaled_eq : ∀ u : Fin 3 → ℝ,
        (H (![0, 0, sz * z₀] + r₀ • u) - c₀) / lam = H_ABK u + E_abk u := by
      intro u
      have hx_eq : ![0, 0, sz * z₀] + r₀ • u = z₀ • (![0, 0, sz] + τ • u) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        match i with
        | 0 => simp [r₀]; ring
        | 1 => simp [r₀]; ring
        | 2 => simp [r₀]; ring
      have hH_sp := targetHarmonic_split M hM hodd ε₀ R₂ (![0, 0, sz * z₀] + r₀ • u)
      dsimp only [H]; rw [hH_sp]
      have hsec_eq : sectoralH M ((![0, 0, sz * z₀] + r₀ • u) 0) ((![0, 0, sz * z₀] + r₀ • u) 1)
          ((![0, 0, sz * z₀] + r₀ • u) 2) = r₀ ^ M * sectoralH M (u 0) (u 1) (u 2) := by
        have h1 : (![0, 0, sz * z₀] + r₀ • u) 0 = (r₀ • u) 0 := by simp
        have h2 : (![0, 0, sz * z₀] + r₀ • u) 1 = (r₀ • u) 1 := by simp
        rw [h1, h2]
        have h3 := sectoralH_homog' M r₀ u
        simpa [sectoralH] using h3
      have hQ_eq : (-1 : ℝ) * solidZonal (M - 1) e3 (![0, 0, sz * z₀] + r₀ • u) +
          (1 / R₂) * solidZonal (M + 1) e3 (![0, 0, sz * z₀] + r₀ • u) =
          z₀ ^ (M - 1) * Q (![0, 0, sz] + τ • u) := by
        rw [hx_eq, solidZonal_homog_x, solidZonal_homog_x]
        have hpow : z₀ ^ (M + 1) = z₀ ^ (M - 1) * z₀ ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [hpow, hz₀_sq]; dsimp only [Q]; field_simp [ne_of_gt hR₂_pos, ne_of_gt hMp1_pos]
      have hQ_decomp : Q (![0, 0, sz] + τ • u) = Q ![0, 0, sz] +
          ((M - 1 : ℕ) : ℝ) * τ ^ 2 * (u 2 ^ 2 - (1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2)) + R_tail sz (τ • u) := by
        dsimp only [R_tail]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hlow_eq : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz * z₀] + r₀ • u)) =
          ∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u) := by
        apply Finset.sum_congr rfl; intro k _
        rw [hx_eq, solidZonal_homog_x]; ring
      rw [hsec_eq, hlow_eq]
      have hcomb : (-1 : ℝ) * solidZonal (M - 1) e3 (![0, 0, sz * z₀] + r₀ • u) +
          (1 / R₂) * solidZonal (M + 1) e3 (![0, 0, sz * z₀] + r₀ • u) - c₀ =
          lam * (-(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2) + z₀ ^ (M - 1) * R_tail sz (τ • u) := by
        rw [hQ_eq, hQ_decomp]; dsimp only [c₀, lam]; ring
      have hdiv_rt : z₀ ^ (M - 1) * R_tail sz (τ • u) / lam = (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2)) * R_tail sz (τ • u) := by
        dsimp only [lam]; field_simp [ne_of_gt hMm1_pos, ne_of_gt hz₀_pos, ne_of_gt hτ_pos]
      dsimp only [H_ABK, E_abk]
      calc ((∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u)) +
            (-1 : ℝ) * solidZonal (M - 1) e3 (![0, 0, sz * z₀] + r₀ • u) +
            r₀ ^ M * sectoralH M (u 0) (u 1) (u 2) +
            (1 / R₂) * solidZonal (M + 1) e3 (![0, 0, sz * z₀] + r₀ • u) - c₀) / lam
          = (((-1 : ℝ) * solidZonal (M - 1) e3 (![0, 0, sz * z₀] + r₀ • u) +
              (1 / R₂) * solidZonal (M + 1) e3 (![0, 0, sz * z₀] + r₀ • u) - c₀) +
              r₀ ^ M * sectoralH M (u 0) (u 1) (u 2) +
              (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
                z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u))) / lam := by ring
        _ = (lam * (-(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2) + z₀ ^ (M - 1) * R_tail sz (τ • u)) / lam +
            (r₀ ^ M / lam) * sectoralH M (u 0) (u 1) (u 2) +
            (1 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u)) := by
            rw [hcomb]; ring
        _ = -(1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + u 2 ^ 2 + 1 / (M : ℝ) * sectoralH M (u 0) (u 1) (u 2) +
            (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2) * R_tail sz (τ • u) +
              1 / lam * ∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
                z₀ ^ (2 * (k.val + 1)) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u)) := by
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hlam_pos), hdiv_rt, hr₀M_div_lam]; ring
    -- `IsSmoothC2` for `E_abk` via `isSmoothC2_affine_shift`:
    have hRtail_sm : IsSmoothC2 (R_tail sz) := by
      have hsz2 : ∀ v : Fin 3 → ℝ, v 2 ^ 2 - (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) = solidZonal 2 e3 v := by
        intro v; obtain ⟨a, ha0, ha1, hrep⟩ := solidZonal_e3_cyl_coeffs 1 (le_refl 1)
        rw [hrep v, Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1]; norm_num; ring
      have hfn : R_tail sz = fun v => Q (![0, 0, sz] + (1 : ℝ) • v) + (-Q ![0, 0, sz] + (-((M - 1 : ℕ) : ℝ)) * solidZonal 2 e3 v) := by
        ext v; dsimp only [R_tail]; rw [one_smul, hsz2 v]; ring
      rw [hfn]
      exact isSmoothC2_add (isSmoothC2_affine_shift hQ_sm ![0, 0, sz] 1).1
        (isSmoothC2_add (isSmoothC2_const _) (isSmoothC2_const_mul _ (isSmoothC2_solidZonal 2 e3)))
    have hRtau := isSmoothC2_affine_shift hRtail_sm 0 τ
    have hlow_tau : ∀ k : Fin (K - 1), IsSmoothC2 (fun u => solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u)) ∧
        (∀ u i, grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • w)) u i =
          τ * grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i) ∧
        (∀ u i l, hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • w)) u i l =
          τ ^ 2 * hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i l) := fun k =>
      isSmoothC2_affine_shift (isSmoothC2_solidZonal _ e3) ![0, 0, sz] τ
    have hE_sm : IsSmoothC2 E_abk := by
      have hfn : E_abk = fun u =>
          (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2)) * R_tail sz (0 + τ • u) +
          (1 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • u)) := by
        ext u; simp [E_abk]
      rw [hfn]
      exact isSmoothC2_add (isSmoothC2_const_mul _ hRtau.1)
        (isSmoothC2_const_mul _ (isSmoothC2_sum _ _ fun k _ => isSmoothC2_const_mul _ (hlow_tau k).1))
    -- Bound `grad3D E_abk` and `hess3D E_abk` by `δ_abk` on `closedBall 0 (2 * 1)`!
    have hE_g_eq : ∀ u i, grad3D E_abk u i =
        (1 / (((M - 1 : ℕ) : ℝ) * τ)) * grad3D (R_tail sz) (τ • u) i +
        (τ / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          z₀ ^ (2 * (k.val + 1))) * grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i) := by
      intro u i
      have hfn : E_abk = fun w =>
          (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2)) * R_tail sz (0 + τ • w) +
          (1 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • w)) := by
        ext w; simp [E_abk]
      rw [hfn]
      have hd1 := (hRtau.1.hasDeriv1 u i).const_mul (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2))
      have hd2 := (HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
        ((hlow_tau k).1.hasDeriv1 u i).const_mul
          (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) * z₀ ^ (2 * (k.val + 1))))).const_mul (1 / lam)
      change deriv (fun s => _) (u i) = _
      rw [(hd1.fun_add hd2).deriv, hRtau.2.1 u i, zero_add]
      have hsum : (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          z₀ ^ (2 * (k.val + 1))) * grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • w)) u i) =
          τ * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [(hlow_tau k).2.1 u i]; ring
      rw [hsum]; field_simp [ne_of_gt hMm1_pos, ne_of_gt hτ_pos, ne_of_gt hlam_pos]
    have hE_h_eq : ∀ u i l, hess3D E_abk u i l =
        (1 / ((M - 1 : ℕ) : ℝ)) * hess3D (R_tail sz) (τ • u) i l +
        (τ ^ 2 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          z₀ ^ (2 * (k.val + 1))) * hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i l) := by
      intro u i l
      have hfn : E_abk = fun w =>
          (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2)) * R_tail sz (0 + τ • w) +
          (1 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • w)) := by
        ext w; simp [E_abk]
      have hgall : ∀ w, grad3D E_abk w i =
          (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2)) * grad3D (fun y => R_tail sz (0 + τ • y)) w i +
          (1 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * grad3D (fun y => solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • y)) w i) := by
        intro w; rw [hfn]
        have hd1 := (hRtau.1.hasDeriv1 w i).const_mul (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2))
        have hd2 := (HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
          ((hlow_tau k).1.hasDeriv1 w i).const_mul
            (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) * z₀ ^ (2 * (k.val + 1))))).const_mul (1 / lam)
        exact (hd1.fun_add hd2).deriv
      change deriv (fun s => grad3D E_abk (Function.update u l s) i) (u l) = _
      simp_rw [hgall]
      have hd1 := (hRtau.1.hasDeriv2 u i l).const_mul (1 / (((M - 1 : ℕ) : ℝ) * τ ^ 2))
      have hd2 := (HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
        ((hlow_tau k).1.hasDeriv2 u i l).const_mul
          (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) * z₀ ^ (2 * (k.val + 1))))).const_mul (1 / lam)
      rw [(hd1.fun_add hd2).deriv, hRtau.2.2 u i l, zero_add]
      have hsum : (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
          z₀ ^ (2 * (k.val + 1))) * hess3D (fun y => solidZonal (2 * (k.val + 1)) e3 (![0, 0, sz] + τ • y)) u i l) =
          τ ^ 2 * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i l) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; rw [(hlow_tau k).2.2 u i l]; ring
      rw [hsum]; field_simp [ne_of_gt hMm1_pos, ne_of_gt hτ_pos, ne_of_gt hlam_pos]
    have hE_bnd : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * 1),
        (∀ i : Fin 3, |grad3D E_abk u i| ≤ δ_abk) ∧ (∀ i l : Fin 3, |hess3D E_abk u i l| ≤ δ_abk) := by
      intro u hu
      have hu2 : dist u 0 ≤ 2 := by simpa using Metric.mem_closedBall.mp hu
      have htau_dist : dist (τ • u) 0 ≤ 2 * τ := by
        rw [dist_pi_le_iff (by positivity)]
        intro j; rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hτ_pos]
        have hj : |u j| ≤ 2 := le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist u 0 j) hu2
        nlinarith
      have htau_mem1 : τ • u ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
        rw [Metric.mem_closedBall]; linarith [hτ_le_quarter]
      have hshift_mem2 : ![0, 0, sz] + τ • u ∈ Metric.closedBall (0 : Fin 3 → ℝ) 2 := by
        rw [Metric.mem_closedBall, dist_pi_le_iff (by norm_num)]
        intro j; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Real.dist_eq, sub_zero]
        have hsz_abs : |![0, 0, sz] j| ≤ 1 := by
          rcases hsz with rfl | rfl <;> fin_cases j <;> simp
        have hj : |τ * u j| ≤ 2 * τ := by
          rw [abs_mul, abs_of_pos hτ_pos]
          have h1 : |u j| ≤ 2 := le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist u 0 j) hu2
          nlinarith
        calc |![0, 0, sz] j + τ * u j| ≤ |![0, 0, sz] j| + |τ * u j| := abs_add_le _ _
          _ ≤ 1 + 2 * τ := add_le_add hsz_abs hj
          _ ≤ 2 := by linarith [hτ_le_quarter]
      have hL_bnd : (∀ i l : Fin 3, |hess3D (R_tail sz) (τ • u) i l| ≤ L_tail * (2 * τ)) ∧
          (∀ i : Fin 3, |grad3D (R_tail sz) (τ • u) i| ≤ 3 * L_tail * (2 * τ) ^ 2) := by
        have hL_le : (if sz = 1 then L_pos else L_neg) ≤ L_tail := by
          dsimp only [L_tail]; split_ifs
          · linarith [le_max_left L_pos L_neg]
          · linarith [le_max_right L_pos L_neg]
        rcases hsz with rfl | rfl
        · refine ⟨fun i l => le_trans ((hLp (τ • u) htau_mem1).1 i l)
            (mul_le_mul (by dsimp only [L_tail]; linarith [le_max_left L_pos L_neg]) htau_dist dist_nonneg (le_of_lt hLtail_pos)),
            fun i => le_trans ((hLp (τ • u) htau_mem1).2 i)
            (mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp only [L_tail]; linarith [le_max_left L_pos L_neg]) (by norm_num))
              (pow_le_pow_left₀ dist_nonneg htau_dist 2) (sq_nonneg _) (by positivity))⟩
        · refine ⟨fun i l => le_trans ((hLn (τ • u) htau_mem1).1 i l)
            (mul_le_mul (by dsimp only [L_tail]; linarith [le_max_right L_pos L_neg]) htau_dist dist_nonneg (le_of_lt hLtail_pos)),
            fun i => le_trans ((hLn (τ • u) htau_mem1).2 i)
            (mul_le_mul (mul_le_mul_of_nonneg_left (by dsimp only [L_tail]; linarith [le_max_right L_pos L_neg]) (by norm_num))
              (pow_le_pow_left₀ dist_nonneg htau_dist 2) (sq_nonneg _) (by positivity))⟩
      -- Bounds on the two halves: `12 * L_tail * τ / (M - 1) ≤ δ_abk / 2` and `2 * C_low / ((M - 1) * z₀) ≤ δ_abk / 2`!
      have h1_half : 12 * L_tail * τ / ((M - 1 : ℕ) : ℝ) ≤ δ_abk / 2 := by
        have h1 : τ ≤ δ_abk * ((M - 1 : ℕ) : ℝ) / (24 * L_tail) := le_trans hτ_le_req (min_le_right _ _)
        rw [le_div_iff₀ (by positivity : 0 < 24 * L_tail)] at h1
        rw [div_le_div_iff₀ hMm1_pos (by norm_num)]; linarith
      have h2_half : 2 * C_low / (((M - 1 : ℕ) : ℝ) * z₀) ≤ δ_abk / 2 := by
        have h1 : 4 * C_low / (δ_abk * ((M - 1 : ℕ) : ℝ)) ≤ z₀ := by
          have := le_trans (le_max_right _ _) hz₀_ge_Zreq; linarith
        rw [div_le_iff₀ (by positivity)] at h1
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hsum_low : ∀ f_k : Fin (K - 1) → ℝ, (∀ k, |f_k k| ≤ B_low k) →
          |∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
            z₀ ^ (2 * (k.val + 1))) * f_k k| ≤ C_low * z₀ ^ (M - 3) := by
        intro f_k hfk
        calc |∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              z₀ ^ (2 * (k.val + 1))) * f_k k|
            ≤ ∑ k : Fin (K - 1), |(chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              z₀ ^ (2 * (k.val + 1))) * f_k k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (K - 1), (|chebCoeff K ⟨k.val, by omega⟩| * B_low k) * z₀ ^ (M - 3) := by
              apply Finset.sum_le_sum; intro k _
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos hε₀ _), abs_of_pos (pow_pos hz₀_pos _)]
              have hε1 : ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hε₀) hε₀_le1
              have hz_le : z₀ ^ (2 * (k.val + 1)) ≤ z₀ ^ (M - 3) :=
                pow_le_pow_right₀ (by linarith) (by have := k.isLt; omega)
              have h1 : |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤
                  |chebCoeff K ⟨k.val, by omega⟩| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
              have h2 := mul_le_mul h1 hz_le (by positivity) (by positivity)
              have h3 := mul_le_mul h2 (hfk k) (abs_nonneg _) (by positivity)
              linarith
          _ ≤ C_low * z₀ ^ (M - 3) := by
              rw [← Finset.sum_mul]; dsimp only [C_low]
              have hnn : 0 ≤ z₀ ^ (M - 3) := by positivity
              nlinarith
      have hz_ratio : z₀ ^ (M - 3) / z₀ ^ (M - 1) = 1 / z₀ ^ 2 := by
        have hpow : z₀ ^ (M - 1) = z₀ ^ (M - 3) * z₀ ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp [ne_of_gt hz₀_pos]
      refine ⟨fun i => ?_, fun i l => ?_⟩
      · rw [hE_g_eq u i]
        have ha : |(1 / (((M - 1 : ℕ) : ℝ) * τ)) * grad3D (R_tail sz) (τ • u) i| ≤ δ_abk / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (((M - 1 : ℕ) : ℝ) * τ))]
          calc (1 / (((M - 1 : ℕ) : ℝ) * τ)) * |grad3D (R_tail sz) (τ • u) i|
              ≤ (1 / (((M - 1 : ℕ) : ℝ) * τ)) * (3 * L_tail * (2 * τ) ^ 2) :=
                mul_le_mul_of_nonneg_left (hL_bnd.2 i) (by positivity)
            _ = 12 * L_tail * τ / ((M - 1 : ℕ) : ℝ) := by field_simp [ne_of_gt hMm1_pos, ne_of_gt hτ_pos]; ring
            _ ≤ δ_abk / 2 := h1_half
        have hb : |(τ / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              z₀ ^ (2 * (k.val + 1))) * grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i)| ≤
            δ_abk / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < τ / lam)]
          calc (τ / lam) * |∑ k : Fin (K - 1), _|
              ≤ (τ / lam) * (C_low * z₀ ^ (M - 3)) :=
                mul_le_mul_of_nonneg_left (hsum_low _ (fun k => (hBlow_bnd k _ hshift_mem2).1 i)) (by positivity)
            _ = C_low / (((M - 1 : ℕ) : ℝ) * z₀ * (z₀ * τ)) := by
                dsimp only [lam]
                have hpow : z₀ ^ (M - 1) = z₀ ^ (M - 3) * z₀ ^ 2 := by rw [← pow_add]; congr 1; omega
                rw [hpow]; field_simp [ne_of_gt hMm1_pos, ne_of_gt hz₀_pos, ne_of_gt hτ_pos]
            _ ≤ 2 * C_low / (((M - 1 : ℕ) : ℝ) * z₀) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hnn : 0 ≤ C_low * (((M - 1 : ℕ) : ℝ) * z₀) := by positivity
                nlinarith [hz₀τ_ge]
            _ ≤ δ_abk / 2 := h2_half
        exact le_trans (abs_add_le _ _) (by linarith)
      · rw [hE_h_eq u i l]
        have ha : |(1 / ((M - 1 : ℕ) : ℝ)) * hess3D (R_tail sz) (τ • u) i l| ≤ δ_abk / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / ((M - 1 : ℕ) : ℝ))]
          calc (1 / ((M - 1 : ℕ) : ℝ)) * |hess3D (R_tail sz) (τ • u) i l|
              ≤ (1 / ((M - 1 : ℕ) : ℝ)) * (L_tail * (2 * τ)) :=
                mul_le_mul_of_nonneg_left (hL_bnd.1 i l) (by positivity)
            _ ≤ 12 * L_tail * τ / ((M - 1 : ℕ) : ℝ) := by
                rw [one_div_mul_eq_div, div_le_div_iff₀ hMm1_pos hMm1_pos]
                have hnn : 0 ≤ L_tail * τ * ((M - 1 : ℕ) : ℝ) := by positivity
                linarith
            _ ≤ δ_abk / 2 := h1_half
        have hb : |(τ ^ 2 / lam) * (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
              z₀ ^ (2 * (k.val + 1))) * hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) (![0, 0, sz] + τ • u) i l)| ≤
            δ_abk / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < τ ^ 2 / lam)]
          calc (τ ^ 2 / lam) * |∑ k : Fin (K - 1), _|
              ≤ (τ ^ 2 / lam) * (C_low * z₀ ^ (M - 3)) :=
                mul_le_mul_of_nonneg_left (hsum_low _ (fun k => (hBlow_bnd k _ hshift_mem2).2 i l)) (by positivity)
            _ = C_low / (((M - 1 : ℕ) : ℝ) * z₀ ^ 2) := by
                dsimp only [lam]
                have hpow : z₀ ^ (M - 1) = z₀ ^ (M - 3) * z₀ ^ 2 := by rw [← pow_add]; congr 1; omega
                rw [hpow]; field_simp [ne_of_gt hMm1_pos, ne_of_gt hz₀_pos, ne_of_gt hτ_pos]
            _ ≤ 2 * C_low / (((M - 1 : ℕ) : ℝ) * z₀) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hz12 : z₀ ≤ 2 * z₀ ^ 2 := by nlinarith only [hz₀_ge4]
                have hmul := mul_le_mul_of_nonneg_left hz12 (by positivity : 0 ≤ C_low * ((M - 1 : ℕ) : ℝ))
                linarith
            _ ≤ δ_abk / 2 := h2_half
        exact le_trans (abs_add_le _ _) (by linarith)
    -- Apply `hpersist` to `E_abk` and transfer back via `nondeg_of_affine_rescaled`!
    obtain ⟨u_s, hu_inj', hu_cap, _, hu_grad', hu_hess'⟩ := hpersist E_abk hE_sm hE_bnd
    let p_s : Fin M → Fin 3 → ℝ := fun k => ![0, 0, sz * z₀] + r₀ • u_s k
    refine ⟨p_s, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      apply hu_inj'
      ext i
      have hi := congrFun hab i
      dsimp only [p_s] at hi; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_left_cancel₀ (ne_of_gt hr₀_pos) (by linarith)
    · intro k
      have hdist := hu_cap k
      have h0 : |u_s k 0 - uPt k 0| ≤ 1 / 6 := le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist (u_s k) (uPt k) 0) hdist
      have h1 : |u_s k 1 - uPt k 1| ≤ 1 / 6 := le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist (u_s k) (uPt k) 1) hdist
      have hu_rad : 1 / 4 ≤ (u_s k 0) ^ 2 + (u_s k 1) ^ 2 := by
        set c := Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ))
        set s := Real.sin (2 * Real.pi * (k.val : ℝ) / (M : ℝ))
        have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
        have hpt0 : uPt k 0 = c := rfl
        have hpt1 : uPt k 1 = s := rfl
        rw [hpt0] at h0; rw [hpt1] at h1
        have hcd_abs : |c * (u_s k 0 - c)| ≤ 1 / 6 := by
          rw [abs_mul]
          calc |c| * |u_s k 0 - c|
              ≤ 1 * (1 / 6) := mul_le_mul (Real.abs_cos_le_one _) h0 (abs_nonneg _) zero_le_one
            _ = 1 / 6 := one_mul _
        have hsd_abs : |s * (u_s k 1 - s)| ≤ 1 / 6 := by
          rw [abs_mul]
          calc |s| * |u_s k 1 - s|
              ≤ 1 * (1 / 6) := mul_le_mul (Real.abs_sin_le_one _) h1 (abs_nonneg _) zero_le_one
            _ = 1 / 6 := one_mul _
        have hcd := (abs_le.mp hcd_abs).1
        have hsd := (abs_le.mp hsd_abs).1
        have hid : (u_s k 0) ^ 2 + (u_s k 1) ^ 2 =
            (c ^ 2 + s ^ 2) + 2 * (c * (u_s k 0 - c)) + 2 * (s * (u_s k 1 - s)) +
            (u_s k 0 - c) ^ 2 + (u_s k 1 - s) ^ 2 := by ring
        linarith only [hid, hcs, hcd, hsd, sq_nonneg (u_s k 0 - c), sq_nonneg (u_s k 1 - s)]
      have hpx0 : p_s k 0 = r₀ * u_s k 0 := by
        dsimp only [p_s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, zero_add]
      have hpx1 : p_s k 1 = r₀ * u_s k 1 := by
        dsimp only [p_s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      rw [hpx0, hpx1]
      have hsq_eq : (r₀ * u_s k 0) ^ 2 + (r₀ * u_s k 1) ^ 2 = r₀ ^ 2 * ((u_s k 0) ^ 2 + (u_s k 1) ^ 2) := by ring
      rw [hsq_eq]; exact mul_pos (sq_pos_of_pos hr₀_pos) (by linarith)
    · intro k
      have h2 : |u_s k 2| ≤ 1 / 6 := by
        have h := dist_le_pi_dist (u_s k) (uPt k) 2
        have hpt2 : uPt k 2 = 0 := rfl
        rw [Real.dist_eq, hpt2, sub_zero] at h
        exact le_trans h (hu_cap k)
      have hp2 : p_s k 2 = sz * z₀ + r₀ * u_s k 2 := by
        dsimp only [p_s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hr₀_le : r₀ ≤ z₀ / 4 := by dsimp only [r₀]; nlinarith only [hz₀_pos, hτ_le_quarter]
      have hru2_abs : |r₀ * u_s k 2| ≤ z₀ / 24 := by
        rw [abs_mul, abs_of_pos hr₀_pos]
        calc r₀ * |u_s k 2| ≤ (z₀ / 4) * (1 / 6) := mul_le_mul hr₀_le h2 (abs_nonneg _) (by positivity)
          _ = z₀ / 24 := by ring
      have hru2 := abs_le.mp hru2_abs
      rcases hsz with rfl | rfl
      · simp only [↓reduceIte, hp2, one_mul]; linarith only [hz₀_pos, hru2.1]
      · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, hp2]; linarith only [hz₀_pos, hru2.2]
    · intro k
      have hdist := hu_cap k
      have h2 : |u_s k 2| ≤ 1 / 6 := by
        have h := dist_le_pi_dist (u_s k) (uPt k) 2
        have hpt2 : uPt k 2 = 0 := rfl
        rw [Real.dist_eq, hpt2, sub_zero] at h; exact le_trans h hdist
      have h0 : |u_s k 0| ≤ 7 / 6 := by
        have h := dist_le_pi_dist (u_s k) (uPt k) 0
        rw [Real.dist_eq] at h
        have hc : |uPt k 0| ≤ 1 := Real.abs_cos_le_one _
        have := abs_sub_abs_le_abs_sub (u_s k 0) (uPt k 0); linarith
      have h1 : |u_s k 1| ≤ 7 / 6 := by
        have h := dist_le_pi_dist (u_s k) (uPt k) 1
        rw [Real.dist_eq] at h
        have hs : |uPt k 1| ≤ 1 := Real.abs_sin_le_one _
        have := abs_sub_abs_le_abs_sub (u_s k 1) (uPt k 1); linarith
      have hr₀_le : r₀ ≤ z₀ / 4 := by dsimp only [r₀]; nlinarith only [hz₀_pos, hτ_le_quarter]
      have hru0_abs : |r₀ * u_s k 0| ≤ z₀ / 2 := by
        rw [abs_mul, abs_of_pos hr₀_pos]
        calc r₀ * |u_s k 0| ≤ (z₀ / 4) * (7 / 6) := mul_le_mul hr₀_le h0 (abs_nonneg _) (by positivity)
          _ ≤ z₀ / 2 := by linarith only [hz₀_pos]
      have hru1_abs : |r₀ * u_s k 1| ≤ z₀ / 2 := by
        rw [abs_mul, abs_of_pos hr₀_pos]
        calc r₀ * |u_s k 1| ≤ (z₀ / 4) * (7 / 6) := mul_le_mul hr₀_le h1 (abs_nonneg _) (by positivity)
          _ ≤ z₀ / 2 := by linarith only [hz₀_pos]
      have hru2_abs : |r₀ * u_s k 2| ≤ z₀ / 24 := by
        rw [abs_mul, abs_of_pos hr₀_pos]
        calc r₀ * |u_s k 2| ≤ (z₀ / 4) * (1 / 6) := mul_le_mul hr₀_le h2 (abs_nonneg _) (by positivity)
          _ = z₀ / 24 := by ring
      have hru2 := abs_le.mp hru2_abs
      have hp0 : p_s k 0 = r₀ * u_s k 0 := by
        dsimp only [p_s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, zero_add]
      have hp1 : p_s k 1 = r₀ * u_s k 1 := by
        dsimp only [p_s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, zero_add]
      have hp2 : p_s k 2 = sz * z₀ + r₀ * u_s k 2 := by
        dsimp only [p_s]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hlo_sq : (z₀ / 2) ^ 2 ≤ sqNorm3 (p_s k) := by
        unfold sqNorm3; rw [hp0, hp1, hp2]
        have hz_lo : (z₀ / 2) ^ 2 ≤ (sz * z₀ + r₀ * u_s k 2) ^ 2 := by
          rcases hsz with rfl | rfl
          · exact pow_le_pow_left₀ (by linarith only [hz₀_pos]) (by linarith only [hz₀_pos, hru2.1]) 2
          · rw [← neg_sq (-1 * z₀ + r₀ * u_s k 2)]
            exact pow_le_pow_left₀ (by linarith only [hz₀_pos]) (by linarith only [hz₀_pos, hru2.2]) 2
        linarith only [hz_lo, sq_nonneg (r₀ * u_s k 0), sq_nonneg (r₀ * u_s k 1)]
      have hhi_sq : sqNorm3 (p_s k) ≤ (2 * z₀) ^ 2 := by
        unfold sqNorm3; rw [hp0, hp1, hp2]
        have ha : (r₀ * u_s k 0) ^ 2 ≤ (z₀ / 2) ^ 2 := by
          rw [← sq_abs (r₀ * u_s k 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hru0_abs 2
        have hb : (r₀ * u_s k 1) ^ 2 ≤ (z₀ / 2) ^ 2 := by
          rw [← sq_abs (r₀ * u_s k 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hru1_abs 2
        have hc : (sz * z₀ + r₀ * u_s k 2) ^ 2 ≤ (3 * z₀ / 2) ^ 2 := by
          rcases hsz with rfl | rfl
          · exact pow_le_pow_left₀ (by linarith only [hz₀_pos, hru2.1]) (by linarith only [hz₀_pos, hru2.2]) 2
          · rw [← neg_sq (-1 * z₀ + r₀ * u_s k 2)]
            exact pow_le_pow_left₀ (by linarith only [hz₀_pos, hru2.2]) (by linarith only [hz₀_pos, hru2.1]) 2
        have hsum_sq : (z₀ / 2) ^ 2 + (z₀ / 2) ^ 2 + (3 * z₀ / 2) ^ 2 ≤ (2 * z₀) ^ 2 := by
          have hid : (2 * z₀) ^ 2 - ((z₀ / 2) ^ 2 + (z₀ / 2) ^ 2 + (3 * z₀ / 2) ^ 2) = 5 / 4 * z₀ ^ 2 := by ring
          linarith only [hid, sq_nonneg z₀]
        linarith only [ha, hb, hc, hsum_sq]
      constructor
      · calc z₀ / 2 = Real.sqrt ((z₀ / 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (sqNorm3 (p_s k)) := Real.sqrt_le_sqrt hlo_sq
      · calc Real.sqrt (sqNorm3 (p_s k)) ≤ Real.sqrt ((2 * z₀) ^ 2) := Real.sqrt_le_sqrt hhi_sq
          _ = 2 * z₀ := Real.sqrt_sq (by positivity)
    · intro k i
      have hres := nondeg_of_affine_rescaled (isSmoothC2_targetHarmonic M (cParam M ε₀ R₂))
        (x₀ := ![0, 0, sz * z₀]) (u₀ := u_s k) (r := r₀) (c₀ := c₀) (lam := lam)
        (ne_of_gt hr₀_pos) (ne_of_gt hlam_pos)
        (by rw [funext hrescaled_eq]; exact hu_grad' k)
        (by rw [funext hrescaled_eq]; exact hu_hess' k)
      exact hres.1 i
    · intro k
      have hres := nondeg_of_affine_rescaled (isSmoothC2_targetHarmonic M (cParam M ε₀ R₂))
        (x₀ := ![0, 0, sz * z₀]) (u₀ := u_s k) (r := r₀) (c₀ := c₀) (lam := lam)
        (ne_of_gt hr₀_pos) (ne_of_gt hlam_pos)
        (by rw [funext hrescaled_eq]; exact hu_grad' k)
        (by rw [funext hrescaled_eq]; exact hu_hess' k)
      exact hres.2
  -- Combine upper branch (`sz = 1`) and lower branch (`sz = -1`) into `Fin (2 * M)`!
  obtain ⟨p_pos, hp_pos_inj, hp_pos_r, hp_pos_z, hp_pos_norm, hp_pos_g, hp_pos_h⟩ := hbranch 1 (Or.inl rfl)
  obtain ⟨p_neg, hp_neg_inj, hp_neg_r, hp_neg_z, hp_neg_norm, hp_neg_g, hp_neg_h⟩ := hbranch (-1) (Or.inr rfl)
  let e2M : Fin (2 * M) ≃ Fin 2 × Fin M := finProdFinEquiv.symm
  let p : Fin (2 * M) → Fin 3 → ℝ := fun idx =>
    let pr := e2M idx
    if pr.1 = 0 then p_pos pr.2 else p_neg pr.2
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hfa : (e2M a).1 = (e2M b).1 := by
      have ha_z := hp_pos_z (e2M a).2; have ha_n := hp_neg_z (e2M a).2
      have hb_z := hp_pos_z (e2M b).2; have hb_n := hp_neg_z (e2M b).2
      simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at ha_z ha_n hb_z hb_n
      by_cases h1 : (e2M a).1 = 0 <;> by_cases h2 : (e2M b).1 = 0
      · rw [h1, h2]
      · have hz := congrFun hab 2; dsimp only [p] at hz; simp [h1, h2] at hz; linarith
      · have hz := congrFun hab 2; dsimp only [p] at hz; simp [h1, h2] at hz; linarith
      · have ha1 : (e2M a).1.val = 1 := by have := (e2M a).1.isLt; have : (e2M a).1.val ≠ 0 := fun h => h1 (Fin.ext h); omega
        have hb1 : (e2M b).1.val = 1 := by have := (e2M b).1.isLt; have : (e2M b).1.val ≠ 0 := fun h => h2 (Fin.ext h); omega
        exact Fin.ext (by omega)
    have hfb : (e2M a).2 = (e2M b).2 := by
      dsimp only [p] at hab
      by_cases h0 : (e2M a).1 = 0
      · have h0' : (e2M b).1 = 0 := by rwa [← hfa]
        simp only [h0, h0', ↓reduceIte] at hab
        exact hp_pos_inj hab
      · have h0' : (e2M b).1 ≠ 0 := by rwa [← hfa]
        simp only [h0, h0', ↓reduceIte] at hab
        exact hp_neg_inj hab
    exact e2M.injective (Prod.ext hfa hfb)
  · intro idx; dsimp only [p]; split_ifs
    · exact hp_pos_r _
    · exact hp_neg_r _
  · intro idx; dsimp only [p]; split_ifs
    · exact hp_pos_norm _
    · exact hp_neg_norm _
  · intro idx i; dsimp only [p]; split_ifs
    · exact hp_pos_g _ i
    · exact hp_neg_g _ i
  · intro idx; dsimp only [p]; split_ifs
    · exact hp_pos_h _
    · exact hp_neg_h _

/-! ## Section 5: Family F — Shell 2 (`M * M` equilibria at `‖x‖ ~ R₂`) -/

/-- **Family F (Shell 2, `M * M` equilibria at `‖x‖ ~ R₂`):**
    For fixed odd `M ≥ 3` and `0 < ε₀ ≤ 1`, there exist `0 < R2_lo ≤ R2_hi` and `R₂_min2 ≥ 1`
    such that for ALL `R₂ ≥ R₂_min2`, `targetHarmonic M (cParam M ε₀ R₂)` has `M * M` pairwise
    distinct strictly nondegenerate critical points with
    `(R2_lo / 2) * R₂ ≤ √(sqNorm3 x) ≤ 2 * R2_hi * R₂`! -/
theorem family_shell2_nondeg (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1) :
    ∃ (R2_lo R2_hi R₂_min2 : ℝ),
      0 < R2_lo ∧ R2_lo ≤ R2_hi ∧ 1 ≤ R₂_min2 ∧
      ∀ R₂ : ℝ, R₂_min2 ≤ R₂ →
        let H := targetHarmonic M (cParam M ε₀ R₂)
        ∃ p : Fin (M * M) → Fin 3 → ℝ,
          Function.Injective p ∧
          (∀ idx, (R2_lo / 2) * R₂ ≤ Real.sqrt (sqNorm3 (p idx)) ∧ Real.sqrt (sqNorm3 (p idx)) ≤ 2 * R2_hi * R₂) ∧
          (∀ idx, ∀ i : Fin 3, grad3D H (p idx) i = 0) ∧
          (∀ idx, Matrix.det (hess3D H (p idx)) ≠ 0) := by
  let K : ℕ := (M - 1) / 2
  have hK : 1 ≤ K := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  have h2K : 2 * K = M - 1 := by rcases hodd with ⟨t, rfl⟩; dsimp only [K]; omega
  -- Limiting Shell-2 equilibria for `H_lim u = solidZonal (M + 1) e3 u + sectoralH M u`:
  obtain ⟨p_lim, R2_lo, R2_hi, hRlo, hlo_hi, hinj_lim, hnorm_lim, hgrad_lim, hhess_lim⟩ :=
    resonance_shell_3d_nondeg (M + 1) M (by omega) hM (by omega) 1 (Or.inl rfl)
  have hcard : M * (M + 1 - 1) = M * M := by congr 1
  let p_lim' : Fin (M * M) → Fin 3 → ℝ := fun idx => p_lim (finCongr hcard.symm idx)
  let H_lim : (Fin 3 → ℝ) → ℝ := fun u => (1 : ℝ) * solidZonal (M + 1) e3 u + sectoralH M (u 0) (u 1) (u 2)
  have hH_sm : IsSmoothC2 H_lim :=
    isSmoothC2_add (isSmoothC2_const_mul 1 (isSmoothC2_solidZonal (M + 1) e3)) (isSmoothC2_sectoralH M)
  obtain ⟨δ, hδ_pos, hpersist⟩ := smooth_persist_family hH_sm hRlo hlo_hi zero_lt_one
    (hinj_lim.comp (finCongr hcard.symm).injective)
    (fun k => hnorm_lim _) (fun k => hgrad_lim _) (fun k => hhess_lim _)
  -- Uniform `C²` bounds on `closedBall 0 (2 * R2_hi)` for all lower-degree zonal harmonics:
  have hB_in_ex : ∀ k : Fin (K - 1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R2_hi),
        (∀ i : Fin 3, |grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) u i| ≤ B) ∧
        (∀ i l : Fin 3, |hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) u i l| ≤ B) := fun k =>
    isSmoothC2_gh_bound (isSmoothC2_solidZonal _ e3) (2 * R2_hi)
  choose B_in hBin_nn hBin_bnd using hB_in_ex
  obtain ⟨B_mid, hBmid_nn, hBmid_bnd⟩ :=
    isSmoothC2_gh_bound (isSmoothC2_solidZonal (M - 1) e3) (2 * R2_hi)
  let C_tail : ℝ := (∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩| * B_in k) + B_mid + 1
  have hCtail_pos : 0 < C_tail := by
    have hnn : 0 ≤ ∑ k : Fin (K - 1), |chebCoeff K ⟨k.val, by omega⟩| * B_in k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (hBin_nn k)
    dsimp only [C_tail]; linarith
  let R₂_min2 : ℝ := max 1 (C_tail / δ + 1)
  refine ⟨R2_lo, R2_hi, R₂_min2, hRlo, hlo_hi, le_max_left _ _, fun R₂ hR₂ => ?_⟩
  have hR₂_ge1 : 1 ≤ R₂ := le_trans (le_max_left _ _) hR₂
  have hR₂_pos : 0 < R₂ := by linarith
  let H := targetHarmonic M (cParam M ε₀ R₂)
  let E : (Fin 3 → ℝ) → ℝ := fun u =>
    (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) /
      R₂ ^ (M - 2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 u) +
    (-(1 / R₂)) * solidZonal (M - 1) e3 u
  have hrescaled_eq : ∀ u : Fin 3 → ℝ, (H (0 + R₂ • u) - 0) / R₂ ^ M = H_lim u + E u := by
    intro u
    simp only [zero_add, sub_zero]
    dsimp only [H]; rw [targetHarmonic_split M hM hodd ε₀ R₂ (R₂ • u)]
    rw [sectoralH_homog', solidZonal_homog_x, solidZonal_homog_x]
    have hsum : (∑ k : Fin (K - 1), chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) *
        solidZonal (2 * (k.val + 1)) e3 (R₂ • u)) / R₂ ^ M =
        ∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) /
          R₂ ^ (M - 2 * (k.val + 1))) * solidZonal (2 * (k.val + 1)) e3 u := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro k _
      rw [solidZonal_homog_x]
      have hpow : R₂ ^ M = R₂ ^ (2 * (k.val + 1)) * R₂ ^ (M - 2 * (k.val + 1)) := by
        rw [← pow_add]; congr 1; have := k.isLt; omega
      rw [hpow]; field_simp [ne_of_gt hR₂_pos]
    have hpow_hi : R₂ ^ (M + 1) = R₂ ^ M * R₂ := by rw [pow_succ]
    have hpow_mid : R₂ ^ M = R₂ ^ (M - 1) * R₂ := by rw [← pow_succ]; congr 1; omega
    dsimp only [H_lim, E]
    rw [add_div, add_div, add_div, hsum]
    have h1 : (-1 : ℝ) * (R₂ ^ (M - 1) * solidZonal (M - 1) e3 u) / R₂ ^ M = -(1 / R₂) * solidZonal (M - 1) e3 u := by
      rw [hpow_mid]; field_simp [ne_of_gt hR₂_pos]
    have h2 : R₂ ^ M * sectoralH M (u 0) (u 1) (u 2) / R₂ ^ M = sectoralH M (u 0) (u 1) (u 2) := by
      field_simp [ne_of_gt hR₂_pos]
    have h3 : (1 / R₂) * (R₂ ^ (M + 1) * solidZonal (M + 1) e3 u) / R₂ ^ M = (1 : ℝ) * solidZonal (M + 1) e3 u := by
      rw [hpow_hi]; field_simp [ne_of_gt hR₂_pos]
    rw [h1, h2, h3]; ring
  have hE_sm : IsSmoothC2 E :=
    isSmoothC2_add
      (isSmoothC2_sum _ _ fun k _ => isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
      (isSmoothC2_const_mul _ (isSmoothC2_solidZonal _ e3))
  have hE_grad_eq : ∀ u i, grad3D E u i =
      (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) /
        R₂ ^ (M - 2 * (k.val + 1))) * grad3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) u i) +
      (-(1 / R₂)) * grad3D (fun w => solidZonal (M - 1) e3 w) u i := by
    intro u i
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
      ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv1 u i).const_mul
        (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) / R₂ ^ (M - 2 * (k.val + 1))))
    have hd2 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv1 u i).const_mul (-(1 / R₂))
    exact (hd1.fun_add hd2).deriv
  have hE_hess_eq : ∀ u i l, hess3D E u i l =
      (∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) /
        R₂ ^ (M - 2 * (k.val + 1))) * hess3D (fun w => solidZonal (2 * (k.val + 1)) e3 w) u i l) +
      (-(1 / R₂)) * hess3D (fun w => solidZonal (M - 1) e3 w) u i l := by
    intro u i l
    change deriv (fun s => grad3D E (Function.update u l s) i) (u l) = _
    simp_rw [hE_grad_eq]
    have hd1 := HasDerivAt.fun_sum (u := Finset.univ) (fun (k : Fin (K - 1)) _ =>
      ((isSmoothC2_solidZonal (2 * (k.val + 1)) e3).hasDeriv2 u i l).const_mul
        (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) / R₂ ^ (M - 2 * (k.val + 1))))
    have hd2 := ((isSmoothC2_solidZonal (M - 1) e3).hasDeriv2 u i l).const_mul (-(1 / R₂))
    exact (hd1.fun_add hd2).deriv
  have hE_bnd : ∀ u ∈ Metric.closedBall (0 : Fin 3 → ℝ) (2 * R2_hi),
      (∀ i : Fin 3, |grad3D E u i| ≤ δ) ∧ (∀ i l : Fin 3, |hess3D E u i l| ≤ δ) := by
    intro u hu
    have hC_R : C_tail / R₂ ≤ δ := by
      have h1 : C_tail / δ ≤ R₂ := by have := le_trans (le_max_right 1 _) hR₂; linarith
      rw [div_le_iff₀ hδ_pos] at h1; rw [div_le_iff₀ hR₂_pos]; linarith
    have hgen : ∀ (f_in : Fin (K - 1) → ℝ) (f_mid : ℝ),
        (∀ k, |f_in k| ≤ B_in k) → |f_mid| ≤ B_mid →
        |(∑ k : Fin (K - 1), (chebCoeff K ⟨k.val, by omega⟩ * ε₀ ^ (M - 1 - 2 * (k.val + 1)) /
            R₂ ^ (M - 2 * (k.val + 1))) * f_in k) + (-(1 / R₂)) * f_mid| ≤ δ := by
      intro f_in f_mid hfin hfmid
      calc |(∑ k : Fin (K - 1), _) + (-(1 / R₂)) * f_mid|
          ≤ |∑ k : Fin (K - 1), _| + |(-(1 / R₂)) * f_mid| := abs_add_le _ _
        _ ≤ (∑ k : Fin (K - 1), (|chebCoeff K ⟨k.val, by omega⟩| * B_in k) / R₂) + B_mid / R₂ := by
            apply add_le_add
            · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
              rw [abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos hε₀ _), abs_of_pos (pow_pos hR₂_pos _)]
              have hε1 : ε₀ ^ (M - 1 - 2 * (k.val + 1)) ≤ 1 := pow_le_one₀ (le_of_lt hε₀) hε₀_le1
              have hRpow : R₂ ≤ R₂ ^ (M - 2 * (k.val + 1)) := by
                calc R₂ = R₂ ^ 1 := (pow_one R₂).symm
                  _ ≤ R₂ ^ (M - 2 * (k.val + 1)) := pow_le_pow_right₀ hR₂_ge1 (by have := k.isLt; omega)
              have h1 : |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) / R₂ ^ (M - 2 * (k.val + 1)) ≤
                  |chebCoeff K ⟨k.val, by omega⟩| / R₂ := by
                calc |chebCoeff K ⟨k.val, by omega⟩| * ε₀ ^ (M - 1 - 2 * (k.val + 1)) / R₂ ^ (M - 2 * (k.val + 1))
                    ≤ |chebCoeff K ⟨k.val, by omega⟩| * 1 / R₂ ^ (M - 2 * (k.val + 1)) :=
                      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)) (by positivity)
                  _ = |chebCoeff K ⟨k.val, by omega⟩| / R₂ ^ (M - 2 * (k.val + 1)) := by rw [mul_one]
                  _ ≤ |chebCoeff K ⟨k.val, by omega⟩| / R₂ :=
                      div_le_div_of_nonneg_left (abs_nonneg _) hR₂_pos hRpow
              have h2 := mul_le_mul h1 (hfin k) (abs_nonneg _) (by positivity)
              simpa [div_mul_eq_mul_div] using h2
            · rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hR₂_pos), one_div_mul_eq_div]
              exact div_le_div_of_nonneg_right hfmid (le_of_lt hR₂_pos)
        _ ≤ C_tail / R₂ := by
            rw [← Finset.sum_div, ← add_div]
            exact div_le_div_of_nonneg_right (by dsimp only [C_tail]; linarith) (le_of_lt hR₂_pos)
        _ ≤ δ := hC_R
    refine ⟨fun i => ?_, fun i l => ?_⟩
    · rw [hE_grad_eq u i]; exact hgen _ _ (fun k => (hBin_bnd k u hu).1 i) ((hBmid_bnd u hu).1 i)
    · rw [hE_hess_eq u i l]; exact hgen _ _ (fun k => (hBin_bnd k u hu).2 i l) ((hBmid_bnd u hu).2 i l)
  obtain ⟨u, hu_inj, _, hu_norm, hu_grad, hu_hess⟩ := hpersist E hE_sm hE_bnd
  let p : Fin (M * M) → Fin 3 → ℝ := fun idx => R₂ • u idx
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply hu_inj; ext i
    have hi := congrFun hab i; dsimp only [p] at hi; simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ (ne_of_gt hR₂_pos) hi
  · intro idx
    have hsq : sqNorm3 (p idx) = R₂ ^ 2 * sqNorm3 (u idx) := by
      dsimp only [p]; unfold sqNorm3; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg R₂), Real.sqrt_sq (le_of_lt hR₂_pos)]
    constructor
    · nlinarith [(hu_norm idx).1]
    · nlinarith [(hu_norm idx).2]
  · intro idx i
    have hres := nondeg_of_affine_rescaled (isSmoothC2_targetHarmonic M (cParam M ε₀ R₂))
      (x₀ := 0) (u₀ := u idx) (r := R₂) (c₀ := 0) (lam := R₂ ^ M)
      (ne_of_gt hR₂_pos) (pow_ne_zero M (ne_of_gt hR₂_pos))
      (by rw [funext hrescaled_eq]; exact hu_grad idx)
      (by rw [funext hrescaled_eq]; exact hu_hess idx)
    simpa [p] using hres.1 i
  · intro idx
    have hres := nondeg_of_affine_rescaled (isSmoothC2_targetHarmonic M (cParam M ε₀ R₂))
      (x₀ := 0) (u₀ := u idx) (r := R₂) (c₀ := 0) (lam := R₂ ^ M)
      (ne_of_gt hR₂_pos) (pow_ne_zero M (ne_of_gt hR₂_pos))
      (by rw [funext hrescaled_eq]; exact hu_grad idx)
      (by rw [funext hrescaled_eq]; exact hu_hess idx)
    simpa [p] using hres.2

/-! ## Section 6: Final Assembly — `signed_harmonic_3M2_equilibria` -/

/-- **Main Harmonic Theorem (`signed_harmonic_3M2_equilibria`):**
    For EVERY odd `M ≥ 3`, there exist zonal multipole coefficients `c : Fin ((M + 1) / 2) → ℝ`
    and `critCount M = 3M² - 3M + 3` pairwise distinct points `pts : Fin (critCount M) → ℝ³`
    that are ALL strictly nondegenerate critical points of `targetHarmonic M c`! -/
theorem signed_harmonic_3M2_equilibria (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (c : Fin ((M + 1) / 2) → ℝ) (pts : Fin (critCount M) → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin (critCount M), ∀ i : Fin 3, grad3D (targetHarmonic M c) (pts k) i = 0) ∧
      (∀ k : Fin (critCount M), Matrix.det (hess3D (targetHarmonic M c) (pts k)) ≠ 0) := by
  -- Step 1: Choose `ε₀` small enough for Shell 0, Shell 1, and radial separation `ε₀ < R1_lo / 2`:
  obtain ⟨ε_max0, hεmax0_pos, hsh0⟩ := family_shell0_nondeg M hM hodd
  obtain ⟨R1_lo, R1_hi, ε_max1, R₂_min1, hR1lo, hR1_le, hεmax1_pos, hR₂min1, hsh1⟩ :=
    family_shell1_nondeg M hM hodd
  let ε₀ : ℝ := min (min ε_max0 ε_max1) (min 1 (R1_lo / 4))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hεmax0_pos hεmax1_pos) (lt_min zero_lt_one (by linarith))
  have hε₀_le0 : ε₀ ≤ ε_max0 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₀_le1' : ε₀ ≤ ε_max1 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₀_le1 : ε₀ ≤ 1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε₀_sep : ε₀ < R1_lo / 2 := by
    have h1 : ε₀ ≤ R1_lo / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  -- Step 2: With `ε₀` fixed, obtain thresholds for Outer Axial, ABK Hyperbola, and Shell 2:
  obtain ⟨R₂_min_ax, hR₂ax_ge1, hax⟩ := family_outer_axial_nondeg M hM hodd hε₀_pos hε₀_le1
  obtain ⟨R₂_min_abk, hR₂abk_ge1, habk⟩ := family_abk_nondeg M hM hodd hε₀_pos hε₀_le1
  obtain ⟨R2_lo, R2_hi, R₂_min2, hR2lo, hR2_le, hR₂min2, hsh2⟩ := family_shell2_nondeg M hM hodd hε₀_pos hε₀_le1
  have hMm1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMp1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Choose `R₂` large enough for all families AND strict radial separation `2 * R1_hi < z₀ / 2` and `2 * z₀ < (R2_lo / 2) * R₂`:
  let R₂_sep1 : ℝ := (4 * R1_hi + 1) ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) + 1
  let R₂_sep2 : ℝ := 16 * ((M - 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) * R2_lo ^ 2) + 1
  let R₂ : ℝ := max (max (max R₂_min1 R₂_min_ax) (max R₂_min_abk R₂_min2)) (max R₂_sep1 R₂_sep2)
  have hR₂_ge1 : 1 ≤ R₂ := le_trans hR₂min1 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hR₂_pos : 0 < R₂ := by linarith
  let z₀ : ℝ := Real.sqrt (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ))
  have hz₀_sq : z₀ ^ 2 = ((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have hsep_sh1_z₀ : 2 * R1_hi < z₀ / 2 := by
    have hRsep1 : R₂_sep1 ≤ R₂ := le_trans (le_max_left R₂_sep1 R₂_sep2) (le_max_right _ _)
    have h1 : (4 * R1_hi + 1) ^ 2 * ((M + 1 : ℕ) : ℝ) / ((M - 1 : ℕ) : ℝ) < R₂ := by
      dsimp only [R₂_sep1] at hRsep1; linarith
    have h2 : (4 * R1_hi + 1) ^ 2 < z₀ ^ 2 := by
      rw [hz₀_sq, lt_div_iff₀ hMp1_pos]; rw [div_lt_iff₀ hMm1_pos] at h1; linarith
    have h3 : 4 * R1_hi + 1 < z₀ := by
      have hpos : 0 ≤ 4 * R1_hi + 1 := by linarith
      calc 4 * R1_hi + 1 = Real.sqrt ((4 * R1_hi + 1) ^ 2) := (Real.sqrt_sq hpos).symm
        _ < Real.sqrt (z₀ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) h2
        _ = z₀ := Real.sqrt_sq (Real.sqrt_nonneg _)
    linarith
  have hsep_z₀_sh2 : 2 * z₀ < (R2_lo / 2) * R₂ := by
    have hRsep2 : R₂_sep2 ≤ R₂ := le_trans (le_max_right R₂_sep1 R₂_sep2) (le_max_right _ _)
    have h1 : 16 * ((M - 1 : ℕ) : ℝ) / (((M + 1 : ℕ) : ℝ) * R2_lo ^ 2) < R₂ := by
      dsimp only [R₂_sep2] at hRsep2; linarith
    have h2 : (2 * z₀) ^ 2 < ((R2_lo / 2) * R₂) ^ 2 := by
      rw [mul_pow, hz₀_sq]
      rw [div_lt_iff₀ (by positivity : 0 < ((M + 1 : ℕ) : ℝ) * R2_lo ^ 2)] at h1
      have hR₂_sq : 16 * ((M - 1 : ℕ) : ℝ) * R₂ < ((M + 1 : ℕ) : ℝ) * R2_lo ^ 2 * R₂ ^ 2 := by nlinarith
      rw [show 2 ^ 2 * (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ)) =
          4 * ((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ) by ring]
      rw [div_lt_iff₀ hMp1_pos]; linarith
    calc 2 * z₀ = Real.sqrt ((2 * z₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ < Real.sqrt (((R2_lo / 2) * R₂) ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) h2
      _ = (R2_lo / 2) * R₂ := Real.sqrt_sq (by positivity)
  -- Step 3: Instantiate all 6 families on `c := cParam M ε₀ R₂`:
  let c := cParam M ε₀ R₂
  let H := targetHarmonic M c
  have horig := family_origin_nondeg M hM hodd (R₂ := R₂) hε₀_pos
  obtain ⟨p0, hp0_inj, hp0_norm, hp0_g, hp0_h⟩ := hsh0 ε₀ R₂ hε₀_pos hε₀_le0 hR₂_ge1
  obtain ⟨p1, hp1_inj, hp1_norm, hp1_g, hp1_h⟩ := hsh1 ε₀ R₂ hε₀_pos hε₀_le1'
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨pax, hpax_inj, hpax_axis, hpax_norm, hpax_g, hpax_h⟩ := hax R₂
    (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  obtain ⟨pabk, hpabk_inj, hpabk_off, hpabk_norm, hpabk_g, hpabk_h⟩ := habk R₂
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  obtain ⟨p2, hp2_inj, hp2_norm, hp2_g, hp2_h⟩ := hsh2 R₂
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  -- Combine all 6 families into a single `Fin (critCount M) → Fin 3 → ℝ` via `Fin.append`!
  have hsum_card : ((((1 + M * (M - 3)) + M * (M - 2)) + 2) + 2 * M) + M * M = critCount M := by
    have h4 := critCount_eq_four_families M hM
    rw [← h4, sq]; omega
  let p_orig : Fin 1 → Fin 3 → ℝ := fun _ => 0
  let p_all_raw : Fin (((((1 + M * (M - 3)) + M * (M - 2)) + 2) + 2 * M) + M * M) → Fin 3 → ℝ :=
    Fin.append (Fin.append (Fin.append (Fin.append (Fin.append p_orig p0) p1) pax) pabk) p2
  let pts : Fin (critCount M) → Fin 3 → ℝ := fun k => p_all_raw (finCongr hsum_card.symm k)
  -- Helper: radial norm of `p_orig` is `0`:
  have horig_norm : ∀ a : Fin 1, Real.sqrt (sqNorm3 (p_orig a)) = 0 := by
    intro _; simp [p_orig, sqNorm3]
  -- Helper for disjointness of `Fin.append`:
  have append_inj : ∀ {n m : ℕ} {f : Fin n → Fin 3 → ℝ} {g : Fin m → Fin 3 → ℝ},
      Function.Injective f → Function.Injective g → (∀ a b, f a ≠ g b) →
      Function.Injective (Fin.append f g) := by
    intro n m f g hf hg hdisj a b
    refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
    · refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b
      · intro hab; rw [Fin.append_left, Fin.append_left] at hab; exact congrArg _ (hf hab)
      · intro hab; rw [Fin.append_left, Fin.append_right] at hab; exact absurd hab (hdisj a1 b2)
    · refine Fin.addCases (fun b1 => ?_) (fun b2 => ?_) b
      · intro hab; rw [Fin.append_right, Fin.append_left] at hab; exact absurd hab.symm (hdisj b1 a2)
      · intro hab; rw [Fin.append_right, Fin.append_right] at hab; exact congrArg _ (hg hab)
  have append_prop : ∀ {n m : ℕ} {f : Fin n → Fin 3 → ℝ} {g : Fin m → Fin 3 → ℝ} (P : (Fin 3 → ℝ) → Prop),
      (∀ a, P (f a)) → (∀ b, P (g b)) → ∀ k, P (Fin.append f g k) := by
    intro n m f g P hf hg k
    refine Fin.addCases (fun a => by rw [Fin.append_left]; exact hf a) (fun b => by rw [Fin.append_right]; exact hg b) k
  -- Step-by-step injectivity & norm bounds for the 5 appends:
  let f01 := Fin.append p_orig p0
  have hf01_inj : Function.Injective f01 :=
    append_inj (fun a b _ => Subsingleton.elim a b) hp0_inj fun a b heq => by
      have h := congrArg (fun x => Real.sqrt (sqNorm3 x)) heq
      rw [horig_norm a] at h; linarith [(hp0_norm b).1]
  have hf01_lt : ∀ k, Real.sqrt (sqNorm3 (f01 k)) < ε₀ :=
    append_prop (fun x => Real.sqrt (sqNorm3 x) < ε₀)
      (fun a => by rw [horig_norm a]; exact hε₀_pos) (fun b => (hp0_norm b).2)
  let f012 := Fin.append f01 p1
  have hf012_inj : Function.Injective f012 :=
    append_inj hf01_inj hp1_inj fun a b heq => by
      have h := congrArg (fun x => Real.sqrt (sqNorm3 x)) heq
      linarith [hf01_lt a, (hp1_norm b).1, hε₀_sep]
  have hf012_le : ∀ k, Real.sqrt (sqNorm3 (f012 k)) ≤ 2 * R1_hi :=
    append_prop (fun x => Real.sqrt (sqNorm3 x) ≤ 2 * R1_hi)
      (fun a => by linarith [hf01_lt a, hε₀_sep, hR1_le]) (fun b => (hp1_norm b).2)
  let f0123 := Fin.append f012 pax
  have hf0123_inj : Function.Injective f0123 :=
    append_inj hf012_inj hpax_inj fun a b heq => by
      have h := congrArg (fun x => Real.sqrt (sqNorm3 x)) heq
      linarith [hf012_le a, (hpax_norm b).1, hsep_sh1_z₀]
  let f01234 := Fin.append f0123 pabk
  have hf01234_inj : Function.Injective f01234 :=
    append_inj hf0123_inj hpabk_inj fun a b => by
      refine Fin.addCases (fun a1 => ?_) (fun a2 => ?_) a
      · intro heq; dsimp only [f0123] at heq; rw [Fin.append_left] at heq
        have h := congrArg (fun x => Real.sqrt (sqNorm3 x)) heq
        linarith [hf012_le a1, (hpabk_norm b).1, hsep_sh1_z₀]
      · intro heq; dsimp only [f0123] at heq; rw [Fin.append_right] at heq
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        have hax0 := (hpax_axis a2).1; have hax1 := (hpax_axis a2).2
        have hoff := hpabk_off b
        rw [← h0, ← h1, hax0, hax1] at hoff; norm_num at hoff
  have hf01234_le : ∀ k, Real.sqrt (sqNorm3 (f01234 k)) ≤ 2 * z₀ :=
    append_prop (fun x => Real.sqrt (sqNorm3 x) ≤ 2 * z₀)
      (append_prop (fun x => Real.sqrt (sqNorm3 x) ≤ 2 * z₀)
        (fun a => by linarith [hf012_le a, hsep_sh1_z₀, Real.sqrt_nonneg (((M - 1 : ℕ) : ℝ) * R₂ / ((M + 1 : ℕ) : ℝ))])
        (fun b => (hpax_norm b).2)) (fun b => (hpabk_norm b).2)
  have hall_inj : Function.Injective p_all_raw :=
    append_inj hf01234_inj hp2_inj fun a b heq => by
      have h := congrArg (fun x => Real.sqrt (sqNorm3 x)) heq
      linarith [hf01234_le a, (hp2_norm b).1, hsep_z₀_sh2]
  have hall_grad : ∀ k, ∀ i : Fin 3, grad3D H (p_all_raw k) i = 0 :=
    append_prop (fun x => ∀ i : Fin 3, grad3D H x i = 0)
      (append_prop (fun x => ∀ i : Fin 3, grad3D H x i = 0)
        (append_prop (fun x => ∀ i : Fin 3, grad3D H x i = 0)
          (append_prop (fun x => ∀ i : Fin 3, grad3D H x i = 0)
            (append_prop (fun x => ∀ i : Fin 3, grad3D H x i = 0)
              (fun _ => horig.1) hp0_g) hp1_g) hpax_g) hpabk_g) hp2_g
  have hall_hess : ∀ k, Matrix.det (hess3D H (p_all_raw k)) ≠ 0 :=
    append_prop (fun x => Matrix.det (hess3D H x) ≠ 0)
      (append_prop (fun x => Matrix.det (hess3D H x) ≠ 0)
        (append_prop (fun x => Matrix.det (hess3D H x) ≠ 0)
          (append_prop (fun x => Matrix.det (hess3D H x) ≠ 0)
            (append_prop (fun x => Matrix.det (hess3D H x) ≠ 0)
              (fun _ => horig.2) hp0_h) hp1_h) hpax_h) hpabk_h) hp2_h
  exact ⟨c, pts, hall_inj.comp (finCongr hsum_card.symm).injective,
    fun k => hall_grad _, fun k => hall_hess _⟩

end MaxwellSigned

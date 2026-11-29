import Mathlib
import MaxwellSigned.Coulomb3D
import MaxwellSigned.SignedMultipole
import MaxwellSigned.HarmonicFamilies2
import MaxwellSigned.AsymptoticBound

/-!
# End-to-End 3D Coulomb Formalization for Signed Maxwell Equilibria

Combines:
- **Theorem A (`signed_harmonic_3M2_equilibria`):** for every odd `M ≥ 3`, the target harmonic
  polynomial `targetHarmonic M c` has `critCount M = 3M² - 3M + 3` pairwise distinct strictly
  nondegenerate critical points in `ℝ³`.
- **Theorem B (`signed_coulomb_approx_harmonic`):** for every odd `M ≥ 3`, every `c`, every
  compact ball `closedBall 0 B`, and every tolerance `ε > 0`, `chargeCount M = 2M + 1` signed
  point charges `(a, q)` outside `closedBall 0 (B + 1)` realize `targetHarmonic M c` to within
  `ε` in both `C¹` and `C²` on `closedBall 0 B` via the literal 3D Coulomb potential
  `coulombPotential a q x = ∑ j, q j / ‖x - a j‖`.
- **Theorem C (`smooth_banach_persistence_local`):** Banach contraction persistence in `ℝ³`
  transfers all `3M² - 3M + 3` strictly nondegenerate critical points of `targetHarmonic M c`
  directly to pairwise distinct strictly nondegenerate equilibria of `coulombPotential a q`.

Main exported theorems:
1. `coulomb_signed_quadratic_equilibria`: for every odd `M ≥ 3`, `n = 2M + 1` signed point
   charges in `ℝ³` produce `3M² - 3M + 3` pairwise distinct strictly nondegenerate equilibria
   of `coulombPotential a q`.
2. `coulomb_signed_quadratic_beats_3x_kintali`: strictly exceeds `3×` Kintali's `(n - 2)² / 4`
   for every odd `M ≥ 3`.
3. `coulomb_signed_quadratic_beats_abk`: strictly exceeds `10 n` for every odd `M ≥ 9`.
4. `coulomb_signed_quadratic_all_n`: via distant unit-charge padding, for EVERY `n ≥ 7`,
   `n` signed point charges in `ℝ³` produce `bestLowerBound n` pairwise distinct strictly
   nondegenerate equilibria of `coulombPotential a q`, with `bestLowerBound n / n² → 3/4`.
-/

namespace MaxwellSigned

open Filter Topology

/-- Helper: away from all charges inside an open ball `Metric.ball 0 (B + 1)`, the coordinate
    gradient `grad3D (coulombPotential a q)` has exact coordinate derivative `hess3D`. -/
private lemma hasDerivAt_grad3D_coulombPotential {n : ℕ}
    (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ) {B : ℝ}
    (houtside : ∀ j : Fin n, ∀ x ∈ Metric.closedBall (0 : Fin 3 → ℝ) (B + 1), x ≠ a j)
    {z : Fin 3 → ℝ} (hz : z ∈ Metric.closedBall (0 : Fin 3 → ℝ) B) (i k : Fin 3) :
    HasDerivAt (fun s => grad3D (coulombPotential a q) (Function.update z k s) i)
      (hess3D (coulombPotential a q) z i k) (z k) := by
  have hz_ball : z ∈ Metric.ball (0 : Fin 3 → ℝ) (B + 1) := by
    rw [Metric.mem_ball]; have h := Metric.mem_closedBall.mp hz; linarith
  have hz_ne : ∀ j : Fin n, z ≠ a j :=
    fun j => houtside j z (Metric.closedBall_subset_closedBall (by linarith) hz)
  have hcont : Continuous (fun s : ℝ => Function.update z k s) := by
    rw [continuous_pi_iff]; intro m
    by_cases hm : m = k
    · subst hm; simpa [Function.update] using continuous_id'
    · simpa [Function.update, hm] using continuous_const
  have hmem : (fun s : ℝ => Function.update z k s) ⁻¹' Metric.ball (0 : Fin 3 → ℝ) (B + 1) ∈ nhds (z k) :=
    IsOpen.mem_nhds (Metric.isOpen_ball.preimage hcont)
      (by simpa [Set.mem_preimage, Function.update_eq_self] using hz_ball)
  have hev : (fun s => grad3D (coulombPotential a q) (Function.update z k s) i) =ᶠ[nhds (z k)]
      (fun s => coulombPotentialGrad a q (Function.update z k s) i) := by
    filter_upwards [hmem] with s hs
    exact grad3D_coulombPotential a q (fun j => houtside j _ (Metric.ball_subset_closedBall hs)) i
  rw [hess3D_coulombPotential a q hz_ne]
  exact (hasDerivAt_coulombPotentialGrad a q hz_ne i k).congr_of_eventuallyEq hev

/-- **End-to-End 3D Coulomb Theorem (`coulomb_signed_quadratic_equilibria`):**
    For EVERY odd `M ≥ 3`, there exist `chargeCount M = 2M + 1` signed point charges
    `(a, q)` in `ℝ³` whose literal 3D Coulomb potential `coulombPotential a q` has
    `critCount M = 3M² - 3M + 3` pairwise distinct strictly nondegenerate 3D equilibria! -/
theorem coulomb_signed_quadratic_equilibria (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (a : Fin (chargeCount M) → Fin 3 → ℝ) (q : Fin (chargeCount M) → ℝ)
      (pts : Fin (critCount M) → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin (critCount M), IsNondegenerateCoulombEq a q (pts k)) := by
  obtain ⟨c, p_lim, hinj_lim, hgrad_lim, hhess_lim⟩ := signed_harmonic_3M2_equilibria M hM hodd
  let N : ℕ := critCount M
  have hN_pos : 0 < N := by unfold N critCount; nlinarith
  let k0 : Fin N := ⟨0, hN_pos⟩
  have hH_sm : IsSmoothC2 (targetHarmonic M c) := isSmoothC2_targetHarmonic M c
  -- Positive isolation radius `sep k / 3 ≤ 1 / 3` around each limiting critical point `p_lim k`:
  let sep (k : Fin N) : ℝ :=
    Finset.inf' Finset.univ ⟨k0, Finset.mem_univ k0⟩
      (fun j => if j = k then (1 : ℝ) else dist (p_lim k) (p_lim j))
  have hsep_pos : ∀ k : Fin N, 0 < sep k := by
    intro k; dsimp only [sep]; refine (Finset.lt_inf'_iff (H := ⟨k0, Finset.mem_univ k0⟩)).mpr fun j _ => ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]
      exact dist_pos.mpr (fun h => hjk (hinj_lim h.symm))
  have hsep_le1 : ∀ k : Fin N, sep k ≤ 1 := by
    intro k; dsimp only [sep]
    have h := Finset.inf'_le (f := fun j => if j = k then (1 : ℝ) else dist (p_lim k) (p_lim j))
      (Finset.mem_univ k)
    simpa using h
  have hsep_le_dist : ∀ k j : Fin N, j ≠ k → sep k ≤ dist (p_lim k) (p_lim j) := by
    intro k j hjk; dsimp only [sep]
    have h := Finset.inf'_le (f := fun j => if j = k then (1 : ℝ) else dist (p_lim k) (p_lim j))
      (Finset.mem_univ j)
    simpa [hjk] using h
  -- Apply `smooth_banach_persistence_local` at each `k : Fin N`:
  have hloc : ∀ k : Fin N,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ sep k / 3 ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (E : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
            (∀ z ∈ Metric.closedBall (p_lim k) ρ, ∀ i l : Fin 3,
              HasDerivAt (fun s => E (Function.update z l s) i) (JE z i l) (z l)) →
            (∀ i : Fin 3, |E (p_lim k) i| ≤ δ) →
            (∀ z ∈ Metric.closedBall (p_lim k) ρ, ∀ i l : Fin 3, |JE z i l| ≤ δ) →
            ∃ u ∈ Metric.closedBall (p_lim k) ρ,
              (∀ i : Fin 3, grad3D (targetHarmonic M c) u i + E u i = 0) ∧
              Matrix.det (hess3D (targetHarmonic M c) u + JE u) ≠ 0 := by
    intro k
    exact smooth_banach_persistence_local
      (G := grad3D (targetHarmonic M c)) (JG := hess3D (targetHarmonic M c))
      (p₀ := p_lim k) (ρ_max := sep k / 3) (by linarith [hsep_pos k])
      (hgrad_lim k) (hhess_lim k)
      (fun z _ i l => hH_sm.hasDeriv2 z i l)
      (fun i l => (hH_sm.cont2 i l).continuousAt)
  choose ρ hρ_pos hρ_le hδ_ex using hloc
  choose δ hδ_pos hpersist using hδ_ex
  -- Uniform tolerance `ε = inf_k δ k > 0` and uniform compact ball radius `B > 0`:
  let ε : ℝ := Finset.inf' Finset.univ ⟨k0, Finset.mem_univ k0⟩ δ
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff (H := ⟨k0, Finset.mem_univ k0⟩)).mpr fun k _ => hδ_pos k
  have hε_le : ∀ k : Fin N, ε ≤ δ k :=
    fun k => Finset.inf'_le (f := δ) (Finset.mem_univ k)
  let B : ℝ := Finset.sup' Finset.univ ⟨k0, Finset.mem_univ k0⟩ (fun k => dist (p_lim k) 0) + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ dist (p_lim k0) 0 := dist_nonneg
    have hle : dist (p_lim k0) 0 ≤ Finset.sup' Finset.univ ⟨k0, Finset.mem_univ k0⟩ (fun k => dist (p_lim k) 0) :=
      Finset.le_sup' (f := fun k => dist (p_lim k) 0) (Finset.mem_univ k0)
    dsimp only [B]; linarith
  have hball_sub : ∀ k : Fin N, Metric.closedBall (p_lim k) (ρ k) ⊆ Metric.closedBall (0 : Fin 3 → ℝ) B := by
    intro k z hz
    rw [Metric.mem_closedBall] at hz ⊢
    have hpk : dist (p_lim k) 0 ≤ B - 1 := by
      dsimp only [B]
      linarith [Finset.le_sup' (f := fun j => dist (p_lim j) 0) (Finset.mem_univ k)]
    have hρ1 : ρ k ≤ 1 := by linarith [hρ_le k, hsep_le1 k]
    exact le_trans (dist_triangle z (p_lim k) 0) (by linarith)
  -- Realize `targetHarmonic M c` on `closedBall 0 B` to within `ε` in `C²` via `2M + 1` signed charges!
  obtain ⟨a, q, houtside, happrox⟩ := signed_coulomb_approx_harmonic M hM hodd c hB_pos hε_pos
  let E (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
    grad3D (coulombPotential a q) x i - grad3D (targetHarmonic M c) x i
  let JE (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
    hess3D (coulombPotential a q) x - hess3D (targetHarmonic M c) x
  -- Persist every single one of the `critCount M` equilibria onto `coulombPotential a q`!
  have hpts_ex : ∀ k : Fin N, ∃ u ∈ Metric.closedBall (p_lim k) (ρ k),
      IsNondegenerateCoulombEq a q u := by
    intro k
    have hE_deriv : ∀ z ∈ Metric.closedBall (p_lim k) (ρ k), ∀ i l : Fin 3,
        HasDerivAt (fun s => E (Function.update z l s) i) (JE z i l) (z l) := by
      intro z hz i l
      exact (hasDerivAt_grad3D_coulombPotential a q houtside (hball_sub k hz) i l).sub
        (hH_sm.hasDeriv2 z i l)
    have hpk_mem : p_lim k ∈ Metric.closedBall (0 : Fin 3 → ℝ) B :=
      hball_sub k (Metric.mem_closedBall_self (le_of_lt (hρ_pos k)))
    have hE0 : ∀ i : Fin 3, |E (p_lim k) i| ≤ δ k :=
      fun i => le_trans ((happrox (p_lim k) hpk_mem).1 i) (hε_le k)
    have hJE : ∀ z ∈ Metric.closedBall (p_lim k) (ρ k), ∀ i l : Fin 3, |JE z i l| ≤ δ k :=
      fun z hz i l => le_trans ((happrox z (hball_sub k hz)).2 i l) (hε_le k)
    obtain ⟨u, hu_mem, hu_g, hu_h⟩ := hpersist k E JE hE_deriv hE0 hJE
    refine ⟨u, hu_mem, ⟨fun j => houtside j u (Metric.closedBall_subset_closedBall (by linarith) (hball_sub k hu_mem)),
      fun i => ?_⟩, ?_⟩
    · have h := hu_g i; dsimp only [E] at h; linarith
    · have hmat : hess3D (targetHarmonic M c) u + JE u = hess3D (coulombPotential a q) u := by
        dsimp only [JE]; abel
      rwa [hmat] at hu_h
  choose pts hpts_mem hpts_nd using hpts_ex
  refine ⟨a, q, pts, ?_, hpts_nd⟩
  intro k₁ k₂ heq
  by_contra hne
  have hdist_pos : 0 < dist (p_lim k₁) (p_lim k₂) :=
    dist_pos.mpr (fun h => hne (hinj_lim h))
  have h1 : dist (pts k₁) (p_lim k₁) ≤ sep k₁ / 3 := le_trans (Metric.mem_closedBall.mp (hpts_mem k₁)) (hρ_le k₁)
  have h2 : dist (pts k₂) (p_lim k₂) ≤ sep k₂ / 3 := le_trans (Metric.mem_closedBall.mp (hpts_mem k₂)) (hρ_le k₂)
  have hs1 : sep k₁ ≤ dist (p_lim k₁) (p_lim k₂) := hsep_le_dist k₁ k₂ (Ne.symm hne)
  have hs2 : sep k₂ ≤ dist (p_lim k₁) (p_lim k₂) := by
    rw [dist_comm]; exact hsep_le_dist k₂ k₁ hne
  have htri : dist (p_lim k₁) (p_lim k₂) ≤ dist (p_lim k₁) (pts k₁) + dist (pts k₂) (p_lim k₂) := by
    rw [← heq]; exact dist_triangle (p_lim k₁) (pts k₁) (p_lim k₂)
  rw [dist_comm (p_lim k₁) (pts k₁)] at htri
  linarith

/-- **3× Kintali World-Record Theorem on the Literal 3D Coulomb Potential:**
    For every odd `M ≥ 3`, `n = 2M + 1` signed point charges in `ℝ³` produce `3M² - 3M + 3`
    pairwise distinct strictly nondegenerate 3D Coulomb equilibria, strictly exceeding `3×`
    Kintali's `(n - 2)² / 4` bound (`4 * N = 3 * (n - 2)² + 9`). -/
theorem coulomb_signed_quadratic_beats_3x_kintali (M : ℕ) (hM : 3 ≤ M) (hodd : Odd M) :
    ∃ (a : Fin (chargeCount M) → Fin 3 → ℝ) (q : Fin (chargeCount M) → ℝ)
      (pts : Fin (critCount M) → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin (critCount M), IsNondegenerateCoulombEq a q (pts k)) ∧
      4 * critCount M = 3 * (chargeCount M - 2) ^ 2 + 9 := by
  obtain ⟨a, q, pts, hinj, hnd⟩ := coulomb_signed_quadratic_equilibria M hM hodd
  exact ⟨a, q, pts, hinj, hnd, strictly_beats_three_times_kintali M (by omega)⟩

/-- **ABK Linear-Slope Overtake Theorem on the Literal 3D Coulomb Potential:**
    For every odd `M ≥ 9` (`n = 2M + 1 ≥ 19`), `n` signed point charges in `ℝ³` produce
    `3M² - 3M + 3 > 10 n` pairwise distinct strictly nondegenerate 3D Coulomb equilibria. -/
theorem coulomb_signed_quadratic_beats_abk (M : ℕ) (hM : 9 ≤ M) (hodd : Odd M) :
    ∃ (a : Fin (chargeCount M) → Fin 3 → ℝ) (q : Fin (chargeCount M) → ℝ)
      (pts : Fin (critCount M) → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin (critCount M), IsNondegenerateCoulombEq a q (pts k)) ∧
      critCount M > 10 * chargeCount M := by
  obtain ⟨a, q, pts, hinj, hnd⟩ := coulomb_signed_quadratic_equilibria M (by omega) hodd
  exact ⟨a, q, pts, hinj, hnd, beats_abk_10n_all_ge_9 M hM⟩

/-- Helper: adding a single distant unit charge (`q = 1`) at `R • e3` preserves any finite
    family of pairwise distinct strictly nondegenerate 3D Coulomb equilibria! -/
private lemma coulomb_add_one_distant_charge {n N : ℕ}
    (a₀ : Fin n → Fin 3 → ℝ) (q₀ : Fin n → ℝ) (p₀ : Fin N → Fin 3 → ℝ)
    (hinj : Function.Injective p₀)
    (hnd : ∀ k : Fin N, IsNondegenerateCoulombEq a₀ q₀ (p₀ k)) :
    ∃ (a : Fin (n + 1) → Fin 3 → ℝ) (q : Fin (n + 1) → ℝ) (pts : Fin N → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin N, IsNondegenerateCoulombEq a q (pts k)) := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨Fin.snoc a₀ (0 : Fin 3 → ℝ), Fin.snoc q₀ (1 : ℝ), fun k => Fin.elim0 k,
      fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN
  let k0 : Fin N := ⟨0, hN_pos⟩
  -- For each `k : Fin N`, choose `ρ_max k > 0` isolating `p₀ k` both from other equilibria AND from all charges `a₀ j`!
  let sepEq (k : Fin N) : ℝ :=
    Finset.inf' Finset.univ ⟨k0, Finset.mem_univ k0⟩
      (fun j => if j = k then (1 : ℝ) else dist (p₀ k) (p₀ j))
  have hsepEq_pos : ∀ k : Fin N, 0 < sepEq k := by
    intro k; dsimp only [sepEq]; refine (Finset.lt_inf'_iff (H := ⟨k0, Finset.mem_univ k0⟩)).mpr fun j _ => ?_
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]; exact dist_pos.mpr (fun h => hjk (hinj h.symm))
  have hsepEq_le1 : ∀ k : Fin N, sepEq k ≤ 1 := fun k => by
    have h := Finset.inf'_le (f := fun j => if j = k then (1 : ℝ) else dist (p₀ k) (p₀ j)) (Finset.mem_univ k)
    simpa [sepEq] using h
  have hsepEq_dist : ∀ k j : Fin N, j ≠ k → sepEq k ≤ dist (p₀ k) (p₀ j) := fun k j hjk => by
    have h := Finset.inf'_le (f := fun j => if j = k then (1 : ℝ) else dist (p₀ k) (p₀ j)) (Finset.mem_univ j)
    simpa [sepEq, hjk] using h
  have hsepCh_ex : ∀ k : Fin N, ∃ r : ℝ, 0 < r ∧ ∀ j : Fin n, ∀ z ∈ Metric.closedBall (p₀ k) r, z ≠ a₀ j := by
    intro k
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, zero_lt_one, fun j => Fin.elim0 j⟩
    · let j0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      let r : ℝ := Finset.inf' Finset.univ ⟨j0, Finset.mem_univ j0⟩ (fun j => dist (p₀ k) (a₀ j)) / 2
      have hr_pos : 0 < r := by
        dsimp only [r]; apply half_pos
        exact (Finset.lt_inf'_iff (H := ⟨j0, Finset.mem_univ j0⟩)).mpr fun j _ =>
          dist_pos.mpr ((hnd k).1.1 j)
      refine ⟨r, hr_pos, fun j z hz heq => ?_⟩
      have h1 : dist z (p₀ k) ≤ r := Metric.mem_closedBall.mp hz
      have h2 : 2 * r ≤ dist (p₀ k) (a₀ j) := by
        dsimp only [r]
        have := Finset.inf'_le (f := fun j => dist (p₀ k) (a₀ j)) (Finset.mem_univ j)
        linarith
      rw [heq, dist_comm] at h1; linarith
  choose rCh hrCh_pos hrCh_ne using hsepCh_ex
  -- Continuity of `coulombPotentialHess a₀ q₀` at `p₀ k`:
  have hhess_cont : ∀ k : Fin N, ∀ i l : Fin 3,
      ContinuousAt (fun z => coulombPotentialHess a₀ q₀ z i l) (p₀ k) := by
    intro k i l
    unfold coulombPotentialHess; simp only [Matrix.of_apply]
    have hterm : ∀ j : Fin n, ContinuousAt (fun z => q₀ j * coulombKernelHess (a₀ j) z i l) (p₀ k) := by
      intro j
      unfold coulombKernelHess dist3 sqDist3
      have hne : p₀ k ≠ a₀ j := (hnd k).1.1 j
      have hd_pos : 0 < Real.sqrt ((p₀ k 0 - a₀ j 0) ^ 2 + (p₀ k 1 - a₀ j 1) ^ 2 + (p₀ k 2 - a₀ j 2) ^ 2) :=
        dist3_pos_of_ne hne
      have hsq : Continuous (fun z : Fin 3 → ℝ =>
          (z 0 - a₀ j 0) ^ 2 + (z 1 - a₀ j 1) ^ 2 + (z 2 - a₀ j 2) ^ 2) :=
        ((((continuous_apply 0).sub continuous_const).pow 2).add
          (((continuous_apply 1).sub continuous_const).pow 2)).add
          (((continuous_apply 2).sub continuous_const).pow 2)
      have hprod : Continuous (fun z : Fin 3 → ℝ => 3 * (z i - a₀ j i) * (z l - a₀ j l)) :=
        (continuous_const.mul ((continuous_apply i).sub continuous_const)).mul
          ((continuous_apply l).sub continuous_const)
      have hnum : ContinuousAt (fun z : Fin 3 → ℝ =>
          3 * (z i - a₀ j i) * (z l - a₀ j l) -
            if i = l then (z 0 - a₀ j 0) ^ 2 + (z 1 - a₀ j 1) ^ 2 + (z 2 - a₀ j 2) ^ 2 else 0) (p₀ k) := by
        by_cases hil : i = l
        · have hfn : (fun z : Fin 3 → ℝ =>
              3 * (z i - a₀ j i) * (z l - a₀ j l) -
                if i = l then (z 0 - a₀ j 0) ^ 2 + (z 1 - a₀ j 1) ^ 2 + (z 2 - a₀ j 2) ^ 2 else 0) =
              (fun z : Fin 3 → ℝ => 3 * (z i - a₀ j i) * (z l - a₀ j l) -
                ((z 0 - a₀ j 0) ^ 2 + (z 1 - a₀ j 1) ^ 2 + (z 2 - a₀ j 2) ^ 2)) := by
            ext z; rw [if_pos hil]
          rw [hfn]; exact (hprod.sub hsq).continuousAt
        · have hfn : (fun z : Fin 3 → ℝ =>
              3 * (z i - a₀ j i) * (z l - a₀ j l) -
                if i = l then (z 0 - a₀ j 0) ^ 2 + (z 1 - a₀ j 1) ^ 2 + (z 2 - a₀ j 2) ^ 2 else 0) =
              (fun z : Fin 3 → ℝ => 3 * (z i - a₀ j i) * (z l - a₀ j l) - 0) := by
            ext z; rw [if_neg hil]
          rw [hfn]; exact (hprod.sub continuous_const).continuousAt
      have hden : ContinuousAt (fun z : Fin 3 → ℝ =>
          (Real.sqrt ((z 0 - a₀ j 0) ^ 2 + (z 1 - a₀ j 1) ^ 2 + (z 2 - a₀ j 2) ^ 2)) ^ 5) (p₀ k) :=
        ((Real.continuous_sqrt.comp hsq).pow 5).continuousAt
      exact continuousAt_const.mul (hnum.div hden (pow_ne_zero 5 (ne_of_gt hd_pos)))
    exact Finset.induction_on (Finset.univ : Finset (Fin n))
      (by simpa using continuousAt_const)
      (fun a s ha ih => by
        have hfn : (fun z => ∑ j ∈ insert a s, q₀ j * coulombKernelHess (a₀ j) z i l) =
            (fun z => q₀ a * coulombKernelHess (a₀ a) z i l + ∑ j ∈ s, q₀ j * coulombKernelHess (a₀ j) z i l) := by
          ext z; exact Finset.sum_insert ha
        rw [hfn]; exact (hterm a).add ih)
  -- Apply `smooth_banach_persistence_local` at each `p₀ k`:
  have hloc : ∀ k : Fin N,
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ min (sepEq k / 3) (rCh k) ∧
        ∃ δ : ℝ, 0 < δ ∧
          ∀ (E : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (JE : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
            (∀ z ∈ Metric.closedBall (p₀ k) ρ, ∀ i l : Fin 3,
              HasDerivAt (fun s => E (Function.update z l s) i) (JE z i l) (z l)) →
            (∀ i : Fin 3, |E (p₀ k) i| ≤ δ) →
            (∀ z ∈ Metric.closedBall (p₀ k) ρ, ∀ i l : Fin 3, |JE z i l| ≤ δ) →
            ∃ u ∈ Metric.closedBall (p₀ k) ρ,
              (∀ i : Fin 3, coulombPotentialGrad a₀ q₀ u i + E u i = 0) ∧
              Matrix.det (coulombPotentialHess a₀ q₀ u + JE u) ≠ 0 := by
    intro k
    have hrm : 0 < min (sepEq k / 3) (rCh k) := lt_min (by linarith [hsepEq_pos k]) (hrCh_pos k)
    exact smooth_banach_persistence_local
      (G := coulombPotentialGrad a₀ q₀) (JG := coulombPotentialHess a₀ q₀)
      (p₀ := p₀ k) (ρ_max := min (sepEq k / 3) (rCh k)) hrm
      (fun i => by rw [← grad3D_coulombPotential a₀ q₀ (hnd k).1.1 i]; exact (hnd k).1.2 i)
      (by rw [← hess3D_coulombPotential a₀ q₀ (hnd k).1.1]; exact (hnd k).2)
      (fun z hz i l => hasDerivAt_coulombPotentialGrad a₀ q₀
        (fun j => hrCh_ne k j z (Metric.closedBall_subset_closedBall (min_le_right _ _) hz)) i l)
      (hhess_cont k)
  choose ρ hρ_pos hρ_le hδ_ex using hloc
  choose δ hδ_pos hpersist using hδ_ex
  let ε : ℝ := Finset.inf' Finset.univ ⟨k0, Finset.mem_univ k0⟩ δ
  have hε_pos : 0 < ε :=
    (Finset.lt_inf'_iff (H := ⟨k0, Finset.mem_univ k0⟩)).mpr fun k _ => hδ_pos k
  have hε_le : ∀ k : Fin N, ε ≤ δ k := fun k => Finset.inf'_le (f := δ) (Finset.mem_univ k)
  let B : ℝ := Finset.sup' Finset.univ ⟨k0, Finset.mem_univ k0⟩ (fun k => dist (p₀ k) 0) + 1
  have hB_pos : 0 < B := by
    have h0 : 0 ≤ dist (p₀ k0) 0 := dist_nonneg
    have hle := Finset.le_sup' (f := fun k => dist (p₀ k) 0) (Finset.mem_univ k0)
    dsimp only [B]; linarith
  have hball_sub : ∀ k : Fin N, Metric.closedBall (p₀ k) (ρ k) ⊆ Metric.closedBall (0 : Fin 3 → ℝ) B := by
    intro k z hz; rw [Metric.mem_closedBall] at hz ⊢
    have hpk : dist (p₀ k) 0 ≤ B - 1 := by
      dsimp only [B]; linarith [Finset.le_sup' (f := fun j => dist (p₀ j) 0) (Finset.mem_univ k)]
    have hρ1 : ρ k ≤ 1 := by linarith [le_trans (hρ_le k) (min_le_left _ _), hsepEq_le1 k]
    exact le_trans (dist_triangle z (p₀ k) 0) (by linarith)
  -- Place the extra unit charge at `c_pad := R • e3` with `R` huge enough that `|∇(1/‖z - c_pad‖)|, |Hess| ≤ ε`!
  let R : ℝ := max (2 * B + 2) (2 * B + 4 / ε + 4)
  have hR_ge : 2 * B + 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  let c_pad : Fin 3 → ℝ := R • e3
  let a : Fin (n + 1) → Fin 3 → ℝ := Fin.snoc a₀ c_pad
  let q : Fin (n + 1) → ℝ := Fin.snoc q₀ (1 : ℝ)
  -- On `closedBall 0 B`, `dist3 z c_pad ≥ R - B ≥ max 2 (4 / ε + 2)`, so `|grad| ≤ 1/d² ≤ ε` and `|hess| ≤ 4/d³ ≤ ε`!
  have hd_ge : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, R - B ≤ dist3 z c_pad := by
    intro z hz
    have hz2 : |z 2| ≤ B := le_trans (by simpa [Real.dist_eq] using dist_le_pi_dist z 0 2) (Metric.mem_closedBall.mp hz)
    have hsub : R - B ≤ c_pad 2 - z 2 := by
      have hc2 : c_pad 2 = R := by simp [c_pad, e3]
      linarith [(abs_le.mp hz2).2]
    have hsq : (R - B) ^ 2 ≤ sqDist3 z c_pad := by
      unfold sqDist3
      have h1 : (R - B) ^ 2 ≤ (z 2 - c_pad 2) ^ 2 := by nlinarith [hsub, hR_ge, hB_pos]
      nlinarith [sq_nonneg (z 0 - c_pad 0), sq_nonneg (z 1 - c_pad 1)]
    calc R - B = Real.sqrt ((R - B) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (sqDist3 z c_pad) := Real.sqrt_le_sqrt hsq
  have hne_pad : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, z ≠ c_pad := by
    intro z hz heq
    have h := hd_ge z hz
    rw [heq] at h
    have h0 : dist3 c_pad c_pad = 0 := by unfold dist3 sqDist3; simp
    rw [h0] at h; linarith
  have hR_B_ge2 : 2 ≤ R - B := by linarith
  have hR_B_ge_eps : 4 / ε ≤ R - B := by
    have h := le_max_right (2 * B + 2) (2 * B + 4 / ε + 4)
    dsimp only [R] at *; linarith
  have hgrad_pad_le : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i : Fin 3,
      |coulombKernelGrad c_pad z i| ≤ ε := by
    intro z hz i
    have hd : R - B ≤ dist3 z c_pad := hd_ge z hz
    have hd_pos : 0 < dist3 z c_pad := by linarith
    have hcoord : |z i - c_pad i| ≤ dist3 z c_pad := by
      have hsq : (z i - c_pad i) ^ 2 ≤ sqDist3 z c_pad := by
        unfold sqDist3
        match i with
        | 0 => nlinarith [sq_nonneg (z 1 - c_pad 1), sq_nonneg (z 2 - c_pad 2)]
        | 1 => nlinarith [sq_nonneg (z 0 - c_pad 0), sq_nonneg (z 2 - c_pad 2)]
        | 2 => nlinarith [sq_nonneg (z 0 - c_pad 0), sq_nonneg (z 1 - c_pad 1)]
      calc |z i - c_pad i| = Real.sqrt ((z i - c_pad i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (sqDist3 z c_pad) := Real.sqrt_le_sqrt hsq
    unfold coulombKernelGrad
    rw [abs_div, abs_neg, abs_of_pos (pow_pos hd_pos 3)]
    calc |z i - c_pad i| / (dist3 z c_pad) ^ 3
        ≤ dist3 z c_pad / (dist3 z c_pad) ^ 3 := div_le_div_of_nonneg_right hcoord (by positivity)
      _ = 1 / (dist3 z c_pad) ^ 2 := by field_simp [ne_of_gt hd_pos]
      _ ≤ 1 / (dist3 z c_pad) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) hd_pos]; nlinarith
      _ ≤ ε := by
          rw [div_le_iff₀ hd_pos]
          have h4 : 4 / ε ≤ dist3 z c_pad := le_trans hR_B_ge_eps hd
          rw [div_le_iff₀ hε_pos] at h4; linarith
  have hhess_pad_le : ∀ z ∈ Metric.closedBall (0 : Fin 3 → ℝ) B, ∀ i l : Fin 3,
      |coulombKernelHess c_pad z i l| ≤ ε := by
    intro z hz i l
    have hd : R - B ≤ dist3 z c_pad := hd_ge z hz
    have hd_pos : 0 < dist3 z c_pad := by linarith
    have hcoord : ∀ m : Fin 3, |z m - c_pad m| ≤ dist3 z c_pad := by
      intro m
      have hsq : (z m - c_pad m) ^ 2 ≤ sqDist3 z c_pad := by
        unfold sqDist3
        match m with
        | 0 => nlinarith [sq_nonneg (z 1 - c_pad 1), sq_nonneg (z 2 - c_pad 2)]
        | 1 => nlinarith [sq_nonneg (z 0 - c_pad 0), sq_nonneg (z 2 - c_pad 2)]
        | 2 => nlinarith [sq_nonneg (z 0 - c_pad 0), sq_nonneg (z 1 - c_pad 1)]
      calc |z m - c_pad m| = Real.sqrt ((z m - c_pad m) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (sqDist3 z c_pad) := Real.sqrt_le_sqrt hsq
    unfold coulombKernelHess
    rw [abs_div, abs_of_pos (pow_pos hd_pos 5)]
    have hnum : |3 * (z i - c_pad i) * (z l - c_pad l) - if i = l then sqDist3 z c_pad else 0| ≤
        4 * (dist3 z c_pad) ^ 2 := by
      have h1 : |3 * (z i - c_pad i) * (z l - c_pad l)| ≤ 3 * (dist3 z c_pad) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have := mul_le_mul (hcoord i) (hcoord l) (abs_nonneg _) (le_of_lt hd_pos)
        nlinarith
      have h2 : |if i = l then sqDist3 z c_pad else 0| ≤ (dist3 z c_pad) ^ 2 := by
        split_ifs
        · rw [abs_of_nonneg (sqDist3_nonneg z c_pad)]; exact le_of_eq (Real.sq_sqrt (sqDist3_nonneg z c_pad)).symm
        · rw [abs_zero]; positivity
      exact le_trans (abs_sub _ _) (by linarith)
    calc |3 * (z i - c_pad i) * (z l - c_pad l) - if i = l then sqDist3 z c_pad else 0| / (dist3 z c_pad) ^ 5
        ≤ 4 * (dist3 z c_pad) ^ 2 / (dist3 z c_pad) ^ 5 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = 4 / (dist3 z c_pad) ^ 3 := by field_simp [ne_of_gt hd_pos]
      _ ≤ 4 / (dist3 z c_pad) := by
          rw [div_le_div_iff₀ (pow_pos hd_pos 3) hd_pos]; nlinarith [sq_nonneg (dist3 z c_pad)]
      _ ≤ ε := by
          rw [div_le_iff₀ hd_pos]
          have h4 : 4 / ε ≤ dist3 z c_pad := le_trans hR_B_ge_eps hd
          rw [div_le_iff₀ hε_pos] at h4; linarith
  -- Persist all `N` equilibria onto `(a, q)`!
  have hpts_ex : ∀ k : Fin N, ∃ u ∈ Metric.closedBall (p₀ k) (ρ k),
      IsNondegenerateCoulombEq a q u := by
    intro k
    let E (x : Fin 3 → ℝ) (i : Fin 3) : ℝ := coulombKernelGrad c_pad x i
    let JE (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i l => coulombKernelHess c_pad x i l
    obtain ⟨u, hu_mem, hu_g, hu_h⟩ := hpersist k E JE
      (fun z hz i l => hasDerivAt_coulombKernelGrad (hne_pad z (hball_sub k hz)) i l)
      (fun i => le_trans (hgrad_pad_le (p₀ k) (hball_sub k (Metric.mem_closedBall_self (le_of_lt (hρ_pos k)))) i) (hε_le k))
      (fun z hz i l => le_trans (hhess_pad_le z (hball_sub k hz) i l) (hε_le k))
    have hu_ne : ∀ j : Fin (n + 1), u ≠ a j := by
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [a, Fin.snoc_last]; exact hne_pad u (hball_sub k hu_mem)
      · simp only [a, Fin.snoc_castSucc]
        exact hrCh_ne k j' u (Metric.closedBall_subset_closedBall (le_trans (hρ_le k) (min_le_right _ _)) hu_mem)
    refine ⟨u, hu_mem, ⟨hu_ne, fun i => ?_⟩, ?_⟩
    · rw [grad3D_coulombPotential a q hu_ne i]
      unfold coulombPotentialGrad
      rw [Fin.sum_univ_castSucc]
      simp only [a, q, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      exact hu_g i
    · rw [hess3D_coulombPotential a q hu_ne]
      have hmat : coulombPotentialHess a q u = coulombPotentialHess a₀ q₀ u + JE u := by
        ext i l; unfold coulombPotentialHess; dsimp only [JE]
        simp only [Matrix.add_apply, Matrix.of_apply]
        rw [Fin.sum_univ_castSucc]
        simp only [a, q, Fin.snoc_castSucc, Fin.snoc_last, one_mul]
      rwa [hmat]
  choose pts hpts_mem hpts_nd using hpts_ex
  refine ⟨a, q, pts, ?_, hpts_nd⟩
  intro k₁ k₂ heq
  by_contra hne
  have hdist_pos : 0 < dist (p₀ k₁) (p₀ k₂) := dist_pos.mpr (fun h => hne (hinj h))
  have h1 : dist (pts k₁) (p₀ k₁) ≤ sepEq k₁ / 3 :=
    le_trans (Metric.mem_closedBall.mp (hpts_mem k₁)) (le_trans (hρ_le k₁) (min_le_left _ _))
  have h2 : dist (pts k₂) (p₀ k₂) ≤ sepEq k₂ / 3 :=
    le_trans (Metric.mem_closedBall.mp (hpts_mem k₂)) (le_trans (hρ_le k₂) (min_le_left _ _))
  have hs1 : sepEq k₁ ≤ dist (p₀ k₁) (p₀ k₂) := hsepEq_dist k₁ k₂ (Ne.symm hne)
  have hs2 : sepEq k₂ ≤ dist (p₀ k₁) (p₀ k₂) := by rw [dist_comm]; exact hsepEq_dist k₂ k₁ hne
  have htri : dist (p₀ k₁) (p₀ k₂) ≤ dist (p₀ k₁) (pts k₁) + dist (pts k₂) (p₀ k₂) := by
    rw [← heq]; exact dist_triangle (p₀ k₁) (pts k₁) (p₀ k₂)
  rw [dist_comm (p₀ k₁) (pts k₁)] at htri
  linarith

/-- Helper: adding `d` distant unit charges preserves any finite family of strictly nondegenerate
    3D Coulomb equilibria! -/
private lemma coulomb_pad_distant_charges {n N : ℕ} (d : ℕ)
    (a₀ : Fin n → Fin 3 → ℝ) (q₀ : Fin n → ℝ) (p₀ : Fin N → Fin 3 → ℝ)
    (hinj : Function.Injective p₀)
    (hnd : ∀ k : Fin N, IsNondegenerateCoulombEq a₀ q₀ (p₀ k)) :
    ∃ (a : Fin (n + d) → Fin 3 → ℝ) (q : Fin (n + d) → ℝ) (pts : Fin N → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin N, IsNondegenerateCoulombEq a q (pts k)) := by
  induction d with
  | zero => exact ⟨a₀, q₀, p₀, hinj, hnd⟩
  | succ d ih =>
    obtain ⟨a₁, q₁, p₁, hinj₁, hnd₁⟩ := ih
    exact coulomb_add_one_distant_charge a₁ q₁ p₁ hinj₁ hnd₁

/-- **All-`n` End-to-End 3D Coulomb Theorem (`coulomb_signed_quadratic_all_n`):**
    For EVERY integer `n ≥ 7`, there exist `n` signed point charges `(a, q)` in `ℝ³`
    whose literal 3D Coulomb potential `coulombPotential a q` admits `bestLowerBound n`
    pairwise distinct strictly nondegenerate 3D equilibria (with `bestLowerBound n / n² → 3/4`
    by `asymptotic_constant_tendsto`)! -/
theorem coulomb_signed_quadratic_all_n (n : ℕ) (hn : 7 ≤ n) :
    ∃ (a : Fin n → Fin 3 → ℝ) (q : Fin n → ℝ) (pts : Fin (bestLowerBound n) → Fin 3 → ℝ),
      Function.Injective pts ∧
      (∀ k : Fin (bestLowerBound n), IsNondegenerateCoulombEq a q (pts k)) := by
  let M : ℕ := bestOddM n
  have hM3 : 3 ≤ M := bestOddM_ge_3 n hn
  have hModd : Odd M := bestOddM_odd n hn
  have hle : chargeCount M ≤ n := chargeCount_bestOddM_le n hn
  have hlb : bestLowerBound n = critCount M := by
    unfold bestLowerBound; simp only [show ¬(n < 7) by omega, ↓reduceIte]; rfl
  obtain ⟨a₀, q₀, p₀, hinj₀, hnd₀⟩ := coulomb_signed_quadratic_equilibria M hM3 hModd
  obtain ⟨a₁, q₁, p₁, hinj₁, hnd₁⟩ := coulomb_pad_distant_charges (n - chargeCount M) a₀ q₀ p₀ hinj₀ hnd₀
  have hcard : chargeCount M + (n - chargeCount M) = n := Nat.add_sub_of_le hle
  let e : Fin n ≃ Fin (chargeCount M + (n - chargeCount M)) := finCongr hcard.symm
  let a : Fin n → Fin 3 → ℝ := fun j => a₁ (e j)
  let q : Fin n → ℝ := fun j => q₁ (e j)
  let pts : Fin (bestLowerBound n) → Fin 3 → ℝ := fun k => p₁ (finCongr hlb k)
  have hpot_eq : coulombPotential a q = coulombPotential a₁ q₁ := by
    ext x; unfold coulombPotential
    exact Equiv.sum_comp e (fun j => q₁ j * coulombKernel (a₁ j) x)
  refine ⟨a, q, pts, hinj₁.comp (finCongr hlb).injective, fun k => ?_⟩
  have hnd_k := hnd₁ (finCongr hlb k)
  refine ⟨⟨fun j => hnd_k.1.1 (e j), fun i => ?_⟩, ?_⟩
  · rw [hpot_eq]; exact hnd_k.1.2 i
  · rw [hpot_eq]; exact hnd_k.2

end MaxwellSigned

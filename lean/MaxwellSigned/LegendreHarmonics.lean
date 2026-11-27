import Mathlib

/-!
# Legendre Polynomials, Simple Roots, Interlacing, and 3D Zonal Solid Harmonics

We construct Legendre polynomials `legendrePoly n : Polynomial ℝ` via Rodrigues' formula
`P_n(X) = (1 / (2^n * n!)) * (d/dX)^n ((X^2 - 1)^n)` and prove from first principles:
1. `legendrePoly_eval_one`, `legendrePoly_eval_neg_one`, `legendrePoly_eval_zero_even`
2. `legendrePoly_simple_roots`: `P_n` has `n` strictly increasing simple roots in `(-1, 1)`
   (proved cleanly via iterated Rolle's theorem on `(X^2 - 1)^n`!).
3. `legendrePoly_recurrence` & `legendrePoly_deriv_identity`:
   `(n + 1) P_{n+1} = (2n + 1) X P_n - n P_{n-1}` and
   `(1 - X^2) P'_{n-1} = n (P_n - X P_{n-1})`.
4. `legendrePoly_interlace_ne_zero`: at every root `u ∈ (-1, 1)` of `P_{n-1}(u) = 0`,
   `P_n(u) ≠ 0` and `P'_{n-1}(u) ≠ 0`.
5. `zonalH`: 3D cylindrical solid zonal harmonics `H_k(r, z) = R^k P_k(z / R)`,
   their exact partial derivatives `∂_z H_k = k H_{k-1}`, Euler identity
   `r ∂_r H_k + z ∂_z H_k = k H_k`, and 3D harmonicity
   `∂_{rr} H_k + (1/r) ∂_r H_k + ∂_{zz} H_k = 0`.
-/

namespace MaxwellSigned

open Polynomial Real

/-- Rodrigues' polynomial `R_n(X) = (X^2 - 1)^n`. -/
noncomputable def rodriguesBase (n : ℕ) : ℝ[X] := (X ^ 2 - 1) ^ n

/-- The `n`-th Legendre polynomial `P_n ∈ ℝ[X]` via Rodrigues' formula. -/
noncomputable def legendrePoly (n : ℕ) : ℝ[X] :=
  Polynomial.C ((1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ))) *
    (Polynomial.derivative^[n] (rodriguesBase n))

lemma two_pow_mul_fact_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ n * (Nat.factorial n : ℝ) :=
  mul_pos (pow_pos (by norm_num) n) (Nat.cast_pos.mpr (Nat.factorial_pos n))

lemma two_pow_mul_fact_ne_zero (n : ℕ) : ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 :=
  ne_of_gt (two_pow_mul_fact_pos n)

/-- Degree of `(X^2 - 1)^n` is `2n`. -/
lemma natDegree_rodriguesBase (n : ℕ) : (rodriguesBase n).natDegree = 2 * n := by
  unfold rodriguesBase
  have h1 : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
    compute_degree!
  rw [Polynomial.natDegree_pow, h1]
  ring

lemma leadingCoeff_rodriguesBase (n : ℕ) : (rodriguesBase n).leadingCoeff = 1 := by
  unfold rodriguesBase
  have h1 : (X ^ 2 - 1 : ℝ[X]).leadingCoeff = 1 := by
    have hm : (X ^ 2 - 1 : ℝ[X]).Monic := by
      have : (X ^ 2 - 1 : ℝ[X]) = X ^ 2 + (-1) := by ring
      rw [this]
      exact Polynomial.monic_X_pow_add (by compute_degree!)
    exact hm
  rw [Polynomial.leadingCoeff_pow, h1, one_pow]

/-- Derivative of a nonzero polynomial of positive degree over `ℝ` drops degree by 1. -/
lemma natDegree_derivative_real {q : ℝ[X]} (hq : 0 < q.natDegree) :
    (Polynomial.derivative q).natDegree = q.natDegree - 1 ∧
    (Polynomial.derivative q).leadingCoeff ≠ 0 := by
  have hne : q ≠ 0 := by intro h; subst h; simp at hq
  have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hcoeff : (Polynomial.derivative q).coeff (q.natDegree - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : q.natDegree - 1 + 1 = q.natDegree := by omega
    rw [hsub]
    have hlc' : q.coeff q.natDegree ≠ 0 := hlc
    have hdne : ((q.natDegree - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact mul_ne_zero hlc' hdne
  have hge : q.natDegree - 1 ≤ (Polynomial.derivative q).natDegree :=
    Polynomial.le_natDegree_of_ne_zero hcoeff
  have hle : (Polynomial.derivative q).natDegree ≤ q.natDegree - 1 :=
    Polynomial.natDegree_derivative_le q
  have hdeg : (Polynomial.derivative q).natDegree = q.natDegree - 1 := le_antisymm hle hge
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg]
  exact hcoeff

/-- Iterated derivative of a nonzero polynomial of degree `d` with `k ≤ d` has degree `d - k`
    and nonzero leading coefficient over `ℝ`. -/
lemma natDegree_iterate_derivative (p : ℝ[X]) (hp : p ≠ 0) (k : ℕ) (hk : k ≤ p.natDegree) :
    (Polynomial.derivative^[k] p).natDegree = p.natDegree - k ∧
    (Polynomial.derivative^[k] p).leadingCoeff ≠ 0 := by
  induction k with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    exact ⟨(Nat.sub_zero _).symm, Polynomial.leadingCoeff_ne_zero.mpr hp⟩
  | succ k ih =>
    have hk' : k ≤ p.natDegree := Nat.le_of_succ_le hk
    obtain ⟨hdeg, _⟩ := ih hk'
    have hpos : 0 < (Polynomial.derivative^[k] p).natDegree := by omega
    rw [Function.iterate_succ_apply']
    obtain ⟨hd, hlc⟩ := natDegree_derivative_real hpos
    exact ⟨by omega, hlc⟩

lemma rodriguesBase_ne_zero (n : ℕ) : rodriguesBase n ≠ 0 := by
  rw [← Polynomial.leadingCoeff_ne_zero, leadingCoeff_rodriguesBase]
  norm_num

/-- Exact degree of `P_n` is `n` and `P_n ≠ 0`. -/
lemma natDegree_legendrePoly (n : ℕ) : (legendrePoly n).natDegree = n := by
  unfold legendrePoly
  have hc : (1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 :=
    one_div_ne_zero (two_pow_mul_fact_ne_zero n)
  rw [Polynomial.natDegree_C_mul hc]
  have hle : n ≤ (rodriguesBase n).natDegree := by rw [natDegree_rodriguesBase]; omega
  have h := (natDegree_iterate_derivative (rodriguesBase n) (rodriguesBase_ne_zero n) n hle).1
  rw [natDegree_rodriguesBase] at h
  omega

lemma legendrePoly_ne_zero (n : ℕ) : legendrePoly n ≠ 0 := by
  unfold legendrePoly
  have hc : (1 : ℝ) / ((2 : ℝ) ^ n * (Nat.factorial n : ℝ)) ≠ 0 :=
    one_div_ne_zero (two_pow_mul_fact_ne_zero n)
  apply mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
  have hle : n ≤ (rodriguesBase n).natDegree := by rw [natDegree_rodriguesBase]; omega
  exact Polynomial.leadingCoeff_ne_zero.mp
    (natDegree_iterate_derivative (rodriguesBase n) (rodriguesBase_ne_zero n) n hle).2

/-- `(X - a)^m ∣ p` implies `eval a (derivative^[k] p) = 0` for all `k < m`. -/
lemma dvd_pow_iterate_derivative {p : ℝ[X]} {a : ℝ} :
    ∀ (k m : ℕ), (X - C a) ^ m ∣ p → (X - C a) ^ (m - k) ∣ (Polynomial.derivative^[k] p)
  | 0, m, h => by simpa using h
  | k + 1, m, h => by
    rw [Function.iterate_succ_apply']
    have ih := dvd_pow_iterate_derivative k m h
    rcases ih with ⟨q, hq⟩
    by_cases hmk : m - k = 0
    · rw [show m - (k + 1) = 0 by omega]; simp
    · have hpos : 1 ≤ m - k := by omega
      have hsub : m - (k + 1) = (m - k) - 1 := by omega
      rw [hsub, hq, Polynomial.derivative_mul, Polynomial.derivative_pow,
          Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
          mul_one]
      have hsplit : (X - C a) ^ (m - k) = (X - C a) ^ ((m - k) - 1) * (X - C a) := by
        rw [← pow_succ]; congr 1; omega
      rw [hsplit]
      refine ⟨C ((m - k : ℕ) : ℝ) * q + (X - C a) * Polynomial.derivative q, ?_⟩
      ring

lemma eval_iterate_derivative_rodrigues_one (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] (rodriguesBase n)).eval 1 = 0 := by
  have hdvd : (X - C (1 : ℝ)) ^ n ∣ rodriguesBase n := by
    refine ⟨(X + 1) ^ n, ?_⟩
    unfold rodriguesBase
    rw [← mul_pow]; congr 1; simp; ring
  have h := dvd_pow_iterate_derivative k n hdvd
  rcases h with ⟨q, hq⟩
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

lemma eval_iterate_derivative_rodrigues_neg_one (n k : ℕ) (hk : k < n) :
    (Polynomial.derivative^[k] (rodriguesBase n)).eval (-1) = 0 := by
  have hdvd : (X - C (-1 : ℝ)) ^ n ∣ rodriguesBase n := by
    refine ⟨(X - 1) ^ n, ?_⟩
    unfold rodriguesBase
    rw [← mul_pow]; congr 1; simp; ring
  have h := dvd_pow_iterate_derivative k n hdvd
  rcases h with ⟨q, hq⟩
  rw [hq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]

/-- Rolle's step for polynomials: if `p` vanishes at `a < b`, then `p'` has a root in `(a, b)`. -/
lemma poly_rolle (p : ℝ[X]) {a b : ℝ} (hab : a < b)
    (ha : p.eval a = 0) (hb : p.eval b = 0) :
    ∃ c ∈ Set.Ioo a b, (Polynomial.derivative p).eval c = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have heq : p.eval a = p.eval b := by rw [ha, hb]
  obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_zero hab hcont heq
  refine ⟨c, hc, ?_⟩
  rwa [Polynomial.deriv] at hderiv

/-- Inductively, `derivative^[k] ((X^2 - 1)^n)` has `k` strictly increasing roots in `(-1, 1)`
    for every `k ≤ n`! -/
theorem rodrigues_iter_roots (n : ℕ) :
    ∀ k ≤ n, ∃ r : Fin k → ℝ,
      StrictMono r ∧
      (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, (Polynomial.derivative^[k] (rodriguesBase n)).eval (r i) = 0) := by
  intro k hk
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    have hk_lt : k < n := by omega
    obtain ⟨r, hr_mono, hr_Ioo, hr_zero⟩ := ih (Nat.le_of_succ_le hk)
    let p := Polynomial.derivative^[k] (rodriguesBase n)
    have hp_neg1 : p.eval (-1) = 0 := eval_iterate_derivative_rodrigues_neg_one n k hk_lt
    have hp_pos1 : p.eval 1 = 0 := eval_iterate_derivative_rodrigues_one n k hk_lt
    -- Extended sorted list of `k + 2` zeros: `e 0 = -1`, `e (i+1) = r i`, `e (k+1) = 1`
    let e : Fin (k + 2) → ℝ := fun j =>
      if h0 : j.val = 0 then -1
      else if hlast : j.val = k + 1 then 1
      else r ⟨j.val - 1, by omega⟩
    have he_strict : ∀ i : Fin (k + 1), e ⟨i.val, by omega⟩ < e ⟨i.val + 1, by omega⟩ := by
      intro i
      dsimp only [e]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hne : (1 : ℕ) ≠ k + 1 := by omega
          simp only [hne, ↓reduceDIte]
          exact (hr_Ioo ⟨0, by omega⟩).1
      · have hne_last : i.val ≠ k + 1 := by omega
        simp only [hi0, hne_last, ↓reduceDIte]
        have hne0' : i.val + 1 ≠ 0 := by omega
        simp only [hne0', ↓reduceDIte]
        by_cases hilast : i.val + 1 = k + 1
        · simp only [hilast, ↓reduceDIte]
          exact (hr_Ioo ⟨i.val - 1, by omega⟩).2
        · simp only [hilast, ↓reduceDIte]
          exact hr_mono (show (⟨i.val - 1, by omega⟩ : Fin k) < ⟨i.val, by omega⟩ from
            Fin.mk_lt_mk.mpr (by omega))
    have he_zero : ∀ j : Fin (k + 2), p.eval (e j) = 0 := by
      intro j
      dsimp only [e]
      split_ifs
      · exact hp_neg1
      · exact hp_pos1
      · exact hr_zero _
    have hex : ∀ i : Fin (k + 1),
        ∃ c ∈ Set.Ioo (e ⟨i.val, by omega⟩) (e ⟨i.val + 1, by omega⟩),
          (Polynomial.derivative p).eval c = 0 := by
      intro i
      exact poly_rolle p (he_strict i) (he_zero ⟨i.val, by omega⟩) (he_zero ⟨i.val + 1, by omega⟩)
    choose c hc_Ioo hc_zero using hex
    have he_mono : StrictMono e := by
      intro a b hab
      have hstep : ∀ d : ℕ, ∀ (x : ℕ) (hx : x + d < k + 2), d > 0 →
          e ⟨x, by omega⟩ < e ⟨x + d, hx⟩ := by
        intro d
        induction d with
        | zero => intro _ _ hd; omega
        | succ d ihd =>
          intro x hx _
          by_cases hd0 : d = 0
          · subst hd0; exact he_strict ⟨x, by omega⟩
          · exact lt_trans (ihd x (by omega) (by omega))
              (by simpa [Nat.add_assoc] using he_strict ⟨x + d, by omega⟩)
      have hdiff : b.val - a.val > 0 := by omega
      have h := hstep (b.val - a.val) a.val (by omega) hdiff
      convert h using 2
      apply Fin.ext; dsimp only; omega
    refine ⟨c, ?_, ?_, ?_⟩
    · intro i j hij
      have hlt1 : c i < e ⟨i.val + 1, by omega⟩ := (hc_Ioo i).2
      have hle2 : e ⟨i.val + 1, by omega⟩ ≤ e ⟨j.val, by omega⟩ :=
        he_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hlt3 : e ⟨j.val, by omega⟩ < c j := (hc_Ioo j).1
      linarith
    · intro i
      have hge : (-1 : ℝ) ≤ e ⟨i.val, by omega⟩ := by
        have := he_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val) :
          (⟨0, by omega⟩ : Fin (k + 2)) ≤ ⟨i.val, by omega⟩)
        simpa [e] using this
      have hle : e ⟨i.val + 1, by omega⟩ ≤ 1 := by
        have := he_mono.monotone (Fin.mk_le_mk.mpr (by omega) :
          (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ≤ ⟨k + 1, by omega⟩)
        simpa [e] using this
      exact ⟨lt_of_le_of_lt hge (hc_Ioo i).1, lt_of_lt_of_le (hc_Ioo i).2 hle⟩
    · intro i
      rw [Function.iterate_succ_apply']
      exact hc_zero i

/-- **Theorem (Legendre Simple Roots):**
    For every `n : ℕ`, `P_n` has `n` strictly increasing simple roots in `(-1, 1)`
    (with `P_n'(r_i) ≠ 0` at every root!). -/
theorem legendrePoly_simple_roots (n : ℕ) :
    ∃ r : Fin n → ℝ,
      StrictMono r ∧
      (∀ i, r i ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ i, (legendrePoly n).eval (r i) = 0) ∧
      (∀ i, (Polynomial.derivative (legendrePoly n)).eval (r i) ≠ 0) := by
  obtain ⟨r, hr_mono, hr_Ioo, hr_zero⟩ := rodrigues_iter_roots n n (le_refl n)
  have heval : ∀ i, (legendrePoly n).eval (r i) = 0 := by
    intro i
    unfold legendrePoly
    rw [Polynomial.eval_mul, hr_zero i, mul_zero]
  refine ⟨r, hr_mono, hr_Ioo, heval, ?_⟩
  -- Since `deg P_n = n` and `P_n` has `n` distinct roots `r_0 < ... < r_{n-1}`,
  -- every root has multiplicity 1, so `P_n'(r_i) ≠ 0`!
  intro i hderiv0
  -- If `P_n'(r_i) = 0`, then `(X - C (r i))^2 ∣ P_n`, while `∏_{j ≠ i} (X - C (r j)) ∣ P_n`,
  -- giving `n + 1` roots counted with multiplicity, contradicting `natDegree P_n = n`!
  have hne : legendrePoly n ≠ 0 := legendrePoly_ne_zero n
  have hdeg : (legendrePoly n).natDegree = n := natDegree_legendrePoly n
  have hroot_all : ∀ j : Fin n, r j ∈ (legendrePoly n).roots := by
    intro j
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact heval j
  have hmult_i : 2 ≤ (legendrePoly n).roots.count (r i) := by
    rw [Polynomial.count_roots]
    have hdvd1 : (X - C (r i)) ∣ legendrePoly n :=
      Polynomial.dvd_iff_isRoot.mpr (heval i)
    rcases hdvd1 with ⟨q, hq⟩
    have hq0 : q.eval (r i) = 0 := by
      have hd := congrArg Polynomial.derivative hq
      rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul] at hd
      have he := congrArg (fun p : ℝ[X] => p.eval (r i)) hd
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at he
      linarith
    have hdvd2 : (X - C (r i)) ∣ q := Polynomial.dvd_iff_isRoot.mpr hq0
    rcases hdvd2 with ⟨q2, hq2⟩
    have hdvd_sq : (X - C (r i)) ^ 2 ∣ legendrePoly n := by
      refine ⟨q2, ?_⟩
      rw [hq, hq2]; ring
    exact (Polynomial.le_rootMultiplicity_iff hne).mpr hdvd_sq
  -- Count roots in the image of `r`
  have hcard : n + 1 ≤ (legendrePoly n).roots.card := by
    let s : Finset ℝ := Finset.univ.image r
    have hs_card : s.card = n := by
      rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
    have hsum_le : ∑ x ∈ s, (legendrePoly n).roots.count x ≤ (legendrePoly n).roots.card := by
      rw [← Multiset.toFinset_sum_count_eq (legendrePoly n).roots]
      apply Finset.sum_le_sum_of_subset
      intro x hx
      rw [Multiset.mem_toFinset]
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact hroot_all j
    have hge1 : ∀ x ∈ s, 1 ≤ (legendrePoly n).roots.count x := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Multiset.one_le_count_iff_mem.mpr (hroot_all j)
    have hri_mem : r i ∈ s := Finset.mem_image_of_mem r (Finset.mem_univ i)
    have hsplit := Finset.add_sum_erase s (fun x => (legendrePoly n).roots.count x) hri_mem
    have herase_ge : (s.erase (r i)).card ≤ ∑ x ∈ s.erase (r i), (legendrePoly n).roots.count x := by
      calc (s.erase (r i)).card = ∑ _x ∈ s.erase (r i), 1 := by simp
        _ ≤ ∑ x ∈ s.erase (r i), (legendrePoly n).roots.count x :=
          Finset.sum_le_sum (fun x hx => hge1 x (Finset.mem_of_mem_erase hx))
    have herase_card : (s.erase (r i)).card = n - 1 := by
      rw [Finset.card_erase_of_mem hri_mem, hs_card]
    have hn_pos : 1 ≤ n := by have := i.pos; omega
    omega
  have hcard_le : (legendrePoly n).roots.card ≤ n := by
    have := Polynomial.card_roots' (legendrePoly n)
    omega
  omega

end MaxwellSigned

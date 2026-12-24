module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `q`-polynomials: composition, right division, separability, annihilators (worker `opus-wz-d3c`)

A `q`-polynomial over a field `K` of characteristic `p` (`q = p^e`, `e ≥ 1`) is a polynomial
`∑ c_i X^{q^i}`. They form a ring under addition and composition (the twisted polynomial ring
`K{τ}`, `τ = X^q`). This file provides, for use in `Proofs/InvariantIsogenousAux.lean`:

* `IsQPoly q P` and its closure properties (`IsQPoly.add`, `.sub`, `.comp`, ...);
* the normal form `IsQPoly.eq_qpoly` (`P = ∑_{i<N} P_{q^i} X^{q^i}`);
* additivity and `𝔽_q`-linearity of evaluation (`IsQPoly.eval_add`, `IsQPoly.eval_mul`);
* the derivative `IsQPoly.derivative` (`P' = P_1`), hence separability when `P_1 ≠ 0`;
* the `q`-th root of a `q`-polynomial without linear term (`IsQPoly.exists_root`, `K` perfect);
* the **right division algorithm** `IsQPoly.exists_rightDiv`: `B = C ∘ B₀ + R`, `deg R < deg B₀`;
* root counting `eq_zero_of_eval_roots`, and the annihilator lemma `exists_annihilating`:
  a finite kernel `ker B₀` stable under `Ψ` (`B₀ ∘ Ψ = C ∘ B₀`) is killed by some nonzero
  `∑ a_k Ψ^{∘k}`, `a ∈ 𝔽_q[T]` (Cayley-Hamilton).
-/

namespace WeakZilberPink.TwistedDiv

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- `P` is a `q`-polynomial: only the monomials `X^{q^i}` occur. -/
def IsQPoly (q : ℕ) (P : K[X]) : Prop := ∀ n, P.coeff n ≠ 0 → ∃ i, n = q ^ i

/-- The `q`-polynomial `∑_{m < N} c_m X^{q^m}` (same body as `Invariant.addPoly`). -/
def qpoly (q : ℕ) (c : ℕ → K) (N : ℕ) : K[X] :=
  ∑ m ∈ Finset.range N, C (c m) * X ^ (q ^ m)

section Basic

variable {q : ℕ}

theorem isQPoly_zero : IsQPoly q (0 : K[X]) := fun n h => absurd (coeff_zero n) h

theorem IsQPoly.add {P Q : K[X]} (hP : IsQPoly q P) (hQ : IsQPoly q Q) : IsQPoly q (P + Q) := by
  intro n hn
  rw [coeff_add] at hn
  by_cases h : P.coeff n = 0
  · rw [h, zero_add] at hn; exact hQ n hn
  · exact hP n h

theorem IsQPoly.neg {P : K[X]} (hP : IsQPoly q P) : IsQPoly q (-P) := by
  intro n hn
  rw [coeff_neg, neg_ne_zero] at hn
  exact hP n hn

theorem IsQPoly.sub {P Q : K[X]} (hP : IsQPoly q P) (hQ : IsQPoly q Q) : IsQPoly q (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg

theorem IsQPoly.C_mul {P : K[X]} (hP : IsQPoly q P) (a : K) : IsQPoly q (C a * P) := by
  intro n hn
  rw [coeff_C_mul] at hn
  exact hP n (right_ne_zero_of_mul hn)

theorem isQPoly_C_mul_X_pow (a : K) (i : ℕ) : IsQPoly q (C a * X ^ (q ^ i)) := by
  intro n hn
  rw [coeff_C_mul_X_pow] at hn
  split_ifs at hn with h
  · exact ⟨i, h⟩
  · exact absurd rfl hn

theorem isQPoly_sum {ι : Type*} (s : Finset ι) (P : ι → K[X]) (hP : ∀ i ∈ s, IsQPoly q (P i)) :
    IsQPoly q (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isQPoly_zero (K := K) (q := q))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hP a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi))

theorem isQPoly_qpoly (c : ℕ → K) (N : ℕ) : IsQPoly q (qpoly q c N) :=
  isQPoly_sum _ _ fun m _ => isQPoly_C_mul_X_pow _ _

theorem isQPoly_X : IsQPoly q (X : K[X]) := by
  have := isQPoly_C_mul_X_pow (K := K) (q := q) 1 0
  simpa using this

theorem IsQPoly.coeff_zero {P : K[X]} (hP : IsQPoly q P) (hq : 0 < q) : P.coeff 0 = 0 := by
  by_contra h
  obtain ⟨i, hi⟩ := hP 0 h
  exact (pow_pos hq i).ne' hi.symm

theorem IsQPoly.eval_zero {P : K[X]} (hP : IsQPoly q P) (hq : 0 < q) : P.eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero, hP.coeff_zero hq]

theorem IsQPoly.natDegree_eq {P : K[X]} (hP : IsQPoly q P) (hP0 : P ≠ 0) :
    ∃ i, P.natDegree = q ^ i :=
  hP _ (leadingCoeff_ne_zero.mpr hP0)

theorem IsQPoly.natDegree_pos {P : K[X]} (hP : IsQPoly q P) (hq : 0 < q) (hP0 : P ≠ 0) :
    0 < P.natDegree := by
  obtain ⟨i, hi⟩ := hP.natDegree_eq hP0
  rw [hi]; exact pow_pos hq i

theorem coeff_qpoly (c : ℕ → K) (N n : ℕ) :
    (qpoly q c N).coeff n = ∑ m ∈ Finset.range N, if n = q ^ m then c m else 0 := by
  rw [qpoly, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

theorem coeff_qpoly_pow (hq : 2 ≤ q) (c : ℕ → K) (N k : ℕ) :
    (qpoly q c N).coeff (q ^ k) = if k < N then c k else 0 := by
  classical
  rw [coeff_qpoly]
  have : ∀ m, (q ^ k = q ^ m) ↔ (m = k) := fun m =>
    ⟨fun h => (Nat.pow_right_injective hq h).symm, fun h => h ▸ rfl⟩
  simp only [this, Finset.sum_ite_eq', Finset.mem_range]

/-- **Normal form** of a `q`-polynomial. -/
theorem IsQPoly.eq_qpoly {P : K[X]} (hP : IsQPoly q P) (hq : 2 ≤ q) {N : ℕ}
    (hN : P.natDegree < N) : P = qpoly q (fun i => P.coeff (q ^ i)) N := by
  ext n
  rw [coeff_qpoly]
  by_cases h : P.coeff n = 0
  · rw [h]
    refine (Finset.sum_eq_zero fun m _ => ?_).symm
    split_ifs with hm
    · rw [← hm, h]
    · rfl
  · obtain ⟨k, rfl⟩ := hP n h
    have hk : k < N := by
      have h1 : k < q ^ k := Nat.lt_pow_self (by omega)
      have h2 : q ^ k ≤ P.natDegree := le_natDegree_of_ne_zero h
      omega
    rw [Finset.sum_eq_single k]
    · rw [if_pos rfl]
    · intro m _ hm
      rw [if_neg]
      intro h'
      exact hm (Nat.pow_right_injective hq h').symm
    · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'

end Basic

section Char

variable (p : ℕ) [Fact p.Prime] [CharP K p] {e : ℕ} {q : ℕ}

theorem two_le_of_eq (he : 0 < e) (hq : q = p ^ e) : 2 ≤ q := by
  have hp := (Fact.out : p.Prime).two_le
  rw [hq]
  exact le_trans hp (Nat.le_self_pow he.ne' p)

/-- Frobenius on a `q`-polynomial. -/
theorem qpoly_pow (hq : q = p ^ e) (c : ℕ → K) (N k : ℕ) :
    qpoly q c N ^ (q ^ k) = (qpoly q (fun i => c i ^ (q ^ k)) N).comp (X ^ (q ^ k)) := by
  rw [qpoly, qpoly, Polynomial.sum_comp]
  have hqk : q ^ k = p ^ (e * k) := by rw [hq, ← pow_mul]
  rw [hqk, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow, ← map_pow, mul_comp, C_comp, X_pow_comp, ← pow_mul, ← pow_mul, mul_comm (q ^ m)]

theorem IsQPoly.pow {P : K[X]} (hP : IsQPoly q P) (he : 0 < e) (hq : q = p ^ e) (k : ℕ) :
    IsQPoly q (P ^ (q ^ k)) := by
  have hq2 := two_le_of_eq p he hq
  rw [hP.eq_qpoly hq2 (Nat.lt_succ_self _), qpoly_pow p hq, qpoly, Polynomial.sum_comp]
  refine isQPoly_sum _ _ fun m _ => ?_
  rw [mul_comp, C_comp, X_pow_comp, ← pow_mul, ← pow_add]
  exact isQPoly_C_mul_X_pow _ _

theorem IsQPoly.comp {P Q : K[X]} (hP : IsQPoly q P) (hQ : IsQPoly q Q) (he : 0 < e)
    (hq : q = p ^ e) : IsQPoly q (P.comp Q) := by
  have hq2 := two_le_of_eq p he hq
  rw [hP.eq_qpoly hq2 (Nat.lt_succ_self _), qpoly, Polynomial.sum_comp]
  refine isQPoly_sum _ _ fun m _ => ?_
  rw [mul_comp, C_comp, X_pow_comp]
  exact (hQ.pow p he hq m).C_mul _

theorem IsQPoly.eval_add {P : K[X]} (hP : IsQPoly q P) (he : 0 < e) (hq : q = p ^ e)
    (x y : K) : P.eval (x + y) = P.eval x + P.eval y := by
  have hq2 := two_le_of_eq p he hq
  rw [hP.eq_qpoly hq2 (Nat.lt_succ_self _), qpoly]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← Finset.sum_add_distrib,
    ← mul_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hq, ← pow_mul, add_pow_char_pow]

theorem pow_q_pow_of_pow_q {u : K} (hu : u ^ q = u) (k : ℕ) : u ^ (q ^ k) = u := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, hu]

theorem IsQPoly.eval_mul {P : K[X]} (hP : IsQPoly q P) (hq2 : 2 ≤ q) {u : K} (hu : u ^ q = u)
    (x : K) : P.eval (u * x) = u * P.eval x := by
  rw [hP.eq_qpoly hq2 (Nat.lt_succ_self _), qpoly]
  simp only [eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_mul, eval_C, eval_pow, eval_X]
  rw [mul_pow, pow_q_pow_of_pow_q hu]
  ring

theorem IsQPoly.derivative_eq {P : K[X]} (hP : IsQPoly q P) (he : 0 < e) (hq : q = p ^ e) :
    derivative P = C (P.coeff 1) := by
  have hq2 := two_le_of_eq p he hq
  conv_lhs => rw [hP.eq_qpoly hq2 (Nat.lt_succ_self _), qpoly]
  rw [derivative_sum, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun m _ => ?_]
  · simp
  · rw [derivative_C_mul_X_pow]
    have : ((q ^ (m + 1) : ℕ) : K) = 0 := by
      rw [CharP.cast_eq_zero_iff K p, hq, ← pow_mul]
      exact dvd_pow_self p (by positivity)
    simp [this]

theorem IsQPoly.separable {P : K[X]} (hP : IsQPoly q P) (he : 0 < e) (hq : q = p ^ e)
    (h1 : P.coeff 1 ≠ 0) : P.Separable := by
  rw [Polynomial.separable_def, hP.derivative_eq p he hq]
  simpa using (isCoprime_mul_unit_left_right (isUnit_C.mpr (Ne.isUnit h1)) P 1).mpr
    isCoprime_one_right

/-- The `q`-th root of a `q`-polynomial without linear term (`K` perfect). -/
theorem IsQPoly.exists_root [PerfectRing K p] {P : K[X]} (hP : IsQPoly q P) (he : 0 < e)
    (hq : q = p ^ e) (h1 : P.coeff 1 = 0) : ∃ P₁ : K[X], IsQPoly q P₁ ∧ P = P₁ ^ q := by
  have hq2 := two_le_of_eq p he hq
  set D := P.natDegree
  set r : ℕ → K := fun i => (iterateFrobeniusEquiv K p e).symm (P.coeff (q ^ (i + 1))) with hrdef
  refine ⟨qpoly q r (D + 1), isQPoly_qpoly _ _, ?_⟩
  have hr : ∀ i, r i ^ q = P.coeff (q ^ (i + 1)) := by
    intro i
    have := (iterateFrobeniusEquiv K p e).apply_symm_apply (P.coeff (q ^ (i + 1)))
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    rw [show r i ^ q = r i ^ p ^ e by rw [hq]]
    exact this
  have h := qpoly_pow p hq r (D + 1) 1
  rw [pow_one] at h
  rw [h]
  simp only [hr]
  rw [qpoly, Polynomial.sum_comp]
  conv_lhs => rw [hP.eq_qpoly hq2 (show D < D + 2 by omega), qpoly, Finset.sum_range_succ']
  rw [pow_zero, h1, C_0, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comp, C_comp, X_pow_comp, ← pow_mul, pow_succ, mul_comm (q ^ i)]

/-- **Right division** by a nonzero `q`-polynomial: `B = C ∘ B₀ + R` with `deg R < deg B₀`. -/
theorem IsQPoly.exists_rightDiv {B₀ : K[X]} (hB₀ : IsQPoly q B₀) (he : 0 < e) (hq : q = p ^ e)
    (hB₀0 : B₀ ≠ 0) {B : K[X]} (hB : IsQPoly q B) :
    ∃ Cq R : K[X], IsQPoly q Cq ∧ IsQPoly q R ∧ B = Cq.comp B₀ + R ∧
      R.natDegree < B₀.natDegree := by
  have hq2 := two_le_of_eq p he hq
  have hd := hB₀.natDegree_pos (by omega) hB₀0
  obtain ⟨k, hk⟩ := hB₀.natDegree_eq hB₀0
  induction hn : B.natDegree using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  by_cases hlt : B.natDegree < B₀.natDegree
  · exact ⟨0, B, isQPoly_zero, hB, by simp, hlt⟩
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hlt
    omega
  obtain ⟨m, hm⟩ := hB.natDegree_eq hB0
  have hkm : k ≤ m := by
    rw [← Nat.pow_le_pow_iff_right (by omega : 1 < q), ← hm, ← hk]
    omega
  set c := B.leadingCoeff / B₀.leadingCoeff ^ (q ^ (m - k)) with hcdef
  set T : K[X] := C c * X ^ (q ^ (m - k)) with hTdef
  have hT : IsQPoly q T := isQPoly_C_mul_X_pow _ _
  have hTc : T.comp B₀ = C c * B₀ ^ (q ^ (m - k)) := by
    rw [hTdef, mul_comp, C_comp, X_pow_comp]
  have hlc0 : B₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB₀0
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hB0) (pow_ne_zero _ hlc0)
  have hdegT : (C c * B₀ ^ (q ^ (m - k))).natDegree = B.natDegree := by
    rw [natDegree_C_mul hc0, natDegree_pow, hk, hm, ← pow_add, Nat.sub_add_cancel hkm]
  have hlcT : (C c * B₀ ^ (q ^ (m - k))).leadingCoeff = B.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, hcdef,
      div_mul_cancel₀ _ (pow_ne_zero _ hlc0)]
  have hTne : C c * B₀ ^ (q ^ (m - k)) ≠ 0 :=
    mul_ne_zero (by simpa using hc0) (pow_ne_zero _ hB₀0)
  set B' := B - T.comp B₀ with hB'def
  have hB' : IsQPoly q B' := hB.sub (hT.comp p hB₀ he hq)
  have hdeg' : B'.natDegree < n := by
    have hlt' : B'.degree < B.degree := by
      rw [hB'def, hTc]
      exact degree_sub_lt_left (by rw [degree_eq_natDegree hB0, degree_eq_natDegree hTne, hdegT])
        hB0 hlcT.symm
    by_cases hB'0 : B' = 0
    · rw [hB'0, natDegree_zero]; omega
    · rw [← hn]; exact natDegree_lt_natDegree hB'0 hlt'
  obtain ⟨Cq, R, hCq, hR, hBR, hRd⟩ := ih _ hdeg' hB' rfl
  refine ⟨Cq + T, R, hCq.add hT, hR, ?_, hRd⟩
  rw [add_comp]
  linear_combination hBR

/-- A polynomial of degree `< deg B` vanishing on the roots of a separable `B` is zero. -/
theorem eq_zero_of_eval_roots [IsAlgClosed K] {B R : K[X]} (hB : B.Separable)
    (hR : ∀ x, B.eval x = 0 → R.eval x = 0) (hdeg : R.natDegree < B.natDegree) : R = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R B.roots.toFinset
    (fun x hx => hR x ?_) ?_
  · rw [Multiset.mem_toFinset, mem_roots hB.ne_zero] at hx
    exact hx
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hB), IsAlgClosed.card_roots_eq_natDegree]
    exact hdeg

/-- **Annihilator of a stable kernel** (Cayley-Hamilton). If `B₀ ∘ Ψ = C ∘ B₀` for
`q`-polynomials, `B₀ ≠ 0`, then some nonzero `a ∈ 𝔽_q[T]` has `∑ a_k Ψ^{∘k}` vanishing on the
roots of `B₀`. -/
theorem exists_annihilating (Fq : Type*) [Field Fq] [Fintype Fq] [Algebra Fq K]
    (hcard : Fintype.card Fq = q) (he : 0 < e) (hq : q = p ^ e)
    {B₀ Ψ Cq : K[X]} (hB₀ : IsQPoly q B₀) (hB₀0 : B₀ ≠ 0) (hΨ : IsQPoly q Ψ)
    (hCq : IsQPoly q Cq) (hstab : B₀.comp Ψ = Cq.comp B₀) :
    ∃ a : Fq[X], a ≠ 0 ∧ ∀ x, B₀.eval x = 0 →
      ∑ k ∈ a.support, algebraMap Fq K (a.coeff k) * (fun y => Ψ.eval y)^[k] x = 0 := by
  classical
  have hq2 := two_le_of_eq p he hq
  have hu : ∀ ζ : Fq, (algebraMap Fq K ζ) ^ q = algebraMap Fq K ζ := by
    intro ζ; rw [← map_pow, ← hcard, FiniteField.pow_card]
  let lin : ∀ P : K[X], IsQPoly q P → K →ₗ[Fq] K := fun P hP =>
    { toFun := fun x => P.eval x
      map_add' := hP.eval_add p he hq
      map_smul' := fun ζ x => by
        simp only [Algebra.smul_def, RingHom.id_apply]
        exact hP.eval_mul hq2 (hu ζ) x }
  set Λ : Submodule Fq K := LinearMap.ker (lin B₀ hB₀) with hΛ
  have hmem : ∀ x, x ∈ Λ ↔ B₀.eval x = 0 := fun x => LinearMap.mem_ker
  have hstabΛ : ∀ x ∈ Λ, lin Ψ hΨ x ∈ Λ := by
    intro x hx
    rw [hmem] at hx ⊢
    show B₀.eval (Ψ.eval x) = 0
    rw [← eval_comp, hstab, eval_comp, hx, hCq.eval_zero (by omega)]
  set L : Λ →ₗ[Fq] Λ := (lin Ψ hΨ).restrict hstabΛ with hL
  haveI : Finite Λ := by
    have : (Λ : Set K) ⊆ (B₀.roots.toFinset : Set K) := by
      intro x hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hB₀0]
      exact (hmem x).mp hx
    exact (Set.Finite.subset (Finset.finite_toSet _) this).to_subtype
  haveI : Module.Finite Fq Λ := Module.Finite.of_finite
  refine ⟨L.charpoly, L.charpoly_monic.ne_zero, fun x hx => ?_⟩
  have hCH := LinearMap.aeval_self_charpoly L
  have hpow : ∀ k (v : Λ), ((L ^ k) v : K) = (fun y => Ψ.eval y)^[k] v := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, Function.iterate_succ_apply', ← ih]
      rfl
  have h := congrArg (fun F : Module.End Fq Λ => ((F ⟨x, (hmem x).mpr hx⟩ : Λ) : K)) hCH
  simp only [aeval_def, eval₂_eq_sum, Polynomial.sum_def, LinearMap.sum_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, Submodule.coe_sum, Submodule.coe_smul,
    LinearMap.zero_apply, ZeroMemClass.coe_zero, Algebra.smul_def] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpow]

end Char

end

end WeakZilberPink.TwistedDiv

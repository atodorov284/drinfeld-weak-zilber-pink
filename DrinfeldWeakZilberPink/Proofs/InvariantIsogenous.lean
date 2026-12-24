module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Foundations.InvariantCurves
public import DrinfeldWeakZilberPink.Proofs.InvariantD
public import DrinfeldWeakZilberPink.Foundations.FormalASProof
public import DrinfeldWeakZilberPink.Unified.SupportingV2
public import DrinfeldWeakZilberPink.Proofs.InvariantIsogenousAux

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `thm:invariant`, isogeny assertion (`WeakZilberPink.invariant_isogenous`)

Task D3 (`goals/weak-zilber-pink/STATEMENTS.md` §4, wave 5), worker `opus-wz-d34`.
`invariant_isogenous_proof` has the type of the frozen `invariant_isogenous`.

Manuscript: "The factors `φ_i` for which the coordinate `y_i` is not constant on `V` are pairwise
isogenous" (`thm:invariant`, Step 5). The manuscript identifies `B ≅ 𝔾_a` and reads off isogenies
`ψ → φ_i`. We avoid the classification of one-dimensional algebraic groups and argue formally.

## Route

1. (`branch_data`) The invariant-curves development (`Invariant.exists_linear_branch`,
   `translate_mem`, `zeroLocus_eq_image_add`) gives constants `c_i ∈ K` with `V = x + B` for
   every `x ∈ V`, where `B` is the Zariski closure of the formal curve `Z ↦ e_G(cZ)`.
   A coordinate with `c_i = 0` vanishes on `B`, so it is constant on `V`. Hence `c_i, c_j ≠ 0`.
   Since `B` is a curve, `e_{φ_i}(c_i Z)` and `e_{φ_j}(c_j Z)` are algebraically dependent over `K`
   (`branch_algDep`, transcendence degree one).
2. (`isMorphG_of_algDep`, the core) If `e_φ(cZ)` and `e_ψ(dZ)` (`c, d ≠ 0`) are algebraically
   dependent over an algebraically closed `K`, there is a nonzero morphism `φ → ψ` over `K`.
   Route (see its docstring): a relation of minimal total degree is additive (translation by the
   formal point `(e_φ(cY), e_ψ(dY))`), so `A(e_φ(cZ)) = B(e_ψ(dZ))` with additive `A, B`; the
   additive `B` occurring form a left ideal of the ring of additive polynomials, stable under
   right composition with `ψ_T`; its generator `B₀` is separable and `B₀ ∘ ψ_T = C ∘ B₀`; its
   kernel is a finite `𝔽_p[T]`-module, killed by some `a ≠ 0`, so `ψ_a = B̂ ∘ B₀`; then
   `B̂ ∘ A₀ : φ → ψ` is a nonzero morphism (Fq-linear by the lowest-term argument).
3. (`isMorphG_descent`) A nonzero morphism between base changes of modules over `Kb = k̄` descends
   to `Kb` (`isMorphG_descend` of `FormalASProof.lean`, `lem:separable`).

Status: everything is proved except the two halves of step 2,
`additive_relation_of_algDep` and `isMorphG_of_additive_relation` (exact statements, routes in
their docstrings). The twisted polynomial ring of `Verified/CarlitzAxSchanuel/Skew/Basic.lean` may
help with the second.
-/

namespace WeakZilberPink

open DenisAxSchanuel

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

namespace InvIsog

/-! ## 1. The core: algebraic dependence of exponentials gives an isogeny -/

section Core

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]

/-- **Step (a): an additive relation.** If `f = e_φ(cZ)` and `g = e_ψ(dZ)` are algebraically
dependent over `K`, they satisfy a nontrivial additive relation
`∑_{k<N} a_k f^{p^k} = ∑_{k<N} b_k g^{p^k}` (`p = char K`), with `a ≠ 0` and `b ≠ 0`.
Route: take `P ≠ 0` of minimal total degree with `P(f, g) = 0` (`P(0, 0) = 0`). Substituting
`Z ↦ Z + Y` (additivity of `f, g`) shows that the `Y^k`-coefficients of
`P(u + f(Y), v + g(Y)) - P(u, v) ∈ K⟦Y⟧[u, v]` have degree `< deg P` and vanish at `(f, g)`, so
`P(u + f(Y), v + g(Y)) = P(u, v)`. Comparing the coefficients of the monomials in `(u, v)` of
`P(u + u', v + v') - P(u, v) - P(u', v')` at `(u', v') = (f(Y), g(Y))` (degree `< deg P` in
`(u', v')`, minimality) gives `P(u + u', v + v') = P(u, v) + P(u', v')`, so `P = A(u) + B(v)` with
`A, B` additive, i.e. `p`-polynomials; both are nonzero since `f, g` are transcendental. -/
theorem additive_relation_of_algDep [IsAlgClosed K] (φ ψ : DrinfeldData Fq K) (hφ : φ.s = 1)
    (hψ : ψ.s = 1) (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hP : P ≠ 0)
    (hrel : MvPolynomial.aeval ![PowerSeries.rescale c (Invariant.expSeries φ),
      PowerSeries.rescale d (Invariant.expSeries ψ)] P = 0) :
    ∃ (N : ℕ) (a b : ℕ → K), (∃ k < N, a k ≠ 0) ∧ (∃ k < N, b k ≠ 0) ∧
      ∑ k ∈ Finset.range N, PowerSeries.C (a k) *
          PowerSeries.rescale c (Invariant.expSeries φ) ^ (ringChar Fq ^ k) =
        ∑ k ∈ Finset.range N, PowerSeries.C (b k) *
          PowerSeries.rescale d (Invariant.expSeries ψ) ^ (ringChar Fq ^ k) := by
  classical
  have : CharP K (ringChar Fq) := Invariant.charP_K
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  have hpF : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  set f := PowerSeries.rescale c (Invariant.expSeries φ) with hfdef
  set g := PowerSeries.rescale d (Invariant.expSeries ψ) with hgdef
  have h0f : PowerSeries.constantCoeff f = 0 := by
    rw [hfdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Invariant.constantCoeff_expSeries, mul_zero]
  have h0g : PowerSeries.constantCoeff g = 0 := by
    rw [hgdef, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, Invariant.constantCoeff_expSeries, mul_zero]
  have h1f : PowerSeries.coeff 1 f ≠ 0 := by
    rw [hfdef, PowerSeries.coeff_rescale, Invariant.coeff_one_expSeries]; simpa using hc
  have h1g : PowerSeries.coeff 1 g ≠ 0 := by
    rw [hgdef, PowerSeries.coeff_rescale, Invariant.coeff_one_expSeries]; simpa using hd
  -- a relation of minimal total degree
  have hex : ∃ n, ∃ R : MvPolynomial (Fin 2) K, R ≠ 0 ∧ MvPolynomial.aeval ![f, g] R = 0 ∧
      R.totalDegree = n := ⟨_, P, hP, hrel, rfl⟩
  obtain ⟨R, hR0, hR, hRn⟩ := Nat.find_spec hex
  have hmin : ∀ S : MvPolynomial (Fin 2) K, S.totalDegree < R.totalDegree →
      MvPolynomial.aeval ![f, g] S = 0 → S = 0 := by
    intro S hS hS0
    by_contra h
    exact Nat.find_min hex (hRn ▸ hS) ⟨S, h, hS0, rfl⟩
  have hadd := InvIsogAux.additive_of_minimal f g h0f h0g
    (InvIsogAux.subst_add_rescale_expSeries φ c) (InvIsogAux.subst_add_rescale_expSeries ψ d)
    R hR hmin
  obtain ⟨E, A, hA⟩ := Columns.additive_is_pPoly (ringChar Fq) R hadd
  have hRpoly : R = ∑ i, ∑ e : Fin (E + 1),
      MvPolynomial.C (A i e) * MvPolynomial.X i ^ (ringChar Fq ^ (e : ℕ)) := by
    refine MvPolynomial.funext fun u => ?_
    rw [hA]
    simp [map_sum]
  rw [hRpoly] at hR hR0
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at hR
  have hsum : ∀ (h : PowerSeries K) (B : Fin (E + 1) → K),
      ∑ k ∈ Finset.range (E + 1), PowerSeries.C (if hk : k < E + 1 then B ⟨k, hk⟩ else 0) *
        h ^ (ringChar Fq ^ k) = ∑ e : Fin (E + 1), PowerSeries.C (B e) * h ^ (ringChar Fq ^ (e : ℕ)) := by
    intro h B
    rw [Finset.sum_range (fun k => PowerSeries.C (if hk : k < E + 1 then B ⟨k, hk⟩ else 0) *
      h ^ (ringChar Fq ^ k))]
    exact Finset.sum_congr rfl fun e _ => by simp [e.2]
  have hnz : ∀ i : Fin 2, (∀ e, A i e = 0) → ∀ e, A (1 - i) e = 0 := by
    intro i hi
    have hi' : ∑ e : Fin (E + 1), PowerSeries.C (A i e) * (![f, g] i) ^ (ringChar Fq ^ (e : ℕ)) = 0 := by
      simp [hi]
    have hR' : ∑ e : Fin (E + 1), PowerSeries.C (A (1 - i) e) *
        (![f, g] (1 - i)) ^ (ringChar Fq ^ (e : ℕ)) = 0 := by
      fin_cases i
      · simp only [Fin.isValue] at hi' ⊢
        have : ∑ e : Fin (E + 1), PowerSeries.C (A 0 e) * f ^ (ringChar Fq ^ (e : ℕ)) = 0 := by
          simpa using hi'
        simpa [this] using hR
      · simp only [Fin.isValue] at hi' ⊢
        have : ∑ e : Fin (E + 1), PowerSeries.C (A 1 e) * g ^ (ringChar Fq ^ (e : ℕ)) = 0 := by
          simpa using hi'
        simpa [this] using hR
    have h0i : PowerSeries.constantCoeff (![f, g] (1 - i)) = 0 := by fin_cases i <;> simp [h0f, h0g]
    have h1i : PowerSeries.coeff 1 (![f, g] (1 - i)) ≠ 0 := by fin_cases i <;> simp [h1f, h1g]
    exact InvIsogAux.pPoly_coeff_eq_zero (ringChar Fq) hpF.out.two_le h0i h1i _ hR'
  have hne : ∀ i : Fin 2, ∃ e, A i e ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    have h2 := hnz i hcon
    apply hR0
    have hall : ∀ j e, A j e = 0 := by
      intro j e
      fin_cases i <;> fin_cases j
      exacts [hcon e, h2 e, h2 e, hcon e]
    simp [hall]
  obtain ⟨e₀, he₀⟩ := hne 0
  obtain ⟨e₁, he₁⟩ := hne 1
  refine ⟨E + 1, fun k => if hk : k < E + 1 then A 0 ⟨k, hk⟩ else 0,
    fun k => if hk : k < E + 1 then -A 1 ⟨k, hk⟩ else 0, ⟨e₀, e₀.2, by simpa [Nat.lt_succ_iff.mp e₀.2] using he₀⟩,
    ⟨e₁, e₁.2, by simpa [Nat.lt_succ_iff.mp e₁.2] using he₁⟩, ?_⟩
  rw [hsum f (A 0), hsum g (fun e => -A 1 e)]
  simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
  have hR2 : ∑ e : Fin (E + 1), PowerSeries.C (A 0 e) * f ^ (ringChar Fq ^ (e : ℕ)) +
      ∑ e : Fin (E + 1), PowerSeries.C (A 1 e) * g ^ (ringChar Fq ^ (e : ℕ)) = 0 := by
    simpa using hR
  exact eq_neg_of_add_eq_zero_left hR2

/-- **Steps (b)-(d): an additive relation gives an isogeny.** If
`A(e_φ(cZ)) = B(e_ψ(dZ))` for nonzero `p`-polynomials `A, B`, there is a nonzero morphism `φ → ψ`.
Route: the `B` occurring in such relations (for some `A`) form a left ideal of the ring of
`p`-polynomials under composition, stable under `B ↦ B ∘ ψ_T` (`e_ψ(dθZ) = ψ_T(e_ψ(dZ))`); a
generator `B₀` of minimal degree (right division algorithm) is separable (otherwise `A₀, B₀` are
`p`-th powers and their `p`-th roots give a smaller relation, `K` perfect) and
`B₀ ∘ ψ_T = C ∘ B₀`, `A₀ ∘ φ_T = C ∘ A₀`. The finite set `ker B₀` is a `ψ_T`-stable subgroup,
killed by `ψ_a` for some `a ∈ 𝔽_p[T] ∖ 0` (Cayley-Hamilton over `𝔽_p`), so `ψ_a = B̂ ∘ B₀` and
`B̂ ∘ C = ψ_T ∘ B̂`. Then `Q = B̂ ∘ A₀ ≠ 0` intertwines `φ_T` and `ψ_T`; intertwiners commute with
`𝔽_q` (lowest-term argument, `θ` transcendental), so `Q` is a `q`-polynomial, whose coefficients
give `IsMorphG φ ψ`. -/
theorem isMorphG_of_additive_relation [IsAlgClosed K] (φ ψ : DrinfeldData Fq K) (hφ : φ.s = 1)
    (hψ : ψ.s = 1) (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) (N : ℕ) (a b : ℕ → K)
    (ha : ∃ k < N, a k ≠ 0) (hb : ∃ k < N, b k ≠ 0)
    (hrel : ∑ k ∈ Finset.range N, PowerSeries.C (a k) *
          PowerSeries.rescale c (Invariant.expSeries φ) ^ (ringChar Fq ^ k) =
        ∑ k ∈ Finset.range N, PowerSeries.C (b k) *
          PowerSeries.rescale d (Invariant.expSeries ψ) ^ (ringChar Fq ^ k)) :
    ∃ e : ℕ → K, e ≠ 0 ∧ IsMorphG φ ψ e := by
  obtain ⟨M, a', b', ha', hb', hrel'⟩ :=
    InvIsogAux.qrel_of_prel φ ψ hφ hψ c d hc hd N a b ha hb hrel
  obtain ⟨α, M', e, hα, hrelα⟩ :=
    InvIsogAux.exists_phiA_relation φ ψ hφ hψ c d hc hd M a' b' ha' hb' hrel'
  rw [Invariant.aeval_rescale_D2 (Invariant.phiAPoly ψ α) d, Invariant.aeval_expSeries ψ hψ, PowerSeries.rescale_rescale]
    at hrelα
  exact InvIsogAux.isMorphG_of_addPoly φ ψ hφ hψ c _ hc
    (mul_ne_zero (Invariant.alpha_ne_zero hα) hd) M' e hrelα

/-- **Algebraic dependence gives an isogeny.** Let `K ⊇ k` be algebraically closed, `φ, ψ`
Drinfeld modules over `𝔽_q[T]` with coefficients in `K`, and `c, d ∈ K^×`. If `e_φ(cZ)` and
`e_ψ(dZ)` are algebraically dependent over `K`, there is a nonzero morphism `φ → ψ`.

Route. Write `f = e_φ(cZ)`, `g = e_ψ(dZ)`, both additive and `𝔽_q`-linear in `Z`, with
`f(θZ) = φ_T(f)`, `g(θZ) = ψ_T(g)` (`Invariant.aeval_expSeries`).
(a) Let `P ≠ 0` be of minimal total degree with `P(f, g) = 0`. In `K⟦Y⟧[u, v]`,
`P(u + f(Y), v + g(Y)) - P(u, v)` has `Y^k`-coefficients of degree `< deg P` vanishing at
`(f(Z), g(Z))` (substitute `Z ↦ Z + Y`), so it is `0`. Comparing coefficients of the monomials in
`(u, v)` of `P(u + u', v + v') - P(u, v) - P(u', v')` at `(u', v') = (f(Y), g(Y))` shows that `P`
is additive: `P = A(u) + B(v)` with additive `A, B ≠ 0`.
(b) The set of additive `B` with `B(g) = A(f)` for some additive `A` is a left ideal of the ring
of additive polynomials under composition (right division algorithm), stable under `B ↦ B ∘ ψ_T`.
A generator `B₀` (minimal degree) is separable (otherwise `A₀`, `B₀` are both `p`-th powers and
the `p`-th roots give a smaller relation), and `B₀ ∘ ψ_T = C ∘ B₀`, `A₀ ∘ φ_T = C ∘ A₀`.
(c) `ker B₀` is finite and `ψ_T`-stable, hence killed by `ψ_a` for some `a ∈ 𝔽_p[T] ∖ 0`
(Cayley-Hamilton over `𝔽_p`); right division gives `ψ_a = B̂ ∘ B₀`, `B̂ ∘ C = ψ_T ∘ B̂`.
(d) `Q = B̂ ∘ A₀ ≠ 0` satisfies `Q ∘ φ_T = ψ_T ∘ Q`; an intertwiner commutes with `𝔽_q`-scalars
(lowest-term argument, `θ` transcendental over `𝔽_p`), so it is a `q`-polynomial; its
coefficient sequence `b` gives `IsMorphG φ ψ b`. -/
theorem isMorphG_of_algDep [IsAlgClosed K] (φ ψ : DrinfeldData Fq K) (hφ : φ.s = 1)
    (hψ : ψ.s = 1) (c d : K) (hc : c ≠ 0) (hd : d ≠ 0) (P : MvPolynomial (Fin 2) K)
    (hP : P ≠ 0)
    (hrel : MvPolynomial.aeval ![PowerSeries.rescale c (Invariant.expSeries φ),
      PowerSeries.rescale d (Invariant.expSeries ψ)] P = 0) :
    ∃ b : ℕ → K, b ≠ 0 ∧ IsMorphG φ ψ b := by
  obtain ⟨N, a, b, ha, hb, hab⟩ := additive_relation_of_algDep φ ψ hφ hψ c d hc hd P hP hrel
  exact isMorphG_of_additive_relation φ ψ hφ hψ c d hc hd N a b ha hb hab

end Core

/-! ## 2. Descent of morphisms from `K` to `Kb` -/

section Descent

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra Kb K] [Algebra (RatFunc Fq) K]
  [IsScalarTower (RatFunc Fq) Kb K]

/-- **Descent.** A nonzero morphism between the base changes to `K` of two modules over the
algebraically closed field `Kb` gives a nonzero morphism over `Kb`: its coefficients are algebraic
over `k`, hence lie in `Kb` (`isMorphG_descend`, `lem:separable`). -/
theorem isMorphG_descent (φ ψ : DrinfeldData Fq Kb) (b : ℕ → K) (hb : b ≠ 0)
    (h : IsMorphG (φ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K))
      (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)) b) :
    ∃ b' : ℕ → Kb, b' ≠ 0 ∧ IsMorphG φ ψ b' := by
  obtain ⟨b', rfl, hb'⟩ := isMorphG_descend h
  refine ⟨b', fun h0 => hb ?_, hb'⟩
  funext i
  simp [h0]

end Descent

/-! ## 3. The branch: nonconstant coordinates and algebraic dependence -/

section Branch

variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K] [IsAlgClosed K] {n : ℕ}

open Invariant

/-- A coordinate with `c_i = 0` is constant on `V = x + B`: `Y_i` lies in the ideal of the
branch, since `e_{φ_i}(0 · Z) = 0`. -/
theorem branch_coord_ne_zero (φ : Fin n → DrinfeldData Fq K) (c : Fin n → K) (x : Fin n → K)
    (V : Set (Fin n → K))
    (hV : V = (fun b => x + b) '' MvPolynomial.zeroLocus K (branchIdeal φ c)) (i : Fin n)
    (hi : ¬ ∃ c' : K, ∀ y ∈ V, y i = c') : c i ≠ 0 := by
  intro hci
  apply hi
  refine ⟨x i, ?_⟩
  rw [hV]
  rintro _ ⟨b, hb, rfl⟩
  have hXi : (MvPolynomial.X i : MvPolynomial (Fin n) K) ∈ branchIdeal φ c := by
    show MvPolynomial.aeval (branch φ c) (MvPolynomial.X i) = 0
    rw [MvPolynomial.aeval_X, branch, hci, PowerSeries.rescale_zero_apply,
      constantCoeff_expSeries, map_zero]
  have := hb _ hXi
  rw [MvPolynomial.aeval_X] at this
  simp [this]

set_option synthInstance.maxHeartbeats 400000 in
/-- **Algebraic dependence on the branch.** If the closure of the formal curve `e_G(cZ)` is a
curve and `c_i ≠ 0`, then `e_{φ_i}(c_i Z)` and `e_{φ_j}(c_j Z)` are algebraically dependent over
`K`: the image of `Y_i` in the function field is transcendental (its branch coordinate is not
constant), hence a transcendence basis (`Aux.isTranscendenceBasis_of_dim_one`), and two elements
cannot be algebraically independent. -/
theorem branch_algDep (φ : Fin n → DrinfeldData Fq K) (c : Fin n → K)
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ branchIdeal φ c) = 1) (i j : Fin n)
    (hci : c i ≠ 0) :
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧
      MvPolynomial.aeval ![branch φ c i, branch φ c j] P = 0 := by
  classical
  set J := branchIdeal φ c with hJ
  have : J.IsPrime := branchIdeal_isPrime φ c
  have hw : ∀ k, gen J k = algebraMap (Coord J) (FunField J)
      (Ideal.Quotient.mk J (MvPolynomial.X k)) := fun k => rfl
  -- `w i` is not a constant
  have hwi : gen J i ∉ Set.range (algebraMap K (FunField J)) := by
    rintro ⟨κ, hκ⟩
    have h1 : algebraMap (Coord J) (FunField J)
        (Ideal.Quotient.mk J (MvPolynomial.X i - MvPolynomial.C κ)) = 0 := by
      rw [map_sub, map_sub, ← hw, ← hκ, IsScalarTower.algebraMap_apply K (Coord J) (FunField J),
        sub_eq_zero]
      rfl
    rw [← map_zero (algebraMap (Coord J) (FunField J))] at h1
    have h2 := Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ _ h1)
    have h3 : MvPolynomial.aeval (branch φ c) (MvPolynomial.X i - MvPolynomial.C κ) = 0 := h2
    have h4 := congrArg (PowerSeries.coeff 1) h3
    rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, PowerSeries.algebraMap_apply,
      map_sub, branch, PowerSeries.coeff_rescale, coeff_one_expSeries, PowerSeries.coeff_C] at h4
    simp at h4
    exact hci h4
  have htb := Aux.isTranscendenceBasis_of_dim_one (K := K) (Coord J) hdim (FunField J) (gen J i)
    (Aux.transcendental_of_not_mem_range hwi)
  -- two elements are dependent
  have hdep : ¬ AlgebraicIndependent K ![gen J i, gen J j] := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := htb.lift_cardinalMk_eq_trdeg
    have h3 := h1.trans h2.symm.le
    simp at h3
  obtain ⟨P, hP0, hP⟩ : ∃ P : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval ![gen J i, gen J j] P = 0 ∧ P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hdep ((injective_iff_map_eq_zero _).mpr fun P hP => by
      by_contra h; exact h (hcon P hP))
  refine ⟨P, hP, ?_⟩
  -- transport the relation to `K[Y] / J`, hence to `J`
  set Q : MvPolynomial (Fin n) K :=
    MvPolynomial.aeval ![MvPolynomial.X i, MvPolynomial.X j] P with hQ
  have hQL : algebraMap (Coord J) (FunField J) (Ideal.Quotient.mk J Q) = 0 := by
    rw [← hP0, hQ]
    show ((IsScalarTower.toAlgHom K (Coord J) (FunField J)).comp (Ideal.Quotient.mkₐ K J))
      (MvPolynomial.aeval ![MvPolynomial.X i, MvPolynomial.X j] P) = _
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun f => MvPolynomial.aeval f P) (funext fun k => ?_)
    fin_cases k <;> rfl
  rw [← map_zero (algebraMap (Coord J) (FunField J))] at hQL
  have hQJ : Q ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ _ hQL)
  have hQ0 : MvPolynomial.aeval (branch φ c) Q = 0 := hQJ
  rw [hQ, MvPolynomial.comp_aeval_apply] at hQ0
  rw [show (![branch φ c i, branch φ c j] : Fin 2 → PowerSeries K) =
    fun k => MvPolynomial.aeval (branch φ c)
      ((![MvPolynomial.X i, MvPolynomial.X j] : Fin 2 → MvPolynomial (Fin n) K) k) from
    funext fun k => by fin_cases k <;> simp]
  exact hQ0

end Branch

end InvIsog

/-! ## 4. Assembly -/

open InvIsog InvariantD in
/-- **`thm:invariant`, isogeny assertion**, in the frozen form of
`WeakZilberPink.invariant_isogenous`. -/
theorem invariant_isogenous_proof {Kb : Type*} [Field Kb] [IsAlgClosed Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    {K : Type*} [Field K] [IsAlgClosed K] [Algebra Kb K]
    (a : Polynomial Fq) (ha : 0 < a.natDegree) (V : Set (Fin G.n → K))
    (hV : IsIrred V) (hdim : varDim V = 1) (hinv : ∀ y ∈ V, G.Phi K a y ∈ V) (i j : Fin G.n)
    (hi : ¬ ∃ c : K, ∀ y ∈ V, y i = c) (hj : ¬ ∃ c : K, ∀ y ∈ V, y j = c) :
    ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b := by
  classical
  letI : Algebra (RatFunc Fq) K := Algebra.compHom K (algebraMap (RatFunc Fq) Kb)
  haveI : IsScalarTower (RatFunc Fq) Kb K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φ' : Fin G.n → DrinfeldData Fq K :=
    fun i => (G.φ i).mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb K)
  have hs : ∀ i, (φ' i).s = 1 := fun i => G.s_eq i
  have hPhi : ∀ (b : Polynomial Fq) (y : Fin G.n → K), G.Phi K b y = Invariant.PhiA φ' b y := by
    intro b y
    funext i
    simp only [ProdModule.Phi, Invariant.PhiA, evalAdd, φ', phiAG_mapAlgHom,
      Algebra.algebraMap_self, RingHom.id_apply]
  -- the curve as the zero locus of a prime
  obtain ⟨J₀, hJ₀⟩ := hV.1
  set I := MvPolynomial.vanishingIdeal K V with hI
  haveI : I.IsPrime := hV.2
  have hVI : MvPolynomial.zeroLocus K I = V := by
    apply le_antisymm
    · have h : J₀ ≤ I := by rw [hI, hJ₀]; exact MvPolynomial.le_vanishingIdeal_zeroLocus J₀
      exact (MvPolynomial.zeroLocus_anti_mono h).trans hJ₀.symm.le
    · exact MvPolynomial.zeroLocus_vanishingIdeal_le V
  have hinv' : Set.MapsTo (Invariant.PhiA φ' a) (MvPolynomial.zeroLocus K I)
      (MvPolynomial.zeroLocus K I) := by
    rw [hVI]
    intro y hy
    rw [← hPhi]
    exact hinv y hy
  have hdimI : ringKrullDim (MvPolynomial (Fin G.n) K ⧸ I) = 1 := hdim
  obtain ⟨c, hc, D, -, hD⟩ := Invariant.exists_linear_branch φ' hs a ha I hdimI hinv'
  have htr : ∀ g ∈ I, ∀ x ∈ MvPolynomial.zeroLocus K I,
      MvPolynomial.aeval (fun i => PowerSeries.C (x i) + Invariant.branch φ' c i) g = 0 :=
    fun g hg x hx => Invariant.translate_mem φ' I c D hD hg hx
  have hne : (MvPolynomial.zeroLocus K I).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I
    rw [h, MvPolynomial.vanishingIdeal_empty] at this
    exact Ideal.IsPrime.ne_top inferInstance this.symm
  obtain ⟨x, hx⟩ := hne
  have hVx := Invariant.zeroLocus_eq_image_add φ' I hdimI c hc htr hx
  have hBdim := (Invariant.branchIdeal_dim φ' I c hVx).trans hdimI
  rw [hVI] at hVx
  have hci := branch_coord_ne_zero φ' c x V hVx i hi
  have hcj := branch_coord_ne_zero φ' c x V hVx j hj
  obtain ⟨P, hP, hrel⟩ := branch_algDep φ' c hBdim i j hci
  obtain ⟨b, hb, hmor⟩ := isMorphG_of_algDep (φ' i) (φ' j) (hs i) (hs j) (c i) (c j) hci hcj
    P hP hrel
  exact isMorphG_descent (G.φ i) (G.φ j) b hb hmor

end

end WeakZilberPink

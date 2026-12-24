module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Foundations.Counterexamples

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# `prop:specialchar` (Theorem E) over the frozen `Defs` notions

Discharges the frozen `WeakZilberPink.specialchar_counterexample` (`Statement.lean`) as
`specialchar_counterexample_proof`, from the self-contained
`WeakZilberPink.Counterexamples.specialChar_weakCIT_fails`. Tasks E1-E4 of
`goals/weak-zilber-pink/STATEMENTS.md` §3:

* (E1) an `IsSubModSpecialChar` set is the carrier of an `AddSubgroup` (`toAddSubgroup`);
* (E2) the Frobenius graph `H_j = specialGraph K p r j` is `IsSubModSpecialChar` for
  `q = Fintype.card Fq = p ^ r` (`specialGraph_isSubModSpecialChar`);
* (E3) `varDim U ≤ 2` (`varDim_hyperbolaSq_le`, by integrality over `K[y₀ + y₁, y₂ + y₃]`),
  `varDim H_j = 2` (`varDim_frobGraph`, coordinate ring `≅ K[a, b]`), `0 < varDim X_j`
  (`varDim_specialCurve_pos`), and `X_j = U ∩ H_j` is irreducible (`specialCurve_isIrred`, its
  vanishing ideal is the kernel of `K[Y] → K[T, T⁻¹]`), hence a component of `U ∩ (0 + H_j)`;
* (E4) `H ≠ Set.univ` gives `H ≠ ⊤` (in the final assembly).

The constant family `(U, H_j)` needs no parametric family notion: the frozen statement quantifies
over single subvarieties. No sorry.
-/

namespace WeakZilberPink.Proofs.SpecialChar

open MvPolynomial WeakZilberPink.Counterexamples

noncomputable section

/-! ## Zariski-closed sets -/

section Closed

variable {σ : Type*} {K : Type*} [Field K]

theorem mem_zeroLocus_iff_le_ker (I : Ideal (MvPolynomial σ K)) (y : σ → K) :
    y ∈ MvPolynomial.zeroLocus K I ↔ I ≤ RingHom.ker (MvPolynomial.aeval (R := K) y) := by
  rw [MvPolynomial.mem_zeroLocus_iff]
  exact ⟨fun h f hf => h f hf, fun h f hf => h hf⟩

theorem mem_zeroLocus_span_pair (f g : MvPolynomial σ K) (y : σ → K) :
    y ∈ MvPolynomial.zeroLocus K (Ideal.span {f, g}) ↔ aeval y f = 0 ∧ aeval y g = 0 := by
  rw [mem_zeroLocus_iff_le_ker, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
  simp [RingHom.mem_ker]

theorem isZarClosed_inter {A B : Set (σ → K)} (hA : IsZarClosed A) (hB : IsZarClosed B) :
    IsZarClosed (A ∩ B) := by
  obtain ⟨I, rfl⟩ := hA
  obtain ⟨J, rfl⟩ := hB
  refine ⟨I ⊔ J, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_zeroLocus_iff_le_ker, sup_le_iff]

@[simp] theorem transl_zero (X : Set (σ → K)) : transl 0 X = X := by
  simp [transl]

end Closed

/-! ## E1: sub-modules are additive subgroups -/

section E1

variable {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*} [Field K] [Algebra Fq K] {N : ℕ}

/-- (E1) The additive subgroup with carrier an `IsSubModSpecialChar` set. -/
def toAddSubgroup (H : Set (Fin N → K)) (hH : IsSubModSpecialChar (Fq := Fq) H) :
    AddSubgroup (Fin N → K) where
  carrier := H
  zero_mem' := hH.1.1.zero_mem
  add_mem' := fun ha hb => hH.1.1.add_mem _ ha _ hb
  neg_mem' := fun ha => hH.1.1.neg_mem _ ha

@[simp] theorem coe_toAddSubgroup (H : Set (Fin N → K)) (hH : IsSubModSpecialChar (Fq := Fq) H) :
    (toAddSubgroup H hH : Set (Fin N → K)) = H := rfl

end E1

/-! ## E2: the Frobenius graphs -/

section Graph

variable {K : Type*} [Field K]

/-- The coordinate algebra map of `z ↦ (z₀, z₁, z₀ ^ Q, z₁ ^ Q)`. -/
def graphHom (K : Type*) [Field K] (Q : ℕ) : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1, X 0 ^ Q, X 1 ^ Q]

theorem eval_graphHom (Q : ℕ) (v : Fin 2 → K) (f : MvPolynomial (Fin 4) K) :
    eval v (graphHom K Q f) = eval ![v 0, v 1, v 0 ^ Q, v 1 ^ Q] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [graphHom]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp [graphHom]

theorem graphHom_surjective (Q : ℕ) : Function.Surjective (graphHom K Q) := by
  have h : (graphHom K Q).comp (aeval ![(X 0 : MvPolynomial (Fin 4) K), X 1]) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [graphHom]
  intro g
  exact ⟨aeval ![(X 0 : MvPolynomial (Fin 4) K), X 1] g, by
    simpa using congrArg (fun φ => φ g) h⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem vanishingIdeal_frobGraph [Infinite K] (n : ℕ) :
    MvPolynomial.vanishingIdeal K (frobGraph K p n : Set (Fin 4 → K)) =
      RingHom.ker (graphHom K (p ^ n)) := by
  ext f
  rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro v
    rw [eval_graphHom, map_zero]
    have := h (graphMap K p n (v 0, v 1)) ⟨_, rfl⟩
    simpa [MvPolynomial.coe_aeval_eq_eval] using this
  · rintro h y ⟨z, rfl⟩
    have := congrArg (eval ![z.1, z.2]) h
    rw [eval_graphHom, map_zero] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this

theorem frobGraph_eq_zeroLocus (n : ℕ) :
    (frobGraph K p n : Set (Fin 4 → K)) = MvPolynomial.zeroLocus K
      (Ideal.span {(X 2 - X 0 ^ p ^ n : MvPolynomial (Fin 4) K), X 3 - X 1 ^ p ^ n}) := by
  ext y
  rw [mem_zeroLocus_span_pair, SetLike.mem_coe, mem_frobGraph_iff]
  simp [sub_eq_zero]

theorem frobGraph_isConnAlgSubgroup [Infinite K] (n : ℕ) :
    IsConnAlgSubgroup (frobGraph K p n : Set (Fin 4 → K)) := by
  refine ⟨⟨⟨_, frobGraph_eq_zeroLocus n⟩, (frobGraph K p n).zero_mem,
    fun x hx y hy => (frobGraph K p n).add_mem hx hy, fun x hx => (frobGraph K p n).neg_mem hx⟩, ?_⟩
  rw [vanishingIdeal_frobGraph]
  exact RingHom.ker_isPrime _

theorem varDim_frobGraph [Infinite K] (n : ℕ) :
    varDim (frobGraph K p n : Set (Fin 4 → K)) = 2 := by
  unfold varDim
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq (vanishingIdeal_frobGraph n)),
    ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerAlgEquivOfSurjective
      (graphHom_surjective (K := K) (p ^ n))).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

end Graph

/-- (E2) `H_j` is a connected sub-module of `ψ⁴` for `ψ_T = Z ^ q`, `q = |Fq| = p ^ r`. -/
theorem specialGraph_isSubModSpecialChar {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*}
    [Field K] [Infinite K] [Algebra Fq K] {p : ℕ} [Fact p.Prime] [CharP K p] {r : ℕ}
    (hq : Fintype.card Fq = p ^ r) (j : ℕ) :
    IsSubModSpecialChar (Fq := Fq) (specialGraph K p r j : Set (Fin 4 → K)) := by
  obtain ⟨h1, h2⟩ := specialGraph_isSubmodule (K := K) (p := p) r j
  refine ⟨frobGraph_isConnAlgSubgroup _, fun y hy => ?_, fun c y hy => ?_⟩
  · rw [hq]; exact h1 y hy
  · have hc : (algebraMap Fq K c) ^ p ^ r = algebraMap Fq K c := by
      rw [← hq, ← map_pow, FiniteField.pow_card]
    exact h2 _ hc y hy

/-! ## E3: the surface `U` -/

section Surface

variable {K : Type*} [Field K]

theorem hyperbolaSq_eq : hyperbolaSq K = hyperbolaSurface K := by
  ext y
  rw [hyperbolaSq, mem_zeroLocus_span_pair]
  simp [hyperbolaSurface, productSurface, hyperbola, sub_eq_zero]

theorem isZarClosed_hyperbolaSq : IsZarClosed (hyperbolaSq K) := ⟨_, rfl⟩

/-- Integral ring maps do not increase the Krull dimension (as in Tau Ceti
`ringKrullDim_le_of_isIntegral`). -/
theorem ringKrullDim_le_of_isIntegral' {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] : ringKrullDim S ≤ ringKrullDim R := by
  have hmono : StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
    intro P Q hPQ
    have h1 : P.asIdeal < Q.asIdeal := hPQ
    exact Ideal.IsIntegral.under_lt_under (R := R) h1
  exact Order.krullDim_le_of_strictMono _ hmono

theorem varDim_hyperbolaSq_le : varDim (hyperbolaSq K) ≤ 2 := by
  set I := MvPolynomial.vanishingIdeal K (hyperbolaSq K)
  set A := MvPolynomial (Fin 4) K ⧸ I
  let mk := Ideal.Quotient.mk I
  let σ : MvPolynomial (Fin 2) K →ₐ[K] A := aeval ![mk (X 0 + X 1), mk (X 2 + X 3)]
  let _ : Algebra (MvPolynomial (Fin 2) K) A := σ.toRingHom.toAlgebra
  have halg : ∀ g, algebraMap (MvPolynomial (Fin 2) K) A g = σ g := fun g => rfl
  have h01 : (1 - X 0 * X 1 : MvPolynomial (Fin 4) K) ∈ I := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    rw [hyperbolaSq, mem_zeroLocus_span_pair] at hy
    have := hy.1
    simp only [map_sub, map_mul, map_one] at this ⊢
    linear_combination -this
  have h23 : (1 - X 2 * X 3 : MvPolynomial (Fin 4) K) ∈ I := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    rw [hyperbolaSq, mem_zeroLocus_span_pair] at hy
    have := hy.2
    simp only [map_sub, map_mul, map_one] at this ⊢
    linear_combination -this
  -- each coordinate is a root of `T ^ 2 - s T + 1`
  have hquad : ∀ (a b : Fin 4) (k : Fin 2), σ (X k) = mk (X a + X b) →
      (1 - X a * X b : MvPolynomial (Fin 4) K) ∈ I →
      IsIntegral (MvPolynomial (Fin 2) K) (mk (X a)) ∧
        IsIntegral (MvPolynomial (Fin 2) K) (mk (X b)) := by
    intro a b k hk hab
    have hmon : (Polynomial.X ^ 2 - Polynomial.C (X k) * Polynomial.X + 1 :
        Polynomial (MvPolynomial (Fin 2) K)).Monic := by
      monicity!
    refine ⟨⟨_, hmon, ?_⟩, ⟨_, hmon, ?_⟩⟩
    · have : mk (X a ^ 2 - (X a + X b) * X a + 1) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        convert hab using 1; ring
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
      rw [show algebraMap (MvPolynomial (Fin 2) K) A (X k) = mk (X a + X b) from hk]
      simpa [map_add, map_sub, map_mul, map_pow] using this
    · have : mk (X b ^ 2 - (X a + X b) * X b + 1) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        convert hab using 1; ring
      simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
      rw [show algebraMap (MvPolynomial (Fin 2) K) A (X k) = mk (X a + X b) from hk]
      simpa [map_add, map_sub, map_mul, map_pow] using this
  have hX : ∀ i : Fin 4, IsIntegral (MvPolynomial (Fin 2) K) (mk (X i)) := by
    have hA := hquad 0 1 0 (by simp [σ]) h01
    have hB := hquad 2 3 1 (by simp [σ]) h23
    intro i
    fin_cases i
    · exact hA.1
    · exact hA.2
    · exact hB.1
    · exact hB.2
  have hint : Algebra.IsIntegral (MvPolynomial (Fin 2) K) A := by
    refine ⟨fun a => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction f using MvPolynomial.induction_on with
    | C c =>
      have : mk (C c) = algebraMap (MvPolynomial (Fin 2) K) A (C c) := by
        rw [halg]; simp [σ, mk]; rfl
      rw [show Ideal.Quotient.mk I (C c) = mk (C c) from rfl, this]
      exact isIntegral_algebraMap
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf => rw [map_mul]; exact hf.mul (hX i)
  unfold varDim
  refine (ringKrullDim_le_of_isIntegral' (R := MvPolynomial (Fin 2) K) (S := A)).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

end Surface

/-! ## E3: the curve `X_j = U ∩ H_j` -/

section Curve

variable {K : Type*} [Field K]

open LaurentPolynomial in
/-- The coordinate algebra map of `x ↦ (x, x⁻¹, x ^ Q, x⁻¹ ^ Q)` into `K[T, T⁻¹]`. -/
def lauHom (K : Type*) [Field K] (Q : ℕ) : MvPolynomial (Fin 4) K →ₐ[K] LaurentPolynomial K :=
  aeval ![T 1, T (-1), T (Q : ℤ), T (-(Q : ℤ))]

open LaurentPolynomial in
theorem eval₂_lauHom (Q : ℕ) (u : Kˣ) (f : MvPolynomial (Fin 4) K) :
    LaurentPolynomial.eval₂ (RingHom.id K) u (lauHom K Q f) =
      eval ![(u : K), (u : K)⁻¹, (u : K) ^ Q, (u : K)⁻¹ ^ Q] f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [lauHom, MvPolynomial.aeval_C, MvPolynomial.eval_C]
    rw [show algebraMap K (LaurentPolynomial K) a = LaurentPolynomial.C a from rfl,
      LaurentPolynomial.eval₂_C]
    rfl
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i
    · simp [lauHom]
    · simp [lauHom]
    · simp [lauHom]
    · simp [lauHom]

/-- The parametrized curve `{(x, x⁻¹, x ^ Q, x⁻¹ ^ Q) : x ≠ 0}`. -/
def torusCurve (K : Type*) [Field K] (Q : ℕ) : Set (Fin 4 → K) :=
  {y | ∃ x : K, x ≠ 0 ∧ y = ![x, x⁻¹, x ^ Q, x⁻¹ ^ Q]}

theorem vanishingIdeal_torusCurve [Infinite K] (Q : ℕ) :
    MvPolynomial.vanishingIdeal K (torusCurve K Q) = RingHom.ker (lauHom K Q) := by
  ext f
  rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow (lauHom K Q f)
    have hroot : ∀ x : K, x ≠ 0 → P.IsRoot x := by
      intro x hx
      have h1 := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x hx)) hP
      rw [LaurentPolynomial.eval₂_toLaurent, map_mul, eval₂_lauHom] at h1
      have h2 : eval ![x, x⁻¹, x ^ Q, x⁻¹ ^ Q] f = 0 := h _ ⟨x, hx, rfl⟩
      simp only [Units.val_mk0] at h1
      rw [h2, zero_mul] at h1
      exact h1
    have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
      (((Set.finite_singleton (0 : K)).infinite_compl).mono fun x hx => hroot x hx)
    rw [hP0, map_zero] at hP
    exact ((LaurentPolynomial.isUnit_T (n : ℤ)).mul_left_eq_zero).1 hP.symm
  · rintro h y ⟨x, hx, rfl⟩
    have := congrArg (LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x hx)) h
    rw [eval₂_lauHom, map_zero] at this
    simpa [MvPolynomial.coe_aeval_eq_eval] using this

variable {p : ℕ} [Fact p.Prime] [CharP K p]

theorem specialCurve_eq_torusCurve (r j : ℕ) :
    specialCurve K p r j = torusCurve K ((p ^ r) ^ j) :=
  specialCurve_eq r j

theorem specialCurve_vanishingIdeal_isPrime [Infinite K] (r j : ℕ) :
    (MvPolynomial.vanishingIdeal K (specialCurve K p r j)).IsPrime := by
  rw [specialCurve_eq_torusCurve, vanishingIdeal_torusCurve]
  exact RingHom.ker_isPrime _

theorem hyperbolaSq_inter_eq (r j : ℕ) :
    hyperbolaSq K ∩ transl 0 (specialGraph K p r j : Set (Fin 4 → K)) = specialCurve K p r j := by
  rw [transl_zero, hyperbolaSq_eq]

theorem specialCurve_isIrred [Infinite K] (r j : ℕ) : IsIrred (specialCurve K p r j) :=
  ⟨isZarClosed_inter (hyperbolaSq_eq (K := K) ▸ isZarClosed_hyperbolaSq)
    ⟨_, frobGraph_eq_zeroLocus (r * j)⟩, specialCurve_vanishingIdeal_isPrime r j⟩

/-- `X_j` is an irreducible component of `U ∩ (0 + H_j)` (it is the whole intersection). -/
theorem specialCurve_isComponentOf [Infinite K] (r j : ℕ) :
    IsComponentOf (specialCurve K p r j)
      (hyperbolaSq K ∩ transl 0 (specialGraph K p r j : Set (Fin 4 → K))) := by
  rw [hyperbolaSq_inter_eq]
  exact ⟨specialCurve_isIrred r j, le_rfl, fun X' _ h1 h2 => le_antisymm h2 h1⟩

theorem one_mem_specialCurve (r j : ℕ) : (![1, 1, 1, 1] : Fin 4 → K) ∈ specialCurve K p r j := by
  rw [specialCurve_eq]
  exact ⟨1, one_ne_zero, by simp⟩

theorem varDim_specialCurve_pos [Infinite K] (r j : ℕ) : 0 < varDim (specialCurve K p r j) := by
  set Xc := specialCurve K p r j
  classical
  set I := MvPolynomial.vanishingIdeal K Xc
  have : I.IsPrime := specialCurve_vanishingIdeal_isPrime r j
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hcX : (![c, c⁻¹, c ^ (p ^ r) ^ j, c⁻¹ ^ (p ^ r) ^ j] : Fin 4 → K) ∈ Xc := by
    show _ ∈ specialCurve K p r j
    rw [specialCurve_eq]; exact ⟨c, hc.1, rfl⟩
  have hle : I ≤ RingHom.ker (eval (![1, 1, 1, 1] : Fin 4 → K)) := by
    intro f hf
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hf
    exact hf _ (one_mem_specialCurve r j)
  let ev := Ideal.Quotient.lift I (eval (![1, 1, 1, 1] : Fin 4 → K)) hle
  unfold varDim ringKrullDim
  rw [Order.krullDim_pos_iff]
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨RingHom.ker ev, RingHom.ker_isPrime _⟩, ?_⟩
  show (⊥ : Ideal _) < RingHom.ker ev
  refine bot_lt_iff_ne_bot.2 fun h => ?_
  have hmem : Ideal.Quotient.mk I (X 0 - 1) ∈ RingHom.ker ev := by
    rw [RingHom.mem_ker]
    show eval (![1, 1, 1, 1] : Fin 4 → K) (X 0 - 1) = 0
    simp
  rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.mem_vanishingIdeal_iff] at hmem
  have := hmem _ hcX
  simp [sub_eq_zero] at this
  exact hc.2 this

end Curve

/-! ## Assembly -/

theorem dim_ineq (a c : WithBot ℕ∞) (ha : a ≤ 2) (hc : 0 < c) : a + 2 < c + 4 := by
  induction c with
  | bot => exact absurd hc (not_lt.2 bot_le)
  | coe c =>
    induction a with
    | bot =>
      rw [WithBot.bot_add]
      exact WithBot.bot_lt_coe (c + 4)
    | coe a =>
      have ha' : a ≤ 2 := WithBot.coe_le_coe.1 ha
      have hc' : 0 < c := by exact_mod_cast hc
      have h1 : 1 ≤ c := Order.one_le_iff_pos.2 hc'
      have : a + 2 < c + 4 := by
        calc a + 2 ≤ 2 + 2 := by gcongr
        _ < 1 + 4 := by decide
        _ ≤ c + 4 := by gcongr
      exact WithBot.coe_lt_coe.2 this

/-- **`prop:specialchar` (Theorem E)**, the frozen `specialchar_counterexample`. -/
theorem specialchar_counterexample_proof {Fq : Type*} [Field Fq] [Fintype Fq] {K : Type*}
    [Field K] [IsAlgClosed K] [Algebra Fq K] :
    ¬ ∃ 𝒥 : Set (Set (Fin 4 → K)), 𝒥.Finite ∧
      (∀ H ∈ 𝒥, IsSubModSpecialChar (Fq := Fq) H ∧ H ≠ Set.univ) ∧
      ∀ J : Set (Fin 4 → K), IsSubModSpecialChar (Fq := Fq) J → ∀ (γ : Fin 4 → K)
        (X : Set (Fin 4 → K)), IsComponentOf X (hyperbolaSq K ∩ transl γ J) →
        varDim (hyperbolaSq K) + varDim J < varDim X + 4 →
        ∃ H ∈ 𝒥, ∀ x₀ ∈ X, X ⊆ transl x₀ H ∧
          varDim X + varDim H ≤ varDim (hyperbolaSq K) + varDim J := by
  rintro ⟨𝒥, h𝒥fin, h𝒥, hprop⟩
  -- the characteristic
  set p := ringChar Fq
  have : CharP Fq p := ringChar.charP Fq
  obtain ⟨r, hp, hq⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  -- the family of additive subgroups
  let 𝒥' : Set (AddSubgroup (Fin 4 → K)) := {S | (S : Set (Fin 4 → K)) ∈ 𝒥}
  have h𝒥' : 𝒥'.Finite := h𝒥fin.preimage SetLike.coe_injective.injOn
  have htop := specialChar_weakCIT_fails (K := K) (p := p) (r := r) r.pos 𝒥' h𝒥' (by
    intro j _
    have hJ := specialGraph_isSubModSpecialChar (Fq := Fq) (K := K) hq j
    have hdim : varDim (hyperbolaSq K) + varDim (specialGraph K p r j : Set (Fin 4 → K)) <
        varDim (specialCurve K p r j) + 4 := by
      rw [specialGraph, varDim_frobGraph]
      exact dim_ineq _ _ varDim_hyperbolaSq_le (varDim_specialCurve_pos r j)
    obtain ⟨H, hH, hcov⟩ := hprop _ hJ 0 _ (specialCurve_isComponentOf r j) hdim
    refine ⟨toAddSubgroup H (h𝒥 H hH).1, hH, ![1, 1, 1, 1], fun x hx => ?_⟩
    obtain ⟨h, hh, rfl⟩ := (hcov _ (one_mem_specialCurve r j)).1 hx
    show _ ∈ H
    rwa [add_sub_cancel_left])
  exact (h𝒥 _ htop).2 rfl

end

end WeakZilberPink.Proofs.SpecialChar

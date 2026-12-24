module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Unified.Drinfeld.PhaseC
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Quotient
public import TauCeti.Topology.KrullDimension.Basic
public import TauCeti.Topology.KrullDimension.ClosedCover
public import TauCeti.Topology.KrullDimension.Irreducible
public import TauCeti.Topology.KrullDimension.Local
public import TauCeti.Topology.PureDimension

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `lem:structure`(a): `S_L` is a connected algebraic subgroup of dimension `dim L`

Task S1 of `goals/weak-zilber-pink/STATEMENTS.md` §4 (`opus-wz-s1`). We prove
`WeakZilberPink.lieSet_isConnAlgSubgroup_proof`, with the exact type of the frozen
`WeakZilberPink.lieSet_isConnAlgSubgroup` (`lean/WeakZilberPink/Statement.lean`).

## Proof

Write `p = char Fq`. Every `m_i` is a power `p^{k_i}` (`m_i` is the inseparable degree of the
finite extension `E_{φ_i}/k`) and every `β_i = dQ_i` is nonzero (a nonzero morphism of Drinfeld
modules of generic characteristic is separable, `IsMorphG.coeff_zero_ne_zero`). Hence `ν` is
additive and `S_L = ν^{-1}(L ⊗ C)` is an additive subgroup, cut out by the additive polynomials
`∑_{i ∈ I_λ} c_i β_i X_i^{m_i}`.

Put `M = p^K` with `K = ∑ k_i` and `e_i = M / m_i`. The set
`V = {u | (β_i u_i^M)_i ∈ L ⊗ C}` is a `C`-subspace (Frobenius is additive and `(a u)^M = a^M u^M`)
and `S_L = F(V)` for the polynomial map `F(u)_i = u_i^{e_i}` (`C` is algebraically closed, so
`e_i`-th roots exist). Choosing a linear parametrization `P : C^d ≅ V`, the ring map
`Θ : C[X_1..X_n] → C[Y_1..Y_d]`, `g ↦ g ∘ F ∘ P` has kernel `I(S_L)` (`C` is infinite), so
`I(S_L)` is prime, and `C[Y]` is integral over the image (each `Y_j` is a linear combination of the
`ℓ_i = P(Y)_i`, and `ℓ_i^{e_i} = Θ(X_i)`). Therefore `dim C[X]/I(S_L) = dim C[Y] = d`
(`TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul`). Finally `d = dim_C V = dim_C (L ⊗ C)`
(the map `u ↦ (β_i u_i^M)` is a Frobenius-semilinear bijection `V → L ⊗ C`) and
`dim_C (L ⊗ C) = dim_{k̄} L` (base change of a linear system, `finrank_subspace_baseChange`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

/-! ## 1. Images of linear subspaces under coordinatewise power maps -/

section PowImage

variable {C : Type*} [Field C] [Infinite C] {n : ℕ}

/-- The coordinatewise power map `F(u)_i = u_i^{e_i}`. -/
def powMap (e : Fin n → ℕ) (u : Fin n → C) : Fin n → C := fun i => u i ^ e i

/-- The image of a linear subspace under a coordinatewise power map (all `e_i ≥ 1`) has prime
vanishing ideal, and its coordinate ring has Krull dimension `dim V`. -/
theorem powImage_prime_dim (V : Submodule C (Fin n → C)) (e : Fin n → ℕ) (he : ∀ i, 0 < e i) :
    (MvPolynomial.vanishingIdeal C (powMap e '' (V : Set (Fin n → C)))).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin n) C ⧸
        MvPolynomial.vanishingIdeal C (powMap e '' (V : Set (Fin n → C)))) =
        (Module.finrank C V : WithBot ℕ∞) := by
  classical
  set d := Module.finrank C V
  set X := powMap e '' (V : Set (Fin n → C))
  let b : Module.Basis (Fin d) C V := Module.finBasis C V
  let P : (Fin d → C) →ₗ[C] (Fin n → C) := V.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hPinj : Function.Injective P := Subtype.val_injective.comp b.equivFun.symm.injective
  have hPmem : ∀ v, v ∈ V ↔ ∃ y, P y = v := by
    intro v
    constructor
    · intro hv
      exact ⟨b.equivFun ⟨v, hv⟩, by simp [P]⟩
    · rintro ⟨y, rfl⟩
      exact (b.equivFun.symm y).2
  have hPapp : ∀ y i, P y i = ∑ j, y j * (b j : Fin n → C) i := by
    intro y i
    simp [P, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  let ℓ : Fin n → MvPolynomial (Fin d) C := fun i =>
    ∑ j, MvPolynomial.C ((b j : Fin n → C) i) * MvPolynomial.X j
  have hℓ : ∀ y i, MvPolynomial.eval y (ℓ i) = P y i := by
    intro y i
    simp [ℓ, hPapp, mul_comm]
  let Θ : MvPolynomial (Fin n) C →ₐ[C] MvPolynomial (Fin d) C :=
    MvPolynomial.aeval fun i => ℓ i ^ e i
  have hΘ : ∀ y g, MvPolynomial.eval y (Θ g) = MvPolynomial.eval (powMap e (P y)) g := by
    intro y g
    induction g using MvPolynomial.induction_on with
    | C a => simp [Θ]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul, hf]
      simp [Θ, hℓ, powMap]
  have hker : RingHom.ker (Θ : MvPolynomial (Fin n) C →+* MvPolynomial (Fin d) C) =
      MvPolynomial.vanishingIdeal C X := by
    ext g
    rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro hg x hx
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := (hPmem v).1 hv
      change MvPolynomial.eval _ g = 0
      rw [← hΘ]
      change MvPolynomial.eval y (Θ g) = 0
      rw [show Θ g = 0 from hg, map_zero]
    · intro hg
      change Θ g = 0
      refine MvPolynomial.funext fun y => ?_
      rw [hΘ, map_zero]
      exact hg _ ⟨P y, (hPmem _).2 ⟨y, rfl⟩, rfl⟩
  refine ⟨hker ▸ RingHom.ker_isPrime _, ?_⟩
  -- the induced injective map `C[X]/I(X) → C[Y]`
  let Θ' : (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X) →+*
      MvPolynomial (Fin d) C :=
    Ideal.Quotient.lift _ (Θ : MvPolynomial (Fin n) C →+* MvPolynomial (Fin d) C)
      (fun g hg => by rw [← hker] at hg; exact hg)
  have hinj : Function.Injective Θ' :=
    RingHom.lift_injective_of_ker_le_ideal (MvPolynomial.vanishingIdeal C X) _ hker.le
  let _ : Algebra (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (MvPolynomial (Fin d) C) := Θ'.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (MvPolynomial (Fin d) C) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hΘ'mk : ∀ g, algebraMap (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (MvPolynomial (Fin d) C) (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal C X) g) = Θ g := fun g => rfl
  have hCint : ∀ a : C, IsIntegral (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (MvPolynomial.C a : MvPolynomial (Fin d) C) := by
    intro a
    have : (MvPolynomial.C a : MvPolynomial (Fin d) C) =
        algebraMap (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X) _
          (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal C X) (MvPolynomial.C a)) := by
      rw [hΘ'mk]; simp [Θ]
    rw [this]
    exact isIntegral_algebraMap
  have hℓint : ∀ i, IsIntegral (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (ℓ i) := by
    intro i
    refine IsIntegral.of_pow (he i) ?_
    have : ℓ i ^ e i = algebraMap (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X) _
          (Ideal.Quotient.mk (MvPolynomial.vanishingIdeal C X) (MvPolynomial.X i)) := by
      rw [hΘ'mk]; simp [Θ]
    rw [this]
    exact isIntegral_algebraMap
  obtain ⟨Q, hQ⟩ := LinearMap.exists_leftInverse_of_injective P (LinearMap.ker_eq_bot.2 hPinj)
  have hXint : ∀ j, IsIntegral (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (MvPolynomial.X j : MvPolynomial (Fin d) C) := by
    intro j
    have hX : (MvPolynomial.X j : MvPolynomial (Fin d) C) =
        ∑ i, MvPolynomial.C (Q (Pi.single i 1) j) * ℓ i := by
      refine MvPolynomial.funext fun y => ?_
      have hQy : Q (P y) = y := congrFun (congrArg DFunLike.coe hQ) y
      have hsum : P y = ∑ i, P y i • (Pi.single i (1 : C) : Fin n → C) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      simp only [MvPolynomial.eval_X, map_sum, map_mul, MvPolynomial.eval_C, hℓ]
      conv_lhs => rw [← hQy, hsum]
      simp [map_sum, Finset.sum_apply, mul_comm]
    rw [hX]
    exact IsIntegral.sum _ fun i _ => (hCint _).mul (hℓint i)
  have : Algebra.IsIntegral (MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (MvPolynomial (Fin d) C) := by
    constructor
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact hCint a
    | add f g hf hg => exact hf.add hg
    | mul_X f j hf => exact hf.mul (hXint j)
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := MvPolynomial (Fin n) C ⧸ MvPolynomial.vanishingIdeal C X)
      (S := MvPolynomial (Fin d) C),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

end PowImage

/-! ## 2. The facts on `G`: `m_i = p^{k_i}`, `β_i ≠ 0`, characteristic -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

namespace LieSetProof

variable (G : ProdModule Fq Kb)

theorem beta_ne_zero (i : Fin G.n) : G.β i ≠ 0 :=
  IsMorphG.coeff_zero_ne_zero (G.cd.iso_morph i) (G.cd.iso_ne i)

theorem m_eq_pow (i : Fin G.n) : ∃ k, G.m i = ringChar Fq ^ k := by
  rw [ProdModule.m, (G.N i).m_eq]
  exact finInsepDegree_eq_ringChar_pow _ (endField_finiteDimensional_rel _ (G.s_eq i))

theorem charP_of_alg (C : Type*) [Field C] [Algebra Kb C] : CharP C (ringChar Fq) := by
  have : CharP Fq (ringChar Fq) := ringChar.charP Fq
  let f : Fq →+* C := (algebraMap Kb C).comp
    ((algebraMap (RatFunc Fq) Kb).comp (algebraMap Fq (RatFunc Fq)))
  exact charP_of_injective_ringHom (f := f) f.injective _

theorem prime_ringChar : (ringChar Fq).Prime := CharP.char_is_prime Fq (ringChar Fq)

theorem expChar_of_alg (C : Type*) [Field C] [Algebra Kb C] : ExpChar C (ringChar Fq) := by
  have := charP_of_alg (Fq := Fq) (Kb := Kb) C
  exact ExpChar.prime (prime_ringChar (Fq := Fq))

theorem frob_add {C : Type*} [Field C] [Algebra Kb C] (k : ℕ) (x y : C) :
    (x + y) ^ ringChar Fq ^ k = x ^ ringChar Fq ^ k + y ^ ringChar Fq ^ k := by
  have := expChar_of_alg (Fq := Fq) (Kb := Kb) C
  exact add_pow_expChar_pow x y _ k

theorem frob_neg {C : Type*} [Field C] [Algebra Kb C] (k : ℕ) (x : C) :
    (-x) ^ ringChar Fq ^ k = -x ^ ringChar Fq ^ k := by
  refine (eq_neg_of_add_eq_zero_right ?_)
  rw [← frob_add (Kb := Kb), add_neg_cancel, zero_pow]
  exact pow_ne_zero _ (prime_ringChar (Fq := Fq)).ne_zero

theorem frob_injective {C : Type*} [Field C] [Algebra Kb C] (k : ℕ) :
    Function.Injective fun x : C => x ^ ringChar Fq ^ k := by
  intro x y h
  have h' : (x - y) ^ ringChar Fq ^ k = 0 := by
    rw [sub_eq_add_neg, frob_add (Kb := Kb), frob_neg (Kb := Kb)]
    simp only at h
    rw [h, add_neg_cancel]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (prime_ringChar (Fq := Fq)).ne_zero) |>.1 h')

/-- `k_i` with `m_i = p^{k_i}`. -/
def kexp (i : Fin G.n) : ℕ := (m_eq_pow G i).choose

theorem m_eq (i : Fin G.n) : G.m i = ringChar Fq ^ kexp G i := (m_eq_pow G i).choose_spec

/-- `K = ∑ k_i`, `M = p^K`. -/
def Ktot : ℕ := ∑ i, kexp G i

/-- `e_i = p^{K - k_i}`, so that `m_i e_i = M`. -/
def eexp (i : Fin G.n) : ℕ := ringChar Fq ^ (Ktot G - kexp G i)

theorem m_mul_eexp (i : Fin G.n) : G.m i * eexp G i = ringChar Fq ^ Ktot G := by
  rw [m_eq, eexp, ← pow_add]
  congr 1
  have : kexp G i ≤ Ktot G :=
    Finset.single_le_sum (f := kexp G) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem eexp_pos (i : Fin G.n) : 0 < eexp G i :=
  Nat.pos_of_ne_zero (pow_ne_zero _ (prime_ringChar (Fq := Fq)).ne_zero)

theorem mem_subspace_iff (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A]
    (v : Fin G.n → A) : v ∈ R.subspace A ↔
      ∀ lam, ∀ c ∈ R.R lam, ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) * v i.1 = 0 := by
  simp [RelSys.subspace, Submodule.mem_iInf, form, LinearMap.sum_apply, Algebra.smul_def]

theorem nu_eq {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) (i : Fin G.n) :
    G.nu x i = algebraMap Kb A (G.β i) * x i ^ ringChar Fq ^ kexp G i := by
  rw [nu, m_eq]

theorem nu_add {C : Type*} [Field C] [Algebra Kb C] (x y : Fin G.n → C) :
    G.nu (x + y) = G.nu x + G.nu y := by
  funext i
  simp only [nu_eq, Pi.add_apply, frob_add (Kb := Kb), mul_add]

theorem nu_neg {C : Type*} [Field C] [Algebra Kb C] (x : Fin G.n → C) :
    G.nu (-x) = -G.nu x := by
  funext i
  simp only [nu_eq, Pi.neg_apply, frob_neg (Kb := Kb), mul_neg]

variable {G}
variable (C : Type*) [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- `V = {u | (β_i u_i^M)_i ∈ L ⊗ C}`, a `C`-subspace. -/
def twistSub (R : G.RelSys) : Submodule C (Fin G.n → C) where
  carrier := {u | (fun i => algebraMap Kb C (G.β i) * u i ^ (ringChar Fq ^ Ktot G)) ∈ R.subspace C}
  add_mem' := by
    intro u v hu hv
    have := (R.subspace C).add_mem hu hv
    rw [Set.mem_ofPred_eq]
    convert this using 1
    funext i
    simp only [Pi.add_apply, frob_add (Kb := Kb), mul_add]
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    convert (R.subspace C).zero_mem using 1
    funext i
    simp [zero_pow (pow_ne_zero _ (prime_ringChar (Fq := Fq)).ne_zero)]
  smul_mem' := by
    intro a u hu
    have := (R.subspace C).smul_mem (a ^ ringChar Fq ^ Ktot G) hu
    rw [Set.mem_ofPred_eq]
    convert this using 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    ring

/-! ## 3. `S_L` -/

theorem lieSet_add (R : G.RelSys) {x y : Fin G.n → C} (hx : x ∈ R.lieSet C)
    (hy : y ∈ R.lieSet C) : x + y ∈ R.lieSet C := by
  change G.nu (x + y) ∈ R.subspace C
  rw [nu_add]
  exact (R.subspace C).add_mem hx hy

theorem lieSet_neg (R : G.RelSys) {x : Fin G.n → C} (hx : x ∈ R.lieSet C) :
    -x ∈ R.lieSet C := by
  change G.nu (-x) ∈ R.subspace C
  rw [nu_neg]
  exact (R.subspace C).neg_mem hx

theorem lieSet_zero (R : G.RelSys) : (0 : Fin G.n → C) ∈ R.lieSet C := by
  change G.nu 0 ∈ R.subspace C
  convert (R.subspace C).zero_mem using 1
  funext i
  simp [nu_eq, zero_pow (pow_ne_zero _ (prime_ringChar (Fq := Fq)).ne_zero)]

theorem lieSet_isZarClosed (R : G.RelSys) : IsZarClosed (R.lieSet C) := by
  classical
  let S : Set (MvPolynomial (Fin G.n) C) := {f | ∃ lam, ∃ c ∈ R.R lam,
    f = ∑ i : G.Idx lam, MvPolynomial.C (algebraMap Kb C ((c i : Kb) * G.β i.1)) *
      MvPolynomial.X i.1 ^ G.m i.1}
  have heval : ∀ (x : Fin G.n → C) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam),
      MvPolynomial.aeval x (∑ i : G.Idx lam, MvPolynomial.C (algebraMap Kb C ((c i : Kb) *
        G.β i.1)) * MvPolynomial.X i.1 ^ G.m i.1) =
        ∑ i : G.Idx lam, algebraMap Kb C (c i : Kb) * G.nu x i.1 := by
    intro x lam c
    simp [nu, map_mul, mul_assoc]
  refine ⟨Ideal.span S, Set.ext fun x => ?_⟩
  rw [MvPolynomial.mem_zeroLocus_iff]
  change G.nu x ∈ R.subspace C ↔ _
  rw [mem_subspace_iff]
  constructor
  · intro h f hf
    have hle : Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin G.n) C →ₐ[C] C) := by
      rw [Ideal.span_le]
      rintro f ⟨lam, c, hc, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rw [heval]
      exact h lam c hc
    exact hle hf
  · intro h lam c hc
    rw [← heval]
    exact h _ (Ideal.subset_span ⟨lam, c, hc, rfl⟩)

theorem lieSet_eq_image (R : G.RelSys) :
    R.lieSet C = powMap (eexp G) '' (twistSub C R : Set (Fin G.n → C)) := by
  have hM : ∀ (i : Fin G.n) (u : Fin G.n → C), algebraMap Kb C (G.β i) * u i ^ ringChar Fq ^ Ktot G =
      G.nu (powMap (eexp G) u) i := fun i u => by
    rw [nu, powMap, ← m_mul_eexp G i, mul_comm (G.m i), pow_mul]
  ext x
  constructor
  · intro hx
    choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (x i) (eexp_pos G i)
    have hxu : powMap (eexp G) u = x := funext hu
    refine ⟨u, ?_, hxu⟩
    have h1 : (fun i => algebraMap Kb C (G.β i) * u i ^ ringChar Fq ^ Ktot G) = G.nu x :=
      funext fun i => by rw [hM, hxu]
    change (fun i => _) ∈ R.subspace C
    rw [h1]
    exact hx
  · rintro ⟨u, hu, rfl⟩
    have h1 : (fun i => algebraMap Kb C (G.β i) * u i ^ ringChar Fq ^ Ktot G) =
        G.nu (powMap (eexp G) u) := funext fun i => hM i u
    change G.nu _ ∈ R.subspace C
    rw [← h1]
    exact hu

theorem finrank_twistSub (R : G.RelSys) :
    Module.finrank C (twistSub C R) = Module.finrank C (R.subspace C) := by
  have hMpos : 0 < ringChar Fq ^ Ktot G := pow_pos (prime_ringChar (Fq := Fq)).pos _
  have hβ : ∀ i, algebraMap Kb C (G.β i) ≠ 0 := fun i => (map_ne_zero _).2 (beta_ne_zero G i)
  let f : twistSub C R →+ R.subspace C :=
    { toFun := fun u => ⟨fun i => algebraMap Kb C (G.β i) *
          (u : Fin G.n → C) i ^ ringChar Fq ^ Ktot G, u.2⟩
      map_zero' := by
        ext i
        simp [zero_pow hMpos.ne']
      map_add' := by
        intro u v
        ext i
        simp [frob_add (Kb := Kb), mul_add] }
  have hf : ∀ u i, ((f u : R.subspace C) : Fin G.n → C) i =
      algebraMap Kb C (G.β i) * (u : Fin G.n → C) i ^ ringChar Fq ^ Ktot G := fun _ _ => rfl
  have hinj : Function.Injective f := by
    intro u v h
    ext i
    have := congrArg (fun w : R.subspace C => (w : Fin G.n → C) i) h
    simp only [hf] at this
    exact frob_injective (Kb := Kb) _ (mul_left_cancel₀ (hβ i) this)
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    choose u hu using fun i =>
      IsAlgClosed.exists_pow_nat_eq (v i / algebraMap Kb C (G.β i)) hMpos
    have hv' : (fun i => algebraMap Kb C (G.β i) * u i ^ ringChar Fq ^ Ktot G) = v :=
      funext fun i => by rw [hu, mul_div_cancel₀ _ (hβ i)]
    refine ⟨⟨u, ?_⟩, ?_⟩
    · change (fun i => _) ∈ R.subspace C
      rw [hv']
      exact hv
    · ext i
      exact congrFun hv' i
  let j := AddEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hi : Function.Bijective fun a : C => a ^ ringChar Fq ^ Ktot G :=
    ⟨frob_injective (Kb := Kb) _, fun a => IsAlgClosed.exists_pow_nat_eq a hMpos⟩
  have hc : ∀ (a : C) (u : twistSub C R), j (a • u) = (a ^ ringChar Fq ^ Ktot G) • j u := by
    intro a u
    ext i
    change ((f (a • u) : R.subspace C) : Fin G.n → C) i = _ * ((f u : R.subspace C) : Fin G.n → C) i
    simp only [hf, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  unfold Module.finrank
  rw [rank_eq_of_equiv_equiv _ j hi hc]

/-- The coefficient vectors in `k̄^n` of the relations `c ∈ R_λ` (zero outside `I_λ`). -/
def relVecs (R : G.RelSys) : Set (Fin G.n → Kb) :=
  {a | ∃ lam, ∃ c ∈ R.R lam, a = fun i => if h : G.cd.cls i = lam then (c ⟨i, h⟩ : Kb) else 0}

/-- The pairing `a ↦ ∑ a_i v_i`, `k̄`-linear in `a ∈ k̄^n`, for `v ∈ A^n`. -/
def pairing {A : Type*} [CommRing A] [Algebra Kb A] (v : Fin G.n → A) :
    (Fin G.n → Kb) →ₗ[Kb] A where
  toFun a := ∑ i, algebraMap Kb A (a i) * v i
  map_add' a a' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' t a := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply,
      Algebra.smul_def, mul_assoc, ← Finset.mul_sum]

theorem mem_subspace_iff_relVecs (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A]
    (v : Fin G.n → A) : v ∈ R.subspace A ↔ ∀ a ∈ relVecs R, pairing v a = 0 := by
  classical
  have hsum : ∀ (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam),
      pairing v (fun i => if h : G.cd.cls i = lam then (c ⟨i, h⟩ : Kb) else 0) =
        ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) * v i.1 := by
    intro lam c
    change ∑ i, algebraMap Kb A (if h : G.cd.cls i = lam then (c ⟨i, h⟩ : Kb) else 0) * v i = _
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => G.cd.cls i = lam),
      Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ G.cd.cls i = lam)
        (fun i hi => by simp [(Finset.mem_filter.1 hi).2]), add_zero,
      ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    exact Finset.sum_congr rfl fun i _ => by simp [i.2]
  rw [mem_subspace_iff]
  constructor
  · rintro h a ⟨lam, c, hc, rfl⟩
    rw [hsum]
    exact h lam c hc
  · intro h lam c hc
    rw [← hsum]
    exact h _ ⟨lam, c, hc, rfl⟩

/-- `dim_A (L ⊗ A) = n - dim_{k̄} ⟨relVecs⟩` for every field `A ⊇ k̄`. -/
theorem finrank_subspace_eq (R : G.RelSys) (A : Type*) [Field A] [Algebra Kb A] :
    Module.finrank A (R.subspace A) =
      G.n - Module.finrank Kb (Submodule.span Kb (relVecs R)) := by
  classical
  set U := Submodule.span Kb (relVecs R)
  let b := Module.finBasis Kb U
  let r := Module.finrank Kb U
  let M : Matrix (Fin r) (Fin G.n) A := fun k i => algebraMap Kb A ((b k : Fin G.n → Kb) i)
  have hker : R.subspace A = LinearMap.ker M.mulVecLin := by
    ext v
    rw [mem_subspace_iff_relVecs, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h
      funext k
      have : pairing v (b k : Fin G.n → Kb) = 0 := by
        have hU : ∀ a ∈ U, pairing v a = 0 := fun a ha => by
          induction ha using Submodule.span_induction with
          | mem a ha => exact h a ha
          | zero => exact map_zero _
          | add a a' _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
          | smul t a _ h1 => rw [map_smul, h1, smul_zero]
        exact hU _ (b k).2
      simpa [Matrix.mulVec, dotProduct, pairing, M] using this
    · intro h a ha
      have hk : ∀ k, pairing v (b k : Fin G.n → Kb) = 0 := fun k => by
        have := congrFun h k
        simpa [Matrix.mulVec, dotProduct, pairing, M] using this
      have hrepr := b.sum_repr ⟨a, Submodule.subset_span ha⟩
      have : a = ∑ k, b.repr ⟨a, Submodule.subset_span ha⟩ k • (b k : Fin G.n → Kb) := by
        calc a = ((⟨a, Submodule.subset_span ha⟩ : U) : Fin G.n → Kb) := rfl
          _ = _ := by rw [← hrepr]
          _ = _ := by rw [Submodule.coe_sum]; rfl
      rw [this, map_sum]
      simp [map_smul, hk]
  have hind : LinearIndependent Kb fun k => (b k : Fin G.n → Kb) :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have : FaithfulSMul Kb A :=
    (faithfulSMul_iff_algebraMap_injective Kb A).2 (algebraMap Kb A).injective
  have hindA : LinearIndependent A M.row := by
    have := (linearIndependent_algebraMap_comp_iff (R := Kb) (S := A)).2 hind
    exact this
  have hrank : M.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hindA, Fintype.card_fin]
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← Matrix.rank, hrank, Module.finrank_fin_fun, ← hker] at h
  change Module.finrank A (R.subspace A) = G.n - r
  omega

/-- Base change of the linear system `L = R^⊥` from `k̄` to `C`: `dim_C (L ⊗ C) = dim_{k̄} L`. -/
theorem finrank_subspace_baseChange (R : G.RelSys) :
    Module.finrank C (R.subspace C) = R.dim := by
  rw [RelSys.dim, finrank_subspace_eq, finrank_subspace_eq]

end LieSetProof

open LieSetProof in
/-- **`lem:structure`(a).** "`S_L` is an irreducible algebraic subgroup of `Lie G` of dimension
`d = dim L`." Exact type of the frozen `WeakZilberPink.lieSet_isConnAlgSubgroup`. -/
theorem lieSet_isConnAlgSubgroup_proof (G : ProdModule Fq Kb) {C : Type u} [Field C]
    [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys) :
    IsConnAlgSubgroup (R.lieSet C) ∧ varDim (R.lieSet C) = (R.dim : WithBot ℕ∞) := by
  have he : ∀ i, 0 < eexp G i := fun i => Nat.pos_of_ne_zero (by
    have : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
    exact pow_ne_zero _ (Fact.out : (ringChar Fq).Prime).ne_zero)
  obtain ⟨hprime, hdim⟩ := powImage_prime_dim (twistSub C R) (eexp G) he
  rw [← lieSet_eq_image] at hprime hdim
  refine ⟨⟨⟨lieSet_isZarClosed C R, lieSet_zero C R, fun x hx y hy => lieSet_add C R hx hy,
    fun x hx => lieSet_neg C R hx⟩, hprime⟩, ?_⟩
  rw [varDim, hdim, finrank_twistSub, finrank_subspace_baseChange]

end

end WeakZilberPink

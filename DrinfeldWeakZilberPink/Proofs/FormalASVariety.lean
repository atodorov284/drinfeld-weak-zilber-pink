module

public import DrinfeldWeakZilberPink.Foundations.FormalASProof
public import DrinfeldWeakZilberPink.Infra.VarDim
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.Ideal.Height
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.KrullDimension.Fiber
public import TauCeti.RingTheory.KrullDimension.Integral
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

/-!
# `thm:formalAS`, second and third assertions (task C2)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 2, task C2.
Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:formalAS`
and eq. `eq:trdegdim`.

* `card_le_varDim_of_point`: a point `z` of `V(I)` with coordinates in a field `L ⊇ C` has at most
  `dim V(I)` algebraically independent coordinates (`trdeg ≤ dim W`, eq. `eq:trdegdim`).
* `relSysOf_sat`: `x` satisfies its own relation system (`ν(x) ∈ L_x ⊗ A`).
* `formalAS_variety_proof`: the frozen statement `WeakZilberPink.formalAS_variety`, from
  `formalAS_proof`. For the third assertion one takes `L = L_x`: `e_G(x)` lies on `H_{L_x}` by the
  definition of `specialIdeal`, and `h + dim L_x ≤ dim W` is the second assertion.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

/-- **`eq:trdegdim`.** If `z ∈ L^σ` (`L ⊇ C` a field) lies on `V(I)`, then any family of
`C`-algebraically independent coordinates of `z` has at most `dim V(I)` members. -/
theorem card_le_varDim_of_point {σ C L : Type*} [Finite σ] [Field C] [IsAlgClosed C] [Field L]
    [Algebra C L] (I : Ideal (MvPolynomial σ C)) (z : σ → L)
    (hz : ∀ f ∈ I, MvPolynomial.aeval z f = 0)
    (s : Finset σ) (hs : AlgebraicIndependent C (fun j : s => z j)) :
    (s.card : WithBot ℕ∞) ≤ varDim (MvPolynomial.zeroLocus C I) := by
  classical
  rw [varDim_zeroLocus_eq_ringKrullDim]
  let ev : MvPolynomial σ C →ₐ[C] L := MvPolynomial.aeval z
  let R := ev.range
  let q : MvPolynomial σ C ⧸ I →+* R :=
    Ideal.Quotient.lift I ev.rangeRestrict.toRingHom fun P hP => by
      apply Subtype.ext; exact hz P hP
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨P, hP⟩ := ev.rangeRestrict_surjective y
    exact ⟨Ideal.Quotient.mk I P, hP⟩
  have hdim := ringKrullDim_le_of_surjective (R := MvPolynomial σ C ⧸ I) (S := R) q hq
  have : Algebra.FiniteType C R :=
    Algebra.FiniteType.of_surjective ev.rangeRestrict ev.rangeRestrict_surjective
  have hR := TauCeti.ringKrullDim_eq_toNat_trdeg C R
  let y : s → R := fun j => ⟨z j, MvPolynomial.X j.1, by simp [ev]⟩
  have hy : AlgebraicIndependent C y := AlgebraicIndependent.of_comp R.val hs
  have hcard := hy.lift_cardinalMk_le_trdeg
  have hfin := trdeg_lt_aleph0_of_finiteType (R := C) (S := R)
  have hle : s.card ≤ (Algebra.trdeg C R).toNat := by
    have := Cardinal.toNat_le_toNat hcard (Cardinal.lift_lt_aleph0.2 hfin)
    simpa [Cardinal.toNat_lift] using this
  calc (s.card : WithBot ℕ∞) ≤ ((Algebra.trdeg C R).toNat : WithBot ℕ∞) := by exact_mod_cast hle
    _ = ringKrullDim R := hR.symm
    _ ≤ _ := hdim

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- `x` satisfies its own relation system: `ν(x) ∈ L_x ⊗ A`. -/
theorem relSysOf_sat {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : (G.relSysOf x).Sat x :=
  (G.sat_iff_le_relSysOf _ x).2 fun _ => le_rfl

/-- `e_G(x)` lies on `H_{L_x}`: every `f ∈ I(H_{L_x})` vanishes at `e_G(x)`. -/
theorem eS_mem_special_relSysOf {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {C : Type*} [Field C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [h𝔭 : 𝔭.IsPrime]
    (f : MvPolynomial (Fin G.n) C) (hf : f ∈ (G.relSysOf (G.xS C 𝔭)).specialIdeal C) :
    MvPolynomial.aeval (G.eS C 𝔭) f = 0 := by
  unfold RelSys.specialIdeal at hf
  have := (Submodule.mem_iInf _).1 hf ⟨𝔭, h𝔭, relSysOf_sat G _⟩
  exact this

/-- `h + dim L_x ≤ dim W` for every `W = V(I)` through `(x, e_G(x))`: the second assertion of
`thm:formalAS`, from the first (`formalAS_proof`) and `eq:trdegdim`. -/
theorem formalAS_dim_le {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
    [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭))
    (I : Ideal (MvPolynomial (Fin G.n ⊕ Fin G.n) C))
    (hW : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim (G.xS C 𝔭) (G.eS C 𝔭)) f = 0) :
    (h : WithBot ℕ∞) + ((G.relSysOf (G.xS C 𝔭)).dim : WithBot ℕ∞) ≤
        varDim (MvPolynomial.zeroLocus C I) := by
  obtain ⟨s, hs, hind⟩ := formalAS_proof G hP hT 𝔭 h hh
  have hz : ∀ f ∈ I, MvPolynomial.aeval (G.graphL C 𝔭) f = 0 := by
    intro f hf
    have hgr : G.graphL C 𝔭 = fun j =>
        (IsScalarTower.toAlgHom C (SS C G.n 𝔭) (LL C G.n 𝔭)) (Sum.elim (G.xS C 𝔭) (G.eS C 𝔭) j) := by
      funext j; rcases j with j | j <;> rfl
    rw [hgr, ← MvPolynomial.comp_aeval_apply, hW f hf, map_zero]
  have := card_le_varDim_of_point I (G.graphL C 𝔭) hz s hind
  rw [hs] at this
  exact_mod_cast this

/-- **`thm:formalAS`, second and third assertions, frozen form** (`WeakZilberPink.formalAS_variety`
of `Statement.lean`, same type). -/
theorem formalAS_variety_proof {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
    [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭))
    (I : Ideal (MvPolynomial (Fin G.n ⊕ Fin G.n) C))
    (hW : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim (G.xS C 𝔭) (G.eS C 𝔭)) f = 0) :
    (h : WithBot ℕ∞) + ((G.relSysOf (G.xS C 𝔭)).dim : WithBot ℕ∞) ≤
        varDim (MvPolynomial.zeroLocus C I) ∧
      (varDim (MvPolynomial.zeroLocus C I) < (h : WithBot ℕ∞) + (G.n : WithBot ℕ∞) →
        ∃ R : G.RelSys, (∀ f ∈ R.specialIdeal C, MvPolynomial.aeval (G.eS C 𝔭) f = 0) ∧
          (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (MvPolynomial.zeroLocus C I)) := by
  have hdim := formalAS_dim_le G hP hT 𝔭 h hh I hW
  exact ⟨hdim, fun _ => ⟨G.relSysOf (G.xS C 𝔭), fun f hf => eS_mem_special_relSysOf G 𝔭 f hf,
    hdim⟩⟩

end

end WeakZilberPink

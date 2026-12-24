module

public import Mathlib

@[expose] public section

/-!
# Challenge: Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules

The statements a reader should audit. This file imports only Mathlib, restates the definitions
of `DrinfeldWeakZilberPink/Defs.lean` and states the main theorems with `sorry`.
`Solution.lean` imports the development, and Comparator checks that it defines these objects
identically and proves exactly these statements with the standard axioms. The statements that
use the Ax-Schanuel theorem of the earlier preprint assume `H_Pink` (Pink's open image theorem)
and `H_Tate` (the Tate conjecture for Drinfeld modules) as hypotheses.
-/

namespace UnifiedDrinfeldSchanuel

open Polynomial Classical

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable (Fq) in
/-- `θ` inside a `k`-algebra `C`. -/
noncomputable def theta (C : Type*) [Field C] [Algebra (RatFunc Fq) C] : C :=
  algebraMap (RatFunc Fq) C RatFunc.X

/-- `C_∞`-like fields: complete, algebraically closed, ultrametric, with a `k`-algebra structure
such that `‖θ‖ = q` and nonzero constants have norm one. -/
class CinfField (Fq : Type*) [Field Fq] [Fintype Fq] (K : Type*) [NormedField K]
    [Algebra (RatFunc Fq) K] : Prop where
  ultrametric : IsUltrametricDist K
  complete : CompleteSpace K
  algClosed : IsAlgClosed K
  norm_theta : ‖theta Fq K‖ = (Fintype.card Fq : ℝ)
  norm_const : ∀ c : Fq, c ≠ 0 → ‖algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) c)‖ = 1

end UnifiedDrinfeldSchanuel

set_option autoImplicit false

namespace UnifiedDrinfeldSchanuel

open Polynomial Classical
open scoped RatFunc

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable (Fq) in
/-- A Drinfeld module `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` over `𝔽_{Q₀}[T]`, `Q₀ = q^s`, with `κ_j
∈ C` algebraic over `k`, `κ_r ≠ 0` and `κ_j = 0` for `j ∉ [1, r]`. -/
structure DrinfeldData (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  s : ℕ
  s_pos : 0 < s
  r : ℕ
  r_pos : 0 < r
  κ : ℕ → C
  κ_alg : ∀ j, IsAlgebraic (RatFunc Fq) (κ j)
  κ_top : κ r ≠ 0
  κ_supp : ∀ j, (j = 0 ∨ r < j) → κ j = 0

namespace DrinfeldData

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- `Q₀ = q^s`. -/
def Q0 (φ : DrinfeldData Fq C) : ℕ := Fintype.card Fq ^ φ.s

/-- The coefficients of `e_φ(Z) = ∑ c_n Z^{Q₀^n}`: `c_0 = 1` and `(θ^{Q₀^n} - θ) c_n =
∑_{j=1}^{min(n,r)} κ_j c_{n-j}^{Q₀^j}` (`crec`). -/
noncomputable def expCoeff (φ : DrinfeldData Fq C) : ℕ → C
  | 0 => 1
  | n + 1 => (theta Fq C ^ (φ.Q0 ^ (n + 1)) - theta Fq C)⁻¹ *
      ∑ j ∈ Finset.range (min (n + 1) φ.r),
        φ.κ (j + 1) * expCoeff φ (n - j) ^ (φ.Q0 ^ (j + 1))
  decreasing_by omega

end DrinfeldData

/-- The additive series `∑ a_m Z^{Q^m}` at `Z = X_i`, as a formal power series. -/
noncomputable def addX {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (a : ℕ → C) (i : Fin n) :
    MvPowerSeries (Fin n) C := fun m =>
  if h : ∃ k, m = Finsupp.single i (Q ^ k) then a (Nat.find h) else 0

/-- The additive series `∑ a_m Z^{Q^m}` at a point `c`: `∑' m, a_m c^{Q^m}`. -/
noncomputable def addConst {C : Type*} [Field C] [TopologicalSpace C] (Q : ℕ) (a : ℕ → C)
    (c : C) : C :=
  ∑' m, a m * c ^ (Q ^ m)

variable (Fq) in
/-- The data of `thm:transfer`: `n` inputs, a Drinfeld module `φ i` and a length `l i ≥ 1` for each
input. -/
structure Family (C : Type*) [Field C] [Algebra (RatFunc Fq) C] where
  n : ℕ
  φ : Fin n → DrinfeldData Fq C
  l : Fin n → ℕ
  l_pos : ∀ i, 0 < l i

end UnifiedDrinfeldSchanuel

set_option autoImplicit false

namespace UnifiedDrinfeldSchanuel

open Classical
open scoped RatFunc

universe w

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Morphisms

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- Composition of additive series: `(a ∘ b)_n = ∑_{i ≤ n} a_i b_{n-i}^{Q^i}`, the coefficients of
`∑ a_i (∑ b_j Z^{Q^j})^{Q^i}`. -/
noncomputable def addComp (Q : ℕ) (a b : ℕ → C) : ℕ → C := fun n =>
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i) ^ (Q ^ i)

/-- The identity series `Z`. -/
def addId : ℕ → C := fun n => if n = 0 then 1 else 0

/-- The `m`-fold composite `D ∘ ⋯ ∘ D` (`m = 0` gives `Z`). -/
noncomputable def addCompPow (Q : ℕ) (D : ℕ → C) : ℕ → ℕ → C
  | 0 => addId
  | m + 1 => addComp Q D (addCompPow Q D m)

/-- The coefficients of `φ_T(Z) = θ Z + ∑_j κ_j Z^{Q₀^j}`. -/
noncomputable def DrinfeldData.phiCoeffs (φ : DrinfeldData Fq C) : ℕ → C :=
  fun j => if j = 0 then theta Fq C else φ.κ j

/-- `b` has finite support and intertwines the additive polynomials with coefficients `c`, `c'`: `b
∘ c = c' ∘ b`. -/
def IsInterSeq (Q : ℕ) (c c' b : ℕ → C) : Prop :=
  (∃ N, ∀ i, N < i → b i = 0) ∧ addComp Q b c = addComp Q c' b

/-- `b` is a morphism `φ → ψ` of Drinfeld modules over `𝔽_q[T]` (both with `Q₀ = q`): an additive
polynomial `P = ∑ b_i Z^{q^i}` with `P ∘ φ_T = ψ_T ∘ P`. -/
def IsMorphG (φ ψ : DrinfeldData Fq C) (b : ℕ → C) : Prop :=
  φ.s = 1 ∧ ψ.s = 1 ∧ IsInterSeq (Fintype.card Fq) φ.phiCoeffs ψ.phiCoeffs b

/-- The differentials `dP = b_0` of the endomorphisms `P` of `φ`. -/
def endDiffs (φ : DrinfeldData Fq C) : Set C := {d | ∃ b, IsMorphG φ φ b ∧ b 0 = d}

/-- The endomorphism field `E_φ ⊆ C`: the field generated over `k` by the differentials of the
endomorphisms of `φ` (the fraction field of the ring of differentials). -/
noncomputable def endField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (endDiffs φ)

/-- A normalization of `φ` (§`ssec:intro-drinfeld`, §`sec:norm`): `m = m_φ` is the inseparable
degree of `E_φ/k`; `P : φ → φ'` is an isogeny with differential one; `D` is an endomorphism of `φ'`
whose `m`-fold composite is `φ'_T`; and `φ^♮ = φnat` is the module over `𝔽_q[T]` with `φ^♮_T =
D^{(m)}` (the coefficients of `D` raised to the power `m`). -/
structure NormData (φ : DrinfeldData Fq C) where
  m : ℕ
  m_eq : m = Field.finInsepDegree (RatFunc Fq) (endField φ)
  φ' : DrinfeldData Fq C
  P : ℕ → C
  P_morph : IsMorphG φ φ' P
  P_zero : P 0 = 1
  D : ℕ → C
  D_morph : IsMorphG φ' φ' D
  D_pow : addCompPow (Fintype.card Fq) D m = φ'.phiCoeffs
  φnat : DrinfeldData Fq C
  φnat_s : φnat.s = 1
  φnat_coeff : ∀ j, φnat.phiCoeffs j = D j ^ m

end Morphisms

section Galois

/-- The value at `x ∈ Ω` of the additive polynomial `∑ a_i Z^{Q^i}` (finite support) with
coefficients in `K₀ ⊆ Ω`. -/
noncomputable def evalAdd {K₀ Ω : Type*} [Field K₀] [Field Ω] [Algebra K₀ Ω] (Q : ℕ)
    (a : ℕ → K₀) (x : Ω) : Ω :=
  ∑ᶠ i, algebraMap K₀ Ω (a i) * x ^ (Q ^ i)

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω]

/-- An additive polynomial `a` over `K₀` applied to each term of a sequence in `Ω`. -/
noncomputable def mapPoly (a : ℕ → K₀) (x : ℕ → Ω) : ℕ → Ω :=
  fun b => evalAdd (Fintype.card Fq) a (x b)

/-- The `T`-adic Tate module of `ψ` (with `Q₀ = q`) as the set of towers `x = (x_b)` in `Ω` with
`ψ_T(x_0) = 0` and `ψ_T(x_{b+1}) = x_b`. -/
def TateTower (ψ : DrinfeldData Fq K₀) : Set (ℕ → Ω) :=
  {x | evalAdd (Fintype.card Fq) ψ.phiCoeffs (x 0) = (0 : Ω) ∧
    ∀ b, evalAdd (Fintype.card Fq) ψ.phiCoeffs (x (b + 1)) = x b}

/-- `g` is an additive bijection of the Tate towers of `ψ` commuting with every endomorphism of `ψ`
defined over `K₀`: an element of the centralizer of `End_{K₀}(ψ)` in `Aut(T_T ψ)`. -/
structure IsTowerAut (ψ : DrinfeldData Fq K₀) (g : (ℕ → Ω) → (ℕ → Ω)) : Prop where
  bij : Set.BijOn g (TateTower Ω ψ) (TateTower Ω ψ)
  add : ∀ x ∈ TateTower Ω ψ, ∀ y ∈ TateTower Ω ψ, g (x + y) = g x + g y
  comm : ∀ e : ℕ → K₀, IsMorphG ψ ψ e → ∀ x ∈ TateTower Ω ψ,
    g (mapPoly (Fq := Fq) Ω e x) = mapPoly (Fq := Fq) Ω e (g x)

end Galois

/-- **Pink's open image theorem** (R. Pink, *The Mumford-Tate conjecture for Drinfeld-modules*,
Publ. RIMS 33 (1997), Theorem 0.2), at the place `T`, as used in §`sec:galois`: for a Drinfeld
module `ψ` over `𝔽_q[T]` defined over a finitely generated extension `K₀` of `k`, all of whose
endomorphisms over `K̄₀` are defined over `K₀`, the image of `Gal(K̄₀/K₀)` in the centralizer of
`End_{K₀}(ψ)` in `Aut(T_T ψ)` is open: it contains every element of the centralizer that is the
identity on the first `b` levels of the towers, for some `b`. -/
def H_Pink (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ ψ : DrinfeldData Fq K₀, ψ.s = 1 →
      (∀ e : ℕ → AlgebraicClosure K₀,
        IsInterSeq (Fintype.card Fq)
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffs j))
          (fun j => algebraMap K₀ (AlgebraicClosure K₀) (ψ.phiCoeffs j)) e →
        ∀ i, e i ∈ Set.range (algebraMap K₀ (AlgebraicClosure K₀))) →
      ∃ b : ℕ, ∀ g : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        IsTowerAut (AlgebraicClosure K₀) ψ g →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, ∀ c < b, g x c = x c) →
        ∃ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) ψ, g x = fun c => σ (x c)

section Galois2

variable {K₀ : Type*} [Field K₀] [Algebra (RatFunc Fq) K₀]
variable (Ω : Type*) [Field Ω] [Algebra K₀ Ω] [Algebra (RatFunc Fq) Ω]

/-- The `𝔽_q⟦T⟧`-module structure of the Tate towers: `(α · y)_b = ∑_{j ≤ b} α_j ψ_T^j(y_b)`. -/
noncomputable def actPS (ψ : DrinfeldData Fq K₀) (α : PowerSeries Fq) (y : ℕ → Ω) : ℕ → Ω :=
  fun b => ∑ j ∈ Finset.range (b + 1),
    algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) (PowerSeries.coeff j α)) *
      (fun z : Ω => evalAdd (Fintype.card Fq) ψ.phiCoeffs z)^[j] (y b)

/-- Multiplication of a tower by a constant `c ∈ 𝔽_q`. -/
noncomputable def towerConst (c : Fq) (x : ℕ → Ω) : ℕ → Ω :=
  fun b => algebraMap (RatFunc Fq) Ω (algebraMap Fq (RatFunc Fq) c) * x b

end Galois2

/-- **The Tate conjecture for Drinfeld modules**, surjectivity at the place `T` (Taguchi, Tamagawa;
R. Pink and E. Rütsche, J. Number Theory 129 (2009), Theorem 1.1), as used in §`sec:galois`: for
Drinfeld modules `φ, ψ` over `𝔽_q[T]` defined over a finitely generated extension `K₀` of `k`, every
additive, `𝔽_q`-linear, `T`-equivariant and Galois-equivariant map `T_T φ → T_T ψ` is an
`𝔽_q⟦T⟧`-linear combination of finitely many morphisms `φ → ψ` over `K₀`. -/
def H_Tate (Fq : Type*) [Field Fq] [Fintype Fq] : Prop :=
  ∀ (K₀ : Type w) [Field K₀] [Algebra (RatFunc Fq) K₀],
    (⊤ : IntermediateField (RatFunc Fq) K₀).FG →
    ∀ φ ψ : DrinfeldData Fq K₀, φ.s = 1 → ψ.s = 1 →
      ∀ f : (ℕ → AlgebraicClosure K₀) → (ℕ → AlgebraicClosure K₀),
        Set.MapsTo f (TateTower (AlgebraicClosure K₀) φ) (TateTower (AlgebraicClosure K₀) ψ) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ, ∀ y ∈ TateTower (AlgebraicClosure K₀) φ,
          f (x + y) = f x + f y) →
        (∀ c : Fq, ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (towerConst _ c x) = towerConst _ c (f x)) →
        (∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
          f (mapPoly (Fq := Fq) (AlgebraicClosure K₀) φ.phiCoeffs x) =
            mapPoly (Fq := Fq) (AlgebraicClosure K₀) ψ.phiCoeffs (f x)) →
        (∀ σ : AlgebraicClosure K₀ ≃ₐ[K₀] AlgebraicClosure K₀,
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ, f (fun b => σ (x b)) = fun b => σ (f x b)) →
        ∃ (k : ℕ) (e : Fin k → ℕ → K₀) (α : Fin k → PowerSeries Fq),
          (∀ i, IsMorphG φ ψ (e i)) ∧
          ∀ x ∈ TateTower (AlgebraicClosure K₀) φ,
            f x = ∑ i, actPS (AlgebraicClosure K₀) ψ (α i)
              (mapPoly (Fq := Fq) (AlgebraicClosure K₀) (e i) x)

section Counting

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- A choice of isogeny classes (§`ssec:intro-main`): `ℓ` classes, `cls i` the class of the
normalization `φ_i^♮`, pairwise non-isogenous representatives `ψ_λ` (modules over `𝔽_q[T]`), and
isogenies `iso i : φ_i^♮ → ψ_{cls i}`, whose differentials are the `β_i`. -/
structure ClassData (F : Family Fq C) (N : ∀ i, NormData (F.φ i)) where
  ℓ : ℕ
  cls : Fin F.n → Fin ℓ
  cls_surj : Function.Surjective cls
  ψ : Fin ℓ → DrinfeldData Fq C
  ψ_s : ∀ lam, (ψ lam).s = 1
  iso : Fin F.n → ℕ → C
  iso_morph : ∀ i, IsMorphG (N i).φnat (ψ (cls i)) (iso i)
  iso_ne : ∀ i, iso i ≠ 0
  sep : ∀ lam lam', lam ≠ lam' → ∀ b, IsMorphG (ψ lam) (ψ lam') b → b = 0

end Counting

section Intersections

/-- The affinoid algebra `K⟨U/ρ⟩` of the closed polydisc of radii `ρ`. -/
abbrev polydiscRing (K : Type*) [NormedField K] [IsUltrametricDist K] {n : ℕ} (ρ : Fin n → ℝ) :=
  ↥(MvPowerSeries.IsRestricted.subring (R := K) ρ)

end Intersections

end UnifiedDrinfeldSchanuel

set_option autoImplicit false

noncomputable section

namespace DrinfeldWeakZilberPink

open MvPowerSeries

end DrinfeldWeakZilberPink

end

namespace DrinfeldWeakZilberPink

open UnifiedDrinfeldSchanuel
open scoped RatFunc

noncomputable section

/-- `S = C⟦X_1,…,X_n⟧ ⧸ 𝔭`. -/
abbrev SS (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  MvPowerSeries (Fin n) C ⧸ 𝔭

/-- `L = Frac S`. -/
abbrev LL (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  FractionRing (SS C n 𝔭)

section Varieties

variable {σ : Type*} {C : Type*} [Field C]

/-- `X ⊆ C^σ` is Zariski closed. -/
def IsZarClosed (X : Set (σ → C)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ C), X = MvPolynomial.zeroLocus C I

/-- `X` is an irreducible subvariety: closed with prime vanishing ideal (hence nonempty). -/
def IsIrred (X : Set (σ → C)) : Prop :=
  IsZarClosed X ∧ (MvPolynomial.vanishingIdeal C X).IsPrime

/-- Dimension of (the Zariski closure of) `X`: Krull dimension of `C[Y] / I(X)`. -/
def varDim (X : Set (σ → C)) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C X)

/-- `X` is an irreducible component of `Y`: a maximal irreducible subvariety contained in `Y`. -/
def IsComponentOf (X Y : Set (σ → C)) : Prop :=
  IsIrred X ∧ X ⊆ Y ∧ ∀ X' : Set (σ → C), IsIrred X' → X ⊆ X' → X' ⊆ Y → X' = X

/-- The translate `γ + X`. -/
def transl (γ : σ → C) (X : Set (σ → C)) : Set (σ → C) := (fun x => γ + x) '' X

/-- An algebraic subgroup of `𝔾_a^σ`: a Zariski closed additive subgroup. -/
structure IsAlgSubgroup (H : Set (σ → C)) : Prop where
  closed : IsZarClosed H
  zero_mem : (0 : σ → C) ∈ H
  add_mem : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H
  neg_mem : ∀ x ∈ H, -x ∈ H

/-- A connected algebraic subgroup: an algebraic subgroup that is irreducible. -/
def IsConnAlgSubgroup (H : Set (σ → C)) : Prop :=
  IsAlgSubgroup H ∧ (MvPolynomial.vanishingIdeal C H).IsPrime

/-- The `C`-points of `𝔸^σ` with coordinates in a subfield `Kb ⊆ C`. -/
def ofBase {Kb : Type*} [Field Kb] [Algebra Kb C] (v : σ → Kb) : σ → C :=
  fun i => algebraMap Kb C (v i)

end Varieties

section Families

variable {Kb : Type*} [Field Kb] {ι : Type*} {m : ℕ}
variable {C : Type*} [Field C] [Algebra Kb C]

/-- The fibre over `c ∈ C^m` of the closed subset of `𝔸^ι × 𝔸^m` cut out by `I` over `Kb`: `{y ∈ C^ι
| f(y, c) = 0 for all f ∈ I}`. -/
def fibre (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb)) (c : Fin m → C) : Set (ι → C) :=
  {y | ∀ f ∈ I, MvPolynomial.aeval (Sum.elim y c) f = 0}

end Families

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The family of Theorem A of the earlier preprint with all lengths `1`. -/
abbrev prodFamily {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] {n : ℕ}
    (φ : Fin n → DrinfeldData Fq Kb) : Family Fq Kb :=
  ⟨n, φ, fun _ => 1, fun _ => Nat.one_pos⟩

variable (Fq) in
/-- `G = φ_1 × ⋯ × φ_n` over `Kb = k̄`, with a choice of normalization data (`NormData`: `m_i`,
`φ_i^*`, `D_i`, `φ_i^♮`) and of isogeny classes (`ClassData`: classes `λ`, representatives `ψ_λ`,
isogenies `Q_i : φ_i^♮ → ψ_{λ(i)}`, `β_i = dQ_i`). -/
structure ProdModule (Kb : Type*) [Field Kb] [Algebra (RatFunc Fq) Kb] where
  n : ℕ
  φ : Fin n → DrinfeldData Fq Kb
  s_eq : ∀ i, (φ i).s = 1
  N : ∀ i, NormData (φ i)
  cd : ClassData (prodFamily φ) N

namespace ProdModule

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

/-- The inseparable degree `m_i` of `E_{φ_i}/k`. -/
def m (i : Fin G.n) : ℕ := (G.N i).m

/-- `β_i = dQ_i`. -/
def β (i : Fin G.n) : Kb := G.cd.iso i 0

/-- The endomorphism field `E_λ` of the representative `ψ_λ`. -/
abbrev E (lam : Fin G.cd.ℓ) : IntermediateField (RatFunc Fq) Kb := endField (G.cd.ψ lam)

/-- The index set `I_λ` of a class. -/
abbrev Idx (lam : Fin G.cd.ℓ) : Type := {i : Fin G.n // G.cd.cls i = lam}

/-- `ν(x)_i = β_i x_i^{m_i}` (Definition 2.2), for `x` in any `Kb`-algebra. -/
def nu {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : Fin G.n → A :=
  fun i => algebraMap Kb A (G.β i) * x i ^ G.m i

/-- The linear form `v ↦ ∑_{i ∈ I_λ} c_i v_i` on `A^n`, for `c ∈ E_λ^{I_λ}`. -/
def form (A : Type*) [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    (Fin G.n → A) →ₗ[A] A :=
  ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) • LinearMap.proj (R := A) (φ := fun _ => A) i.1

/-- A relation system `R = (R_λ)`, `R_λ` an `E_λ`-subspace of `E_λ^{I_λ}` (Section 5.2). -/
structure RelSys where
  R : ∀ lam : Fin G.cd.ℓ, Submodule (G.E lam) (G.Idx lam → G.E lam)

variable {G}

namespace RelSys

/-- `L ⊗ A ⊆ A^n` for `L = R^⊥`: the common kernel of the forms `c ∈ R_λ`. -/
def subspace (R : G.RelSys) (A : Type*) [CommRing A] [Algebra Kb A] : Submodule A (Fin G.n → A) :=
  ⨅ lam, ⨅ c ∈ R.R lam, LinearMap.ker (G.form A lam c)

/-- `dim L` (over `Kb`; it equals `n - |R|` and is invariant under base change). -/
def dim (R : G.RelSys) : ℕ := Module.finrank Kb (R.subspace Kb)

/-- `x` satisfies `R`, i.e. `ν(x) ∈ L ⊗ A` (for `A` a domain this is `ν(x) ∈ L ⊗ Frac A`). -/
def Sat (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : Prop :=
  G.nu x ∈ R.subspace A

/-- The empty relation system: `L = Lie G^♮`. -/
def lieAll : G.RelSys := ⟨fun _ => ⊥⟩

/-- The relation system of `L ∩ L'` (sum of the relation spaces). -/
def interL (R R' : G.RelSys) : G.RelSys := ⟨fun lam => R.R lam ⊔ R'.R lam⟩

end RelSys

variable (G)

/-- The relation system of the relations `c` with `P(ℓ_c(x))`, as the `E_λ`-span (the set of such
`c` is itself a subspace when `P` defines an additive subgroup). -/
def relSysPred {A : Type*} [CommRing A] [Algebra Kb A] (P : A → Prop) (x : Fin G.n → A) :
    G.RelSys :=
  ⟨fun lam => Submodule.span (G.E lam) {c | P (G.form A lam c (G.nu x))}⟩

/-- `R(x)`, the relation system of `L_x` (smallest `E`-rational `L` with `ν(x) ∈ L ⊗ Frac S`). -/
def relSysOf {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : G.RelSys :=
  G.relSysPred (fun y => y = 0) x

/-- `L_Z` for a set `Z ⊆ C^n` and `a ∈ Z`: the smallest `E`-rational `L` with `Z ⊆ a + S_L`. -/
def relSysSet {C : Type*} [Field C] [Algebra Kb C] (Z : Set (Fin G.n → C)) (a : Fin G.n → C) :
    G.RelSys :=
  ⟨fun lam => Submodule.span (G.E lam) {c | ∀ u ∈ Z, G.form C lam c (G.nu (u - a)) = 0}⟩

section Formal

variable (C : Type*) [Field C] [Algebra Kb C]

/-- Coefficients of `e_{φ_i}` in `C`. -/
def expCoeffC (i : Fin G.n) : ℕ → C := fun j => algebraMap Kb C ((G.φ i).expCoeff j)

/-- `e_{φ_i}(X_i) ∈ C⟦X_1,…,X_n⟧`. -/
def expSeries (i : Fin G.n) : MvPowerSeries (Fin G.n) C :=
  addX (G.φ i).Q0 (G.expCoeffC C i) i

/-- `x = (X_i mod 𝔭)_i ∈ S^n`, `S = C⟦X⟧ ⧸ 𝔭`. -/
def xS (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Fin G.n → SS C G.n 𝔭 :=
  fun i => Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i)

/-- `e_G(x) ∈ S^n`. -/
def eS (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Fin G.n → SS C G.n 𝔭 :=
  fun i => Ideal.Quotient.mk 𝔭 (G.expSeries C i)

/-- The point `(x, e_G(x))` of `(Lie G × G)(Frac S)`. -/
def graphL (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Fin G.n ⊕ Fin G.n → LL C G.n 𝔭 :=
  Sum.elim (fun i => algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭) (G.xS C 𝔭 i))
    (fun i => algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭) (G.eS C 𝔭 i))

/-- The point `(a + x, b + e_G(x), c)` of `𝔸^n × 𝔸^n × 𝔸^m` over `S`. -/
def shiftedPt {m : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (a b : Fin G.n → C)
    (c : Fin m → C) : (Fin G.n ⊕ Fin G.n) ⊕ Fin m → SS C G.n 𝔭 :=
  Sum.elim
    (Sum.elim (fun i => algebraMap C (SS C G.n 𝔭) (a i) + G.xS C 𝔭 i)
      (fun i => algebraMap C (SS C G.n 𝔭) (b i) + G.eS C 𝔭 i))
    (fun j => algebraMap C (SS C G.n 𝔭) (c j))

/-- The transcendence degree over `C` of `C(x, e_G(x))` (the dimension of the locus of `(x,
e_G(x))`), computed on the `C`-subalgebra of `S` generated by these elements. -/
def locusTrdeg (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Cardinal :=
  Algebra.trdeg C (Algebra.adjoin C (Set.range (Sum.elim (G.xS C 𝔭) (G.eS C 𝔭))))

/-- The ideal of the formal germ at `0` of a subvariety `H ⊆ G_C`, in the logarithmic coordinates `x
= log_G(z)`: the image of `I(H)` under the formal automorphism `z ↦ e_G(x)`. -/
def germIdeal (H : Set (Fin G.n → C)) : Ideal (MvPowerSeries (Fin G.n) C) :=
  Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin G.n) C))
    (G.expSeries C) f) '' (MvPolynomial.vanishingIdeal C H : Set (MvPolynomial (Fin G.n) C)))

end Formal

section Special

variable {G}
variable (C : Type*) [Field C] [Algebra Kb C]

/-- `S_L = ν^{-1}(L) ⊆ Lie G_C` (Definition 3.1). -/
def RelSys.lieSet (R : G.RelSys) : Set (Fin G.n → C) := {x | R.Sat x}

/-- The ideal of the special subgroup `H_L` over `C`: polynomials `f` with `f(e_G(x)) = 0` for every
formal family `(S, x)` over `C` with `ν(x) ∈ L ⊗ Frac S`. -/
def RelSys.specialIdeal (R : G.RelSys) : Ideal (MvPolynomial (Fin G.n) C) :=
  ⨅ 𝔭 : {𝔭 : Ideal (MvPowerSeries (Fin G.n) C) // 𝔭.IsPrime ∧ R.Sat (G.xS C 𝔭)},
    RingHom.ker (MvPolynomial.eval₂Hom (algebraMap C (SS C G.n 𝔭.1)) (G.eS C 𝔭.1))

/-- The special subgroup `H_L ⊆ G_C` (Definition 3.2), as a set of `C`-points. -/
def RelSys.specialSet (R : G.RelSys) : Set (Fin G.n → C) :=
  MvPolynomial.zeroLocus C (R.specialIdeal C)

variable (G)

/-- `H ⊆ G_C` is a special subgroup. -/
def IsSpecial (H : Set (Fin G.n → C)) : Prop := ∃ R : G.RelSys, H = R.specialSet C

/-- `X ⊆ G_C` is weakly special: a translate of a special subgroup. -/
def IsWeaklySpecial (X : Set (Fin G.n → C)) : Prop :=
  ∃ (γ : Fin G.n → C) (R : G.RelSys), X = transl γ (R.specialSet C)

variable {G}

/-- `H_R` is the special closure `J_X` of `X` (Corollary 3.5): `X ⊆ x₀ + H_R` for some `x₀ ∈ X`, and
`H_R` is contained in every special `H` with this property. -/
def RelSys.IsClosureOf (R : G.RelSys) (X : Set (Fin G.n → C)) : Prop :=
  (∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)) ∧
    ∀ R' : G.RelSys, (∃ x₀ ∈ X, X ⊆ transl x₀ (R'.specialSet C)) →
      R.specialSet C ⊆ R'.specialSet C

variable (G)

/-- `dim J_X`: the least `dim L` with `X ⊆ x₀ + H_L`, `x₀ ∈ X`. -/
def closureDim (X : Set (Fin G.n → C)) : ℕ :=
  sInf {d | ∃ R : G.RelSys, R.dim = d ∧ ∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)}

/-- `W` is weakly optimal in `V` (Section 6): `W ⊆ V` irreducible and every irreducible `W'` with `W
⊊ W' ⊆ V` has larger defect, `δ(W') > δ(W)` with `δ = dim J - dim`. -/
def IsWeaklyOptimal (W V : Set (Fin G.n → C)) : Prop :=
  IsIrred W ∧ W ⊆ V ∧ ∀ W' : Set (Fin G.n → C), IsIrred W' → W ⊆ W' → W' ⊆ V → W' ≠ W →
    (G.closureDim C W : WithBot ℕ∞) + varDim W' < (G.closureDim C W' : WithBot ℕ∞) + varDim W

end Special

/-- `φ_a` for `a ∈ 𝔽_q[T]` over any field: `∑_k a_k φ_{T^k}`. -/
def _root_.DrinfeldWeakZilberPink.phiAG {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (φ : DrinfeldData Fq K) (a : Polynomial Fq) : ℕ → K := fun j =>
  ∑ k ∈ a.support, algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
    addCompPow (Fintype.card Fq) φ.phiCoeffs k j

/-- `Φ_a = (φ_{1,a}, …, φ_{n,a})` on `G(C)`. -/
def Phi (C : Type*) [Field C] [Algebra Kb C] (a : Polynomial Fq) (y : Fin G.n → C) :
    Fin G.n → C :=
  fun i => evalAdd (Fintype.card Fq) (phiAG (G.φ i) a) (y i)

/-- A sub-`Φ`-module: a connected algebraic subgroup stable under `Φ_T`. -/
def IsSubModule (C : Type*) [Field C] [Algebra Kb C] (B : Set (Fin G.n → C)) : Prop :=
  IsConnAlgSubgroup B ∧ ∀ y ∈ B, G.Phi C Polynomial.X y ∈ B

section Analytic

variable (K : Type*) [NormedField K] [Algebra Kb K]

/-- `e_G(u)` at a point `u ∈ K^n` (`∑' j, c_{i,j} u_i^{q^j}`). -/
def expPt (u : Fin G.n → K) : Fin G.n → K :=
  fun i => addConst (G.φ i).Q0 (G.expCoeffC K i) (u i)

/-- The coordinates `(U, e_G(U))` as power series in `U`. -/
def graphSer : Fin G.n ⊕ Fin G.n → MvPowerSeries (Fin G.n) K :=
  Sum.elim MvPowerSeries.X (G.expSeries K)

/-- `P(U, e_G(U)) ∈ K⟦U⟧` for a polynomial `P` over `K`. -/
def graphEval (P : MvPolynomial (Fin G.n ⊕ Fin G.n) K) : MvPowerSeries (Fin G.n) K :=
  MvPolynomial.aeval (G.graphSer K) P

variable {K}

/-- The power series `F` (restricted on the polydisc) vanishes on the analytic set `V(𝔓)`. -/
def _root_.DrinfeldWeakZilberPink.OnPrime [IsUltrametricDist K] {n : ℕ} {ρ : Fin n → ℝ}
    (𝔓 : Ideal (polydiscRing K ρ)) (F : MvPowerSeries (Fin n) K) : Prop :=
  ∀ g : polydiscRing K ρ, (g : MvPowerSeries (Fin n) K) = F → g ∈ 𝔓

/-- `L_Y` for an irreducible analytic set `Y = V(𝔓)`: the smallest `E`-rational `L` with `Y ⊆ a +
S_L`, i.e. the relations `c` for which `ℓ_c(U)` is constant on `Y`. -/
def relSysAnalytic [IsUltrametricDist K] {ρ : Fin G.n → ℝ} (𝔓 : Ideal (polydiscRing K ρ)) :
    G.RelSys :=
  G.relSysPred (A := MvPowerSeries (Fin G.n) K)
    (fun F => ∃ κ : K, OnPrime 𝔓 (F - algebraMap K (MvPowerSeries (Fin G.n) K) κ))
    MvPowerSeries.X

end Analytic

end ProdModule

section SpecialChar

variable {K : Type*} [Field K] [Algebra Fq K] {N : ℕ}

/-- A connected sub-`A`-module of `ψ^N` for the module `ψ_T(Z) = Z^q` of special characteristic: a
connected algebraic subgroup stable under `ψ_T` (coordinatewise `q`-th power) and under the
constants `c ∈ 𝔽_q`. -/
def IsSubModSpecialChar (H : Set (Fin N → K)) : Prop :=
  IsConnAlgSubgroup H ∧ (∀ y ∈ H, (fun i => y i ^ Fintype.card Fq) ∈ H) ∧
    ∀ c : Fq, ∀ y ∈ H, (fun i => algebraMap Fq K c * y i) ∈ H

variable (K) in
/-- `U = V × V ⊆ 𝔾_a^4` with `V` the hyperbola `xy = 1`. -/
def hyperbolaSq : Set (Fin 4 → K) :=
  MvPolynomial.zeroLocus K (Ideal.span
    {(MvPolynomial.X 0 * MvPolynomial.X 1 - 1 : MvPolynomial (Fin 4) K),
      MvPolynomial.X 2 * MvPolynomial.X 3 - 1})

end SpecialChar

end

end DrinfeldWeakZilberPink

namespace DrinfeldWeakZilberPink

open UnifiedDrinfeldSchanuel ProdModule
open scoped RatFunc

universe u v w

open UnifiedDrinfeldSchanuel ProdModule

open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

section Special

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **Lemma 3.3(b), algebraic part; Definition 3.2.** "`H_L` is a connected algebraic subgroup and
`dim H_L = dim H'_L = d`." -/
theorem special_isConnAlgSubgroup (R : G.RelSys) :
    IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) := by
  sorry

/-- **Corollary 3.5 (special closure).** "Let `X ⊆ G_C` be irreducible. There is a smallest special
subgroup `J_X` such that `X ⊆ x_0 + J_X` for some, equivalently every, `x_0 ∈ X`." -/
theorem special_closure (X : Set (Fin G.n → C)) (hX : IsIrred X) :
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ ∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C) := by
  sorry

/-- **Proposition 4.4 (bi-algebraic characterization), formal part.** "Let `H ⊆ G_C` be a connected
algebraic subgroup of dimension `d`. Let `z` be the generic formal point of `Ĥ_0` and `x =
log_G(z)`. Then the locus of `(x, z)` over `C` has dimension at least `2d`, with equality if and
only if `H` is special." The generic formal point in logarithmic coordinates is `S = C⟦X⟧ ⧸
germIdeal H`, `x = X mod germIdeal H`, `z = e_G(x)`. -/
theorem intrinsic (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (H : Set (Fin G.n → C))
    (hH : IsConnAlgSubgroup H) (d : ℕ) (hd : varDim H = (d : WithBot ℕ∞)) :
    ((2 * d : ℕ) : Cardinal) ≤ G.locusTrdeg C (G.germIdeal C H) ∧
      (G.locusTrdeg C (G.germIdeal C H) = ((2 * d : ℕ) : Cardinal) ↔ G.IsSpecial C H) := by
  sorry

/-- **Proposition 4.5(c) (last assertion of Theorem C).** "The special subgroups are exactly the
sub-`Φ`-modules if and only if the `m_i` are constant on each class `I_λ`, if and only if any two
factors with isogenous normalizations have the same rank, if and only if any two factors with
isogenous normalizations are isogenous." (Over `Kb`; special subgroups and sub-modules are defined
over `k̄`.) -/
theorem special_eq_submodule_iff (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) :
    ((∀ H : Set (Fin G.n → Kb), G.IsSpecial Kb H ↔ G.IsSubModule Kb H) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → (G.φ i).r = (G.φ j).r) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b) := by
  sorry

end Special

section AS

variable (G : ProdModule Fq Kb)

/-- **Theorem 4.1 (formal Ax-Schanuel, Theorem C), first assertion.** "Let `(S, x)` be a formal
family of dimension `h` over an algebraically closed field `C ⊇ k̄`. Then `trdeg_C C(x, e_G(x)) ≥ h
+ dim L_x`." For every `h ≤ dim S` there are `h + dim L_x` algebraically independent elements among
the `x_i`, `e_G(x)_i`. -/
theorem formalAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭)) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.relSysOf (G.xS C 𝔭)).dim ∧
      AlgebraicIndependent C (fun j : s => G.graphL C 𝔭 j.1) := by
  sorry

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **Theorem 4.2 (analytic Ax-Schanuel).** "Let `W ⊆ Lie G × G` be algebraic over `C_∞`, let `𝔹` be
a closed polydisc with radii in `|C_∞^×|`, and let `Y` be an irreducible component of the analytic
set `{u ∈ 𝔹 : (u, e_G(u)) ∈ W}`. Then `dim W ≥ dim Y + dim L_Y`. In particular, if `dim W < dim Y +
n`, then `e_G(Y)` lies in a proper weakly special subvariety." `𝔹` is centred at `0`, `Y = V(𝔓)` for
a prime `𝔓` of the affinoid algebra `K⟨U/ρ⟩` containing every `P(U, e_G(U))`, `P ∈ I(W)`
(irreducible analytic subset of the analytic set, which is stronger than "component"). -/
theorem analyticAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    (I : Ideal (MvPolynomial (Fin G.n ⊕ Fin G.n) K))
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (𝔓 : Ideal (polydiscRing K ρ)) [𝔓.IsPrime]
    (hI : ∀ P ∈ I, OnPrime 𝔓 (G.graphEval K P)) :
    ringKrullDim (polydiscRing K ρ ⧸ 𝔓) + ((G.relSysAnalytic 𝔓).dim : WithBot ℕ∞) ≤
        varDim (MvPolynomial.zeroLocus K I) ∧
      (varDim (MvPolynomial.zeroLocus K I) <
          ringKrullDim (polydiscRing K ρ ⧸ 𝔓) + (G.n : WithBot ℕ∞) →
        ∃ (R : G.RelSys) (γ : Fin G.n → K), R.dim < G.n ∧
          ∀ f ∈ R.specialIdeal K, OnPrime 𝔓
            (MvPolynomial.aeval (fun i => G.expSeries K i -
              algebraMap K (MvPowerSeries (Fin G.n) K) (γ i)) f)) := by
  sorry

/-- **Theorem 4.3 (Ax-Lindemann, Theorem C), first assertion.** "Let `V ⊆ G` be algebraic over
`C_∞`, let `Z ⊆ Lie G` be irreducible algebraic, let `a ∈ Z`, and let `𝔹` be a polydisc about `a`
with radii in `|C_∞^×|` such that `e_G(Z ∩ 𝔹) ⊆ V`. Put `L = L_Z`. Then `Z ⊆ a + S_L` and `e_G(a) +
H_L ⊆ V`." -/
theorem AL (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (hZV : ∀ u ∈ Z, (∀ i, ‖u i - a i‖ ≤ ρ i) → G.expPt K u ∈ V) :
    Z ⊆ transl a ((G.relSysSet Z a).lieSet K) ∧
      transl (G.expPt K a) ((G.relSysSet Z a).specialSet K) ⊆ V := by
  sorry

end AS

section Uniform

variable (G : ProdModule Fq Kb)

/-- **Theorem 5.1 (uniform Ax-Schanuel, Theorem A).** "Let `P` be a variety over `k̄` and `W ⊆ 𝔸^n ×
𝔸^n × P` a closed subset over `k̄`, with fibres `W_c`. There is a finite set `𝓛_W` of `E`-rational
subspaces, containing `Lie G^♮`, with the following property. Let `C ⊇ k̄` be algebraically closed,
`c ∈ P(C)`, `a, b ∈ C^n`, and let `(S, x)` be a formal family over `C` of dimension `h` such that
the equations of `W_c` vanish at `(a + x, b + e_G(x))`. Then there is `L ∈ 𝓛_W` with `ν(x) ∈ L ⊗_C
Frac S` and `h + dim L ≤ dim W_c`." `P` is taken affine, `P = 𝔸^m` (points of `𝔸^m ∖ P` have empty
fibres), `W = V(I)`. -/
theorem UAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ (RelSys.lieAll : G.RelSys) ∈ 𝓛 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧ (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I c) := by
  sorry

end Uniform

section WZP

variable (G : ProdModule Fq Kb)

/-- **Theorem 6.1 (weak CIT, Theorem B(a)), parts (a) and (b).** "Let `(U_p)_{p ∈ P}` be a
parametric family of irreducible subvarieties of `G` over `k̄`. There is a finite set `𝒥` of proper
special subgroups with the following property. Let `C ⊇ k̄` be algebraically closed, `p ∈ P(C)`, `J`
a special subgroup, `γ ∈ G(C)`, and let `X` be an atypical component of `U_p ∩ (γ + J)`. Then there
is `H ∈ 𝒥` such that the following hold for every `x_0 ∈ X`. (a) `X ⊆ x_0 + H` and `dim X + dim H ≤
dim U_p + dim J`. (b) Let `J' = (J ∩ H)^0`, so that `X ⊆ x_0 + J'`. For every irreducible component
`V'` of `U_p ∩ (x_0 + H)` containing `X`, `X` is a component of `V' ∩ (x_0 + J')` and `dim X = dim
V' + dim J' - dim H`." `P = V(IP) ⊆ 𝔸^m`, `U = V(IU) ⊆ 𝔸^n × 𝔸^m` (fibres `fibre IU p`), irreducible
fibres over every `C`. Atypical: `dim U_p + dim J < dim X + n`. `J' = H_{L_J ∩ L_H}` (`interL`, by
`specialSet_inter_add`). -/
theorem weakCIT (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ 𝒥 : Set G.RelSys, 𝒥.Finite ∧ (∀ H ∈ 𝒥, H.dim < G.n) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ (J : G.RelSys) (γ : Fin G.n → C) (X : Set (Fin G.n → C)),
          IsComponentOf X (fibre IU p ∩ transl γ (J.specialSet C)) →
          varDim (fibre IU p) + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞) →
          ∃ H ∈ 𝒥, ∀ x₀ ∈ X,
            (X ⊆ transl x₀ (H.specialSet C) ∧
              varDim X + (H.dim : WithBot ℕ∞) ≤ varDim (fibre IU p) + (J.dim : WithBot ℕ∞)) ∧
            ∀ V' : Set (Fin G.n → C), IsComponentOf V' (fibre IU p ∩ transl x₀ (H.specialSet C)) →
              X ⊆ V' →
              IsComponentOf X (V' ∩ transl x₀ ((J.interL H).specialSet C)) ∧
                varDim X + (H.dim : WithBot ℕ∞) = varDim V' + ((J.interL H).dim : WithBot ℕ∞) := by
  sorry

/-- **Theorem 6.4 (finiteness of weakly optimal closures, Theorem B(b)).** "For a parametric family
`(V_c)` of irreducible subvarieties of `G` over `k̄` there is a finite set `Σ` of special subgroups
such that `J_W ∈ Σ` for every algebraically closed `C ⊇ k̄`, every `c ∈ P(C)` and every `W` weakly
optimal in `V_c`." Families as in `weakCIT`. -/
theorem optimal (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W (fibre IU p) →
          ∃ R ∈ Sig, R.IsClosureOf C W := by
  sorry

end WZP

section Examples

variable (G : ProdModule Fq Kb) {K : Type u} [Field K] [IsAlgClosed K] [Algebra Kb K]

/-- **Theorem 7.7 (Theorem D), main assertion.** "Let `K ⊇ k̄` be algebraically closed, `a ∈ A ∖
𝔽_q`, and let `V ⊂ G_K` be an irreducible curve with `Φ_a(V) ⊆ V`. Then `V = x_0 + B`, where `x_0 ∈
G(k̄)` satisfies `Φ_a(x_0) = x_0` and `B` is a one-dimensional sub-`Φ`-module." (No Ax-Schanuel
input.) -/
theorem invariant (a : Polynomial Fq) (ha : 0 < a.natDegree) (V : Set (Fin G.n → K))
    (hV : IsIrred V) (hdim : varDim V = 1) (hinv : ∀ y ∈ V, G.Phi K a y ∈ V) :
    ∃ x₀ : Fin G.n → Kb, G.Phi K a (ofBase x₀) = ofBase x₀ ∧
      ∃ B : Set (Fin G.n → K), G.IsSubModule K B ∧ varDim B = 1 ∧ V = transl (ofBase x₀) B := by
  sorry

end Examples

/-- **Proposition 7.4 (Theorem E).** "Let `K` be an algebraically closed field of characteristic
`p`, let `ψ` be the Drinfeld module of special characteristic with `ψ_T(Z) = Z^q`, and let `G =
ψ^4`, with special subgroups the connected sub-`A`-modules. Let `V = {xy = 1} ⊂ 𝔾_a^2` and `U = V ×
V`. There is no finite set `𝒥` of proper connected sub-modules with the property of Theorem 6.1(a)
for the surface `U`." Stated over the single field `K` (stronger than failure of the property
quantified over all `C`). -/
theorem specialchar_counterexample {K : Type*} [Field K] [IsAlgClosed K] [Algebra Fq K] :
    ¬ ∃ 𝒥 : Set (Set (Fin 4 → K)), 𝒥.Finite ∧
      (∀ H ∈ 𝒥, IsSubModSpecialChar (Fq := Fq) H ∧ H ≠ Set.univ) ∧
      ∀ J : Set (Fin 4 → K), IsSubModSpecialChar (Fq := Fq) J → ∀ (γ : Fin 4 → K)
        (X : Set (Fin 4 → K)), IsComponentOf X (hyperbolaSq K ∩ transl γ J) →
        varDim (hyperbolaSq K) + varDim J < varDim X + 4 →
        ∃ H ∈ 𝒥, ∀ x₀ ∈ X, X ⊆ transl x₀ H ∧
          varDim X + varDim H ≤ varDim (hyperbolaSq K) + varDim J := by
  sorry

section Additions

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **Corollary 3.5, last clause.** "The translate `⟨X⟩ = x_0 + J_X` is the smallest weakly special
subvariety containing `X`." Here `J_X = H_R` for any `R` with `R.IsClosureOf C X`. -/
theorem weaklySpecial_closure (X : Set (Fin G.n → C)) (hX : IsIrred X) (R : G.RelSys)
    (hR : R.IsClosureOf C X) (x₀ : Fin G.n → C) (hx₀ : x₀ ∈ X) :
    X ⊆ transl x₀ (R.specialSet C) ∧ G.IsWeaklySpecial C (transl x₀ (R.specialSet C)) ∧
      ∀ Y : Set (Fin G.n → C), G.IsWeaklySpecial C Y → X ⊆ Y → transl x₀ (R.specialSet C) ⊆ Y := by
  sorry

/-- **Corollary 6.5 (anomalous locus).** "An irreducible `X ⊆ V` of positive dimension is
*anomalous* in `V` if `X ⊆ b + J` for a special `J` with `dim X > max(0, dim V + dim J - n)`. Let `V
⊆ G_C` be irreducible. The union `V^an` of the anomalous subvarieties of `V` is Zariski closed.
Explicitly, with `Σ` given by Theorem 6.4 for the single variety `V`, `V^an = ⋃_{H ∈ Σ} {v ∈ V :
dim_v (V ∩ (v + H)) > max(0, dim V + dim H - n)}`." `dim X > max(0, e)` is written `1 ≤ dim X` and
`dim V + dim J < dim X + n` (no truncated subtraction). The local dimension condition `dim_v (V ∩ (v
+ H)) > max(0, e)` is written as the existence of an irreducible `X ∋ v` in `V ∩ (v + H)` with the
same inequalities. The set `Σ` is only asserted to be finite (in the manuscript it is the `Σ` of
Theorem 6.4, which is the content of the proof). -/
theorem anomalous (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V : Set (Fin G.n → C))
    (hV : IsIrred V) :
    IsZarClosed {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∧ v ∈ X ∧ 1 ≤ varDim X ∧
        ∃ (b : Fin G.n → C) (J : G.RelSys), X ⊆ transl b (J.specialSet C) ∧
          varDim V + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} ∧
      ∃ Sig : Set G.RelSys, Sig.Finite ∧
        {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∧ v ∈ X ∧ 1 ≤ varDim X ∧
          ∃ (b : Fin G.n → C) (J : G.RelSys), X ⊆ transl b (J.specialSet C) ∧
            varDim V + (J.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} =
        ⋃ R ∈ Sig, {v | ∃ X : Set (Fin G.n → C), IsIrred X ∧ X ⊆ V ∩ transl v (R.specialSet C) ∧
          v ∈ X ∧ 1 ≤ varDim X ∧ varDim V + (R.dim : WithBot ℕ∞) < varDim X + (G.n : WithBot ℕ∞)} := by
  sorry

end Additions

section S6

variable (G : ProdModule Fq Kb)

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **Lemma 3.3(b), analytic part.** "Over `C_∞` we have `e_G(S_L) = H_L(C_∞)`." -/
theorem special_exp_image (R : G.RelSys) : G.expPt K '' R.lieSet K = R.specialSet K := by
  sorry

/-- **Theorem 4.3, maximal case.** "If `Z` is a maximal irreducible algebraic subvariety with
`e_G(Z) ⊆ V`, then `Z = a + S_L` and `e_G(Z) = e_G(a) + H_L` is a weakly special subvariety
contained in `V`." -/
theorem AL_maximal (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (hZV : ∀ u ∈ Z, G.expPt K u ∈ V)
    (hmax : ∀ Z' : Set (Fin G.n → K), IsIrred Z' → Z ⊆ Z' → (∀ u ∈ Z', G.expPt K u ∈ V) →
      Z' = Z) :
    Z = transl a ((G.relSysSet Z a).lieSet K) ∧
      G.expPt K '' Z = transl (G.expPt K a) ((G.relSysSet Z a).specialSet K) := by
  sorry

end S6

end

open UnifiedDrinfeldSchanuel ProdModule

open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]

section Prod

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]

/-- **(a) Existence of the data of every theorem.** Every finite family of Drinfeld modules over
`𝔽_q[T]` with coefficients in `k̄` underlies a `ProdModule`. -/
theorem exists_prodModule_of {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (hs : ∀ i, (φ i).s = 1) :
    ∃ (G : ProdModule Fq Kb) (e : Fin G.n ≃ Fin n), ∀ i, G.φ i = φ (e i) := by
  sorry

end Prod

/-- **(f) `C_∞`-like fields containing `k̄` exist.** -/
theorem exists_cinfField_kb (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] :
    ∃ (K : Type (max w u)) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K) (_ : CinfField Fq K)
      (_ : Algebra Kb K), IsUltrametricDist K ∧ IsScalarTower (RatFunc Fq) Kb K := by
  sorry

section Families

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **(b) The hypothesis `hirr` of `weakCIT` and `optimal` is satisfiable** for every `G`, every
parameter space and every fibre dimension `d ≤ n`. -/
theorem weakCIT_family_nonvacuous {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {m : ℕ} (IP : Ideal (MvPolynomial (Fin m) Kb)) (d : ℕ)
    (hd : d ≤ G.n) :
    ∃ IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb),
      (∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        varDim (fibre IU p) = (d : WithBot ℕ∞) := by
  sorry

end Families

/-- **(e) The hypotheses of Proposition 7.4 are satisfiable.** -/
theorem specialChar_hyps_nonvacuous (Fq : Type w) [Field Fq] [Fintype Fq] :
    (∃ (K : Type w) (_ : Field K) (_ : IsAlgClosed K), Nonempty (Algebra Fq K)) ∧
    ∀ (K : Type*) [Field K] [IsAlgClosed K] [Algebra Fq K],
      (hyperbolaSq K).Nonempty ∧
      ∃ J X : ℕ → Set (Fin 4 → K), Function.Injective J ∧
        ∀ j, IsSubModSpecialChar (Fq := Fq) (J j) ∧ J j ≠ Set.univ ∧
          IsComponentOf (X j) (hyperbolaSq K ∩ transl 0 (J j)) ∧
          (![1, 1, 1, 1] : Fin 4 → K) ∈ X j ∧
          varDim (hyperbolaSq K) + varDim (J j) < varDim (X j) + 4 := by
  sorry

end

end DrinfeldWeakZilberPink

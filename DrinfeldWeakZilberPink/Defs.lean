module

public import Mathlib
@[expose] public section

/-!
# Definitions

All objects in the statements, in the order in which `Challenge.lean` restates them.

The first part, in namespace `UnifiedDrinfeldSchanuel`, is an excerpt of
`UnifiedDrinfeldSchanuel/Defs.lean` of the release `unified-drinfeld-schanuel`
(https://github.com/atodorov284/unified-drinfeld-schanuel, commit 5fad36d), copied verbatim with
its section headers, `open`s and `variable`s: the declarations `theta`, `CinfField`, `DrinfeldData`
(with `Q0`, `expCoeff`), `addX`, `addConst`, `Family`, `addComp`, `addId`, `addCompPow`,
`DrinfeldData.phiCoeffs`, `IsInterSeq`, `IsMorphG`, `endDiffs`, `endField`, `NormData`, `evalAdd`,
`mapPoly`, `TateTower`, `IsTowerAut`, `H_Pink`, `actPS`, `towerConst`, `H_Tate`, `ClassData` and
`polydiscRing`. The other declarations of that file are omitted. The second part, in namespace
`DrinfeldWeakZilberPink`, holds the objects of this paper.

`Challenge.lean` restates this file in the same order and omits the declarations that its
statements do not use, because Comparator compares the elaborated definitions.
-/

namespace UnifiedDrinfeldSchanuel

open Polynomial Classical

variable {Fq : Type*} [Field Fq] [Fintype Fq]

variable (Fq) in
/-- `θ` inside a `k`-algebra `C`. -/
noncomputable def theta (C : Type*) [Field C] [Algebra (RatFunc Fq) C] : C :=
  algebraMap (RatFunc Fq) C RatFunc.X

/-- `C_∞`-like fields: complete, algebraically closed, ultrametric, with a `k`-algebra
structure such that `‖θ‖ = q` and nonzero constants have norm one. The statements quantify
over all such fields, among them `C_∞`. -/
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
/-- A Drinfeld module `φ_T(Z) = θZ + ∑_{j=1}^r κ_j Z^{Q₀^j}` over `𝔽_{Q₀}[T]`, `Q₀ = q^s`, with
`κ_j ∈ C` algebraic over `k`, `κ_r ≠ 0` and `κ_j = 0` for `j ∉ [1, r]`. -/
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

/-- The coefficients of `e_φ(Z) = ∑ c_n Z^{Q₀^n}`: `c_0 = 1` and
`(θ^{Q₀^n} - θ) c_n = ∑_{j=1}^{min(n,r)} κ_j c_{n-j}^{Q₀^j}` (`crec`). -/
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
/-- The data of `thm:transfer`: `n` inputs, a Drinfeld module `φ i` and a length `l i ≥ 1` for
each input. -/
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

/-- Composition of additive series: `(a ∘ b)_n = ∑_{i ≤ n} a_i b_{n-i}^{Q^i}`, the coefficients
of `∑ a_i (∑ b_j Z^{Q^j})^{Q^i}`. -/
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

/-- `b` has finite support and intertwines the additive polynomials with coefficients `c`, `c'`:
`b ∘ c = c' ∘ b`. -/
def IsInterSeq (Q : ℕ) (c c' b : ℕ → C) : Prop :=
  (∃ N, ∀ i, N < i → b i = 0) ∧ addComp Q b c = addComp Q c' b

/-- `b` is a morphism `φ → ψ` of Drinfeld modules over `𝔽_q[T]` (both with `Q₀ = q`): an
additive polynomial `P = ∑ b_i Z^{q^i}` with `P ∘ φ_T = ψ_T ∘ P`. -/
def IsMorphG (φ ψ : DrinfeldData Fq C) (b : ℕ → C) : Prop :=
  φ.s = 1 ∧ ψ.s = 1 ∧ IsInterSeq (Fintype.card Fq) φ.phiCoeffs ψ.phiCoeffs b

/-- The differentials `dP = b_0` of the endomorphisms `P` of `φ`. -/
def endDiffs (φ : DrinfeldData Fq C) : Set C := {d | ∃ b, IsMorphG φ φ b ∧ b 0 = d}

/-- The endomorphism field `E_φ ⊆ C`: the field generated over `k` by the differentials of the
endomorphisms of `φ` (the fraction field of the ring of differentials). -/
noncomputable def endField (φ : DrinfeldData Fq C) : IntermediateField (RatFunc Fq) C :=
  IntermediateField.adjoin (RatFunc Fq) (endDiffs φ)

/-- A normalization of `φ` (§`ssec:intro-drinfeld`, §`sec:norm`): `m = m_φ` is the inseparable
degree of `E_φ/k`; `P : φ → φ'` is an isogeny with differential one; `D` is an endomorphism of
`φ'` whose `m`-fold composite is `φ'_T`; and `φ^♮ = φnat` is the module over `𝔽_q[T]` with
`φ^♮_T = D^{(m)}` (the coefficients of `D` raised to the power `m`). -/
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

/-- `g` is an additive bijection of the Tate towers of `ψ` commuting with every endomorphism of
`ψ` defined over `K₀`: an element of the centralizer of `End_{K₀}(ψ)` in `Aut(T_T ψ)`. -/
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

/-- **The Tate conjecture for Drinfeld modules**, surjectivity at the place `T` (Taguchi,
Tamagawa; R. Pink and E. Rütsche, J. Number Theory 129 (2009), Theorem 1.1), as used in
§`sec:galois`: for Drinfeld modules `φ, ψ` over `𝔽_q[T]` defined over a finitely generated
extension `K₀` of `k`, every additive, `𝔽_q`-linear, `T`-equivariant and Galois-equivariant map
`T_T φ → T_T ψ` is an `𝔽_q⟦T⟧`-linear combination of finitely many morphisms `φ → ψ` over `K₀`. -/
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

/-!
## Weak Zilber-Pink: definitions

The objects of the paper *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules*.

* Hasse-Schmidt structures (Section 5.3): `addSubst`, `HSStructure` with `constField`, `delta`,
  `jacRank`, `IsExpPair`;
* ultraproducts of fields (Section 5.5): `eventuallyZeroIdeal`, `Ultraproduct`,
  `Ultraproduct.mk`, `ultraMap`;
* varieties as sets of points: `IsZarClosed`, `IsIrred`, `varDim`, `IsComponentOf`, `transl`,
  `IsAlgSubgroup`, `IsConnAlgSubgroup`, `ofBase`; families: `fibre`, `Constr`, `fibreSet`;
* formal families: `SS`, `LL`;
* products `G = φ_1 × ⋯ × φ_n` with normalization data (`ProdModule`), `ν` (`ProdModule.nu`),
  relation systems (`ProdModule.RelSys`, encoding the `E`-rational subspaces `L = R^⊥`), the
  exponential, special subgroups `H_L` (`RelSys.specialSet`), special closures, weak optimality,
  the action `Φ_a` and sub-`Φ`-modules, the analytic objects of Theorems 4.2 and 4.3,
  exponential pairs, the honest relation system of Theorem 5.11;
* special characteristic (Theorem E): `IsSubModSpecialChar`, `hyperbolaSq`.
-/

noncomputable section

namespace DrinfeldWeakZilberPink

open MvPowerSeries

/-! ### Hasse-Schmidt structures -/

section AddSubst

variable {σ R : Type*} [CommRing R]

/-- The additive series `e(Z) = ∑_j c_j Z^{Q^j}` substituted into `w`. It is meant for `w` without
constant term and `Q ≥ 2`; then the coefficient of `t^α` only involves the `j ≤ |α|`, and this
finite sum is the definition. -/
noncomputable def addSubst (Q : ℕ) (c : ℕ → R) (w : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun α => ∑ j ∈ Finset.range (α.degree + 1), c j * coeff α (w ^ (Q ^ j))

end AddSubst

/-- A Hasse-Schmidt structure of rank `σ` on the field `K` over `k₀` (manuscript Section 5.3):
a ring homomorphism `D : K → K⟦t⟧` that is the identity modulo `(t)` and fixes `k₀`. -/
structure HSStructure (k₀ K σ : Type*) [CommRing k₀] [Field K] [Algebra k₀ K] where
  /-- The underlying ring homomorphism `D : K → K⟦t⟧`. -/
  toRingHom : K →+* MvPowerSeries σ K
  /-- `D(f) ≡ f` modulo `(t)`. -/
  constantCoeff_apply' : ∀ f : K, constantCoeff (toRingHom f) = f
  /-- `D(c) = c` for `c ∈ k₀`. -/
  map_algebraMap' : ∀ c : k₀, toRingHom (algebraMap k₀ K c) = C (algebraMap k₀ K c)

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K] (D : HSStructure k₀ K σ)

instance : FunLike (HSStructure k₀ K σ) K (MvPowerSeries σ K) where
  coe D := D.toRingHom
  coe_injective D D' h := by
    cases D; cases D'; congr; exact DFunLike.coe_injective h

instance : RingHomClass (HSStructure k₀ K σ) K (MvPowerSeries σ K) where
  map_mul D := D.toRingHom.map_mul
  map_one D := D.toRingHom.map_one
  map_add D := D.toRingHom.map_add
  map_zero D := D.toRingHom.map_zero

theorem map_algebraMap (c : k₀) : D (algebraMap k₀ K c) = C (algebraMap k₀ K c) :=
  D.map_algebraMap' c

theorem coeff_zero_apply (f : K) : coeff 0 (D f) = f := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact D.constantCoeff_apply' f

/-- The constant field `K^D = {f | D f = f}`. -/
def constField : Subfield K where
  carrier := {f | D f = C f}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb, map_mul]
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb, map_add]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_neg, ha, map_neg]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h0 : a = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    · have h1 : D a⁻¹ * D a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      have h2 : C a⁻¹ * C a = (1 : MvPowerSeries σ K) := by
        rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      rw [ha] at h1
      calc D a⁻¹ = D a⁻¹ * (C a * C a⁻¹) := by rw [mul_comm (C a), h2, mul_one]
        _ = (D a⁻¹ * C a) * C a⁻¹ := by rw [mul_assoc]
        _ = C a⁻¹ := by rw [h1, one_mul]

variable [DecidableEq σ]

/-- `δ_k = D^{(ε_k)}`, the coefficient of `t_k`. -/
def deltaFun (k : σ) (f : K) : K := coeff (Finsupp.single k 1) (D f)

theorem coeff_single_one_mul (k : σ) (a b : MvPowerSeries σ K) :
    coeff (Finsupp.single k 1) (a * b) =
      coeff 0 a * coeff (Finsupp.single k 1) b + coeff (Finsupp.single k 1) a * coeff 0 b := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem deltaFun_mul (k : σ) (f g : K) :
    D.deltaFun k (f * g) = f * D.deltaFun k g + g * D.deltaFun k f := by
  simp only [deltaFun, map_mul, coeff_single_one_mul, coeff_zero_apply]
  ring

/-- `δ_k` is a `k₀`-derivation of `K`. -/
def delta (k : σ) : Derivation k₀ K K where
  toFun := D.deltaFun k
  map_add' f g := by simp [deltaFun, map_add]
  map_smul' c f := by
    simp only [deltaFun, RingHom.id_apply, Algebra.smul_def, map_mul, D.map_algebraMap,
      coeff_C_mul]
  map_one_eq_zero' := by
    simp only [deltaFun, LinearMap.coe_mk, AddHom.coe_mk, map_one, coeff_one]
    simp
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact D.deltaFun_mul k f g

/-- The Jacobian rank of `x : ι → K`: the rank of the matrix `(δ_k x_i)`. -/
noncomputable def jacRank [Fintype σ] {ι : Type*} [Fintype ι] (x : ι → K) : ℕ :=
  (Matrix.of fun (i : ι) (k : σ) => D.delta k (x i)).rank

end HSStructure

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K] (D : HSStructure k₀ K σ)

/-- `(x, z)` is an *exponential pair* for the additive series with coefficients `c` and base `Q`
(manuscript (HSE)): `D(z) = z + e(D(x) - x)`. -/
def IsExpPair (Q : ℕ) (c : ℕ → K) (x z : K) : Prop :=
  D z = C z + addSubst Q c (D x - C x)

end HSStructure

/-! ### Ultraproducts of fields -/

section Ultraproduct

open Filter

variable {ι : Type*} (U : Ultrafilter ι) (K : ι → Type*) [∀ i, Field (K i)]

/-- The ideal of families that vanish `U`-almost everywhere. -/
def eventuallyZeroIdeal : Ideal (∀ i, K i) where
  carrier := {f | ∀ᶠ i in (U : Filter ι), f i = 0}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg] with i hfi hgi
    rw [Pi.add_apply, hfi, hgi, add_zero]
  zero_mem' := Eventually.of_forall fun _ => rfl
  smul_mem' c f hf := by
    filter_upwards [hf] with i hfi
    rw [smul_eq_mul, Pi.mul_apply, hfi, mul_zero]

theorem mem_eventuallyZeroIdeal {f : ∀ i, K i} :
    f ∈ eventuallyZeroIdeal U K ↔ ∀ᶠ i in (U : Filter ι), f i = 0 := Iff.rfl

/-- The ultraproduct `(∏ K_i) / U` of a family of fields. -/
abbrev Ultraproduct : Type _ := (∀ i, K i) ⧸ eventuallyZeroIdeal U K

namespace Ultraproduct

/-- The quotient map `∏ K_i → (∏ K_i)/U`. -/
def mk : (∀ i, K i) →+* Ultraproduct U K := Ideal.Quotient.mk (eventuallyZeroIdeal U K)

variable {U K}

theorem mk_surjective : Function.Surjective (mk U K) := Ideal.Quotient.mk_surjective

theorem mk_eq_zero_iff {f : ∀ i, K i} : mk U K f = 0 ↔ ∀ᶠ i in (U : Filter ι), f i = 0 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem mk_eq_mk_iff {f g : ∀ i, K i} :
    mk U K f = mk U K g ↔ ∀ᶠ i in (U : Filter ι), f i = g i := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]
  exact eventually_congr (Eventually.of_forall fun i => sub_eq_zero)

theorem eventuallyZeroIdeal_isMaximal : (eventuallyZeroIdeal U K).IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField _ ⟨⟨mk U K 0, mk U K 1, ?_⟩, mul_comm, ?_⟩
  · intro h
    have h' := (mk_eq_mk_iff (U := U)).1 h
    obtain ⟨i, hi⟩ := h'.exists
    exact zero_ne_one hi
  · intro x hx
    obtain ⟨f, rfl⟩ := mk_surjective x
    have hne : ∀ᶠ i in (U : Filter ι), f i ≠ 0 :=
      Ultrafilter.eventually_not.2 fun h => hx ((mk_eq_zero_iff (U := U)).2 h)
    refine ⟨mk U K fun i => (f i)⁻¹, ?_⟩
    rw [← map_mul, ← map_one (mk U K), mk_eq_mk_iff]
    filter_upwards [hne] with i hi
    simp [hi]

instance : (eventuallyZeroIdeal U K).IsMaximal := eventuallyZeroIdeal_isMaximal

instance instField : Field (Ultraproduct U K) := Ideal.Quotient.field _

end Ultraproduct

end Ultraproduct

/-- The map of ultraproducts `∏ K_i / U → ∏ L_i / U` induced by ring homomorphisms
`f_i : K_i → L_i` (used for the embedding `𝒞 = ∏ C_N / U → K* = ∏ Frac S_N / U`). -/
def ultraMap {ι : Type*} (U : Ultrafilter ι) {K L : ι → Type*} [∀ i, Field (K i)]
    [∀ i, Field (L i)] (f : ∀ i, K i →+* L i) : Ultraproduct U K →+* Ultraproduct U L :=
  Ideal.Quotient.lift _
    ((Ultraproduct.mk U L).comp (RingHom.pi fun i => (f i).comp (Pi.evalRingHom K i))) (by
      intro g hg
      rw [RingHom.comp_apply, Ultraproduct.mk_eq_zero_iff]
      filter_upwards [(mem_eventuallyZeroIdeal U K).1 hg] with i hi
      show f i (g i) = 0
      rw [hi, map_zero])

end DrinfeldWeakZilberPink

end

namespace DrinfeldWeakZilberPink

open UnifiedDrinfeldSchanuel
open scoped RatFunc

noncomputable section

/-! ### Formal families -/

/-- `S = C⟦X_1,…,X_n⟧ ⧸ 𝔭`. -/
abbrev SS (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  MvPowerSeries (Fin n) C ⧸ 𝔭

/-- `L = Frac S`. -/
abbrev LL (C : Type*) [Field C] (n : ℕ) (𝔭 : Ideal (MvPowerSeries (Fin n) C)) :=
  FractionRing (SS C n 𝔭)

/-! ## 1. Varieties as sets of points -/

section Varieties

variable {σ : Type*} {C : Type*} [Field C]

/-- `X ⊆ C^σ` is Zariski closed. -/
def IsZarClosed (X : Set (σ → C)) : Prop :=
  ∃ I : Ideal (MvPolynomial σ C), X = MvPolynomial.zeroLocus C I

/-- `X` is an irreducible subvariety: closed with prime vanishing ideal (hence nonempty). -/
def IsIrred (X : Set (σ → C)) : Prop :=
  IsZarClosed X ∧ (MvPolynomial.vanishingIdeal C X).IsPrime

/-- Dimension of (the Zariski closure of) `X`: Krull dimension of `C[Y] / I(X)`. It is `⊥` for
`X = ∅`. -/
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

/-! ## 2. Algebraic and constructible families -/

section Families

variable {Kb : Type*} [Field Kb] {ι : Type*} {m : ℕ}
variable {C : Type*} [Field C] [Algebra Kb C]

/-- The fibre over `c ∈ C^m` of the closed subset of `𝔸^ι × 𝔸^m` cut out by `I` over `Kb`:
`{y ∈ C^ι | f(y, c) = 0 for all f ∈ I}`. A parametric family over an affine variety
`P ⊆ 𝔸^m` (manuscript Section 2.4) is such an `I` together with the points `c ∈ P(C)`. -/
def fibre (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb)) (c : Fin m → C) : Set (ι → C) :=
  {y | ∀ f ∈ I, MvPolynomial.aeval (Sum.elim y c) f = 0}

/-- A constructible subset of `𝔸^σ` over a field `K₀`: a finite union of locally closed sets
`{f = 0 for f ∈ I_j, g_j ≠ 0}`. -/
structure Constr (K₀ : Type*) [Field K₀] (σ : Type*) where
  k : ℕ
  I : Fin k → Ideal (MvPolynomial σ K₀)
  g : Fin k → MvPolynomial σ K₀

/-- The `C`-points of a constructible set, for a field `C ⊇ K₀`. -/
def Constr.pts {K₀ : Type*} [Field K₀] {σ : Type*} (W : Constr K₀ σ) (C : Type*) [Field C]
    [Algebra K₀ C] : Set (σ → C) :=
  {y | ∃ j, (∀ f ∈ W.I j, MvPolynomial.aeval y f = 0) ∧ MvPolynomial.aeval y (W.g j) ≠ 0}

/-- The fibre over `c` of a set of points of `𝔸^ι × 𝔸^m`. -/
def fibreSet (S : Set ((ι ⊕ Fin m) → C)) (c : Fin m → C) : Set (ι → C) :=
  {y | Sum.elim y c ∈ S}

end Families

/-! ## 3. Products of Drinfeld modules with normalization data -/

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-- The family of Theorem A of the earlier preprint with all lengths `1`. -/
abbrev prodFamily {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] {n : ℕ}
    (φ : Fin n → DrinfeldData Fq Kb) : Family Fq Kb :=
  ⟨n, φ, fun _ => 1, fun _ => Nat.one_pos⟩

variable (Fq) in
/-- `G = φ_1 × ⋯ × φ_n` over `Kb = k̄`, with a choice of normalization data
(`NormData`: `m_i`, `φ_i^*`, `D_i`, `φ_i^♮`) and of isogeny classes (`ClassData`: classes `λ`,
representatives `ψ_λ`, isogenies `Q_i : φ_i^♮ → ψ_{λ(i)}`, `β_i = dQ_i`). -/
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

/-- The linear form `v ↦ ∑_{i ∈ I_λ} c_i v_i` on `A^n`, for `c ∈ E_λ^{I_λ}`. On `v = ν(x)` it is
the additive polynomial `ℓ_c(x)` of Section 5.2. -/
def form (A : Type*) [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    (Fin G.n → A) →ₗ[A] A :=
  ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) • LinearMap.proj (R := A) (φ := fun _ => A) i.1

/-- A relation system `R = (R_λ)`, `R_λ` an `E_λ`-subspace of `E_λ^{I_λ}` (Section 5.2). It
encodes the `E`-rational subspace `L = R^⊥` (Definition 3.1). -/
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

/-- The relation system of `L + L'` (intersection of the relation spaces). -/
def sumL (R R' : G.RelSys) : G.RelSys := ⟨fun lam => R.R lam ⊓ R'.R lam⟩

end RelSys

variable (G)

/-- The relation system of the relations `c` with `P(ℓ_c(x))`, as the `E_λ`-span (the set of such
`c` is itself a subspace when `P` defines an additive subgroup). With `P = (· = 0)` this is the
largest relation system `R(x)` satisfied by `x`, i.e. `L_x = R(x)^⊥`. -/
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

/-! ### Exponentials and formal families -/

section Formal

variable (C : Type*) [Field C] [Algebra Kb C]

/-- Coefficients of `e_{φ_i}` in `C`. -/
def expCoeffC (i : Fin G.n) : ℕ → C := fun j => algebraMap Kb C ((G.φ i).expCoeff j)

/-- `e_{φ_i}(X_i) ∈ C⟦X_1,…,X_n⟧`. -/
def expSeries (i : Fin G.n) : MvPowerSeries (Fin G.n) C :=
  addX (G.φ i).Q0 (G.expCoeffC C i) i

/-- `e_{φ_i}(f)` for a power series `f` without constant term (formal substitution). -/
def expSubst {σ : Type*} (i : Fin G.n) (f : MvPowerSeries σ C) : MvPowerSeries σ C :=
  addSubst (G.φ i).Q0 (G.expCoeffC C i) f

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

/-- The transcendence degree over `C` of `C(x, e_G(x))` (the dimension of the locus of
`(x, e_G(x))`), computed on the `C`-subalgebra of `S` generated by these elements. -/
def locusTrdeg (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : Cardinal :=
  Algebra.trdeg C (Algebra.adjoin C (Set.range (Sum.elim (G.xS C 𝔭) (G.eS C 𝔭))))

/-- The ideal of the formal germ at `0` of a subvariety `H ⊆ G_C`, in the logarithmic coordinates
`x = log_G(z)`: the image of `I(H)` under the formal automorphism `z ↦ e_G(x)`. Thus
`S = C⟦X⟧ ⧸ germIdeal H` with `x = X mod germIdeal H` is the generic formal point of `Ĥ_0` in
logarithmic coordinates (Proposition 4.4). -/
def germIdeal (H : Set (Fin G.n → C)) : Ideal (MvPowerSeries (Fin G.n) C) :=
  Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin G.n) C))
    (G.expSeries C) f) '' (MvPolynomial.vanishingIdeal C H : Set (MvPolynomial (Fin G.n) C)))

end Formal

/-! ### Special subgroups -/

section Special

variable {G}
variable (C : Type*) [Field C] [Algebra Kb C]

/-- `S_L = ν^{-1}(L) ⊆ Lie G_C` (Definition 3.1). -/
def RelSys.lieSet (R : G.RelSys) : Set (Fin G.n → C) := {x | R.Sat x}

/-- The ideal of the special subgroup `H_L` over `C`: polynomials `f` with `f(e_G(x)) = 0` for
every formal family `(S, x)` over `C` with `ν(x) ∈ L ⊗ Frac S`. -/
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

/-- `H_R` is the special closure `J_X` of `X` (Corollary 3.5): `X ⊆ x₀ + H_R` for some
`x₀ ∈ X`, and `H_R` is contained in every special `H` with this property. -/
def RelSys.IsClosureOf (R : G.RelSys) (X : Set (Fin G.n → C)) : Prop :=
  (∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)) ∧
    ∀ R' : G.RelSys, (∃ x₀ ∈ X, X ⊆ transl x₀ (R'.specialSet C)) →
      R.specialSet C ⊆ R'.specialSet C

variable (G)

/-- `dim J_X`: the least `dim L` with `X ⊆ x₀ + H_L`, `x₀ ∈ X`. -/
def closureDim (X : Set (Fin G.n → C)) : ℕ :=
  sInf {d | ∃ R : G.RelSys, R.dim = d ∧ ∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)}

/-- `W` is weakly optimal in `V` (Section 6): `W ⊆ V` irreducible and every irreducible
`W'` with `W ⊊ W' ⊆ V` has larger defect, `δ(W') > δ(W)` with `δ = dim J - dim`. -/
def IsWeaklyOptimal (W V : Set (Fin G.n → C)) : Prop :=
  IsIrred W ∧ W ⊆ V ∧ ∀ W' : Set (Fin G.n → C), IsIrred W' → W ⊆ W' → W' ⊆ V → W' ≠ W →
    (G.closureDim C W : WithBot ℕ∞) + varDim W' < (G.closureDim C W' : WithBot ℕ∞) + varDim W

end Special

/-! ### The action of `A = 𝔽_q[T]` -/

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

/-! ### Analytic objects over `C_∞`-like fields -/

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

/-- `L_Y` for an irreducible analytic set `Y = V(𝔓)`: the smallest `E`-rational `L` with
`Y ⊆ a + S_L`, i.e. the relations `c` for which `ℓ_c(U)` is constant on `Y`. -/
def relSysAnalytic [IsUltrametricDist K] {ρ : Fin G.n → ℝ} (𝔓 : Ideal (polydiscRing K ρ)) :
    G.RelSys :=
  G.relSysPred (A := MvPowerSeries (Fin G.n) K)
    (fun F => ∃ κ : K, OnPrime 𝔓 (F - algebraMap K (MvPowerSeries (Fin G.n) K) κ))
    MvPowerSeries.X

end Analytic

/-! ### Hasse-Schmidt fields (Section 5.3) -/

section HasseSchmidt

variable (Kb) in
/-- A Hasse-Schmidt field of rank `h` over `Kb`: a ring map `D : K → K⟦t_1,…,t_h⟧` with
`D(f) ≡ f mod (t)` and `D = id` on `Kb`. No iterativity. This is `HSStructure Kb K (Fin h)`; its API provides
`H f` (the map `D`), `H.constField` (`K^D`), `H.delta k`
(the derivation `δ_k = D^{(ε_k)}`), `H.jacRank` (rank of `(δ_k x_i)`) and `H.IsExpPair`. -/
abbrev _root_.DrinfeldWeakZilberPink.HSField (K : Type*) [Field K] [Algebra Kb K] (h : ℕ) :=
  HSStructure Kb K (Fin h)

variable {K : Type*} [Field K] [Algebra Kb K] {h : ℕ}

/-- `(x, z)` is an exponential pair for `φ_1, …, φ_n` (equation (5)):
`D(z_i) = z_i + e_{φ_i}(D(x_i) - x_i)`. -/
def IsExpPair (H : HSField Kb K h) (x z : Fin G.n → K) : Prop :=
  ∀ i, H.IsExpPair (G.φ i).Q0 (G.expCoeffC K i) (x i) (z i)

/-- `R_F(x)`: the relation system of `x` modulo the constant field `F`. -/
def relSysModConst (H : HSField Kb K h) (x : Fin G.n → K) : G.RelSys :=
  G.relSysPred (fun y => y ∈ H.constField) x

end HasseSchmidt

/-! ### Ultraproducts of formal families (Theorem 5.11, Proposition 5.10) -/

section Ultra

variable {ι : Type*} (U : Ultrafilter ι) (C : ι → Type*) [∀ N, Field (C N)] [∀ N, Algebra Kb (C N)]

/-- The honest relation system `R_∞` of `x* = [x_N]` (Theorem 5.11): the relations `c` with
`ℓ_c(x_N) = 0` for `U`-almost all `N`. (By Łoś it is the relation system `R(x*)` of `x*` in the
ultraproduct of the `Frac S_N`.) -/
def honestRelSys (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) : G.RelSys :=
  ⟨fun lam => Submodule.span (G.E lam)
    {c | ∀ᶠ N in (U : Filter ι), G.form (SS (C N) G.n (𝔭 N)) lam c (G.nu (G.xS (C N) (𝔭 N))) = 0}⟩

end Ultra

end ProdModule

/-! ## 4. Special characteristic (Theorem E) -/

section SpecialChar

variable {K : Type*} [Field K] [Algebra Fq K] {N : ℕ}

/-- A connected sub-`A`-module of `ψ^N` for the module `ψ_T(Z) = Z^q` of special characteristic:
a connected algebraic subgroup stable under `ψ_T` (coordinatewise `q`-th power) and under the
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

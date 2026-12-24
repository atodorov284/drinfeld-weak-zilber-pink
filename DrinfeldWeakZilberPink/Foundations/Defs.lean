module

public import DrinfeldWeakZilberPink.Unified.DefsC
public import DrinfeldWeakZilberPink.Unified.DefsE
public import DrinfeldWeakZilberPink.Infra.Ultraproduct

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false
set_option autoImplicit false

/-!
# Weak Zilber-Pink for Drinfeld modules: frozen definitions

Goal document: `goals/weak-zilber-pink/README.md`. Manuscript: *Uniform Ax-Schanuel and Weak
Zilber-Pink for Drinfeld Modules* (`~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`).
The statements are in `WeakZilberPink/Statement.lean` and `WeakZilberPink/StatementAux.lean`, and
the table of manuscript labels, Lean names and deviations is
`goals/weak-zilber-pink/STATEMENTS.md`. Do not change anything in this file without a review entry
in the goal document.

## Conventions

* `Fq` is a finite field, `q = |Fq|`, `k = RatFunc Fq`, `θ = RatFunc.X`.
* `Kb` is a fixed algebraically closed field, algebraic over `k` (the manuscript's `k̄`). All
  modules, the normalization data and the `E`-rational subspaces live over `Kb`. A field
  `C ⊇ k̄` is a field `C` with `[Algebra Kb C]`; the statements assume `IsAlgClosed C`.
* `G = φ_1 × ⋯ × φ_n` (`ProdModule`): `n` Drinfeld modules `φ i : DrinfeldData Fq Kb` with
  `s = 1` (modules over `𝔽_q[T]`), together with a choice of normalization data `N`
  (`NormData`, manuscript §`ssec:norm` items 1-2) and isogeny classes `cd` (`ClassData`, item 3),
  reused from `DenisAxSchanuel.DefsC`. As in `DenisAxSchanuel.StatementC`, the theorems hold for
  every choice of these data.
* Points of `G_C = 𝔾_a^n` are functions `Fin n → C`. Subvarieties are Zariski closed sets of
  `C`-points (`C` algebraically closed, so these are the reduced closed subschemes). Irreducible
  means: closed with prime vanishing ideal. Dimension is the Krull dimension of the coordinate ring
  `C[Y] / I(X)` (`varDim`).
* An `E`-rational subspace `L` is encoded by its annihilator, a *relation system*
  `R = (R_λ)_λ`, `R_λ ⊆ E_λ^{I_λ}` (manuscript §`ssec:gap`, `R ↦ R^⊥`), see `RelSys`.
  `R.subspace A` is `L ⊗ A ⊆ A^n` and `R.dim = dim L`.
* A formal family over `C` is `S = C⟦X_1,…,X_n⟧ ⧸ 𝔭` with `𝔭` prime and `x_i = X_i mod 𝔭`
  (manuscript §`ssec:formal`). `e_G(x)` is formal substitution into the exponential series.
* The special subgroup `H_L` is defined as the Zariski closure of the image under `e_G` of the
  formal germ of `S_L = ν^{-1}(L)` at `0`: its ideal consists of the polynomials `f` over `C` with
  `f(e_G(x)) = 0` for every formal family `(S, x)` over `C` with `ν(x) ∈ L ⊗ Frac S`
  (`specialIdeal`). By the formal criterion (`lem:formal`) and `lem:structure` this is the identity
  component of `π^{-1}(e_{G^♮}(L))` of Definition `def:special`; the equality of the two
  descriptions is the content of the frozen theorems `formal_criterion`, `special_isConnAlgSubgroup`
  and `special_exp_image`.
-/

namespace WeakZilberPink

open DenisAxSchanuel
open scoped RatFunc

noncomputable section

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
`P ⊆ 𝔸^m` (manuscript §`ssec:formal`) is such an `I` together with the points `c ∈ P(C)`. -/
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

/-- `ν(x)_i = β_i x_i^{m_i}` (Definition `def:pinu`), for `x` in any `Kb`-algebra. -/
def nu {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) : Fin G.n → A :=
  fun i => algebraMap Kb A (G.β i) * x i ^ G.m i

/-- The linear form `v ↦ ∑_{i ∈ I_λ} c_i v_i` on `A^n`, for `c ∈ E_λ^{I_λ}`. On `v = ν(x)` it is
the additive polynomial `ℓ_c(x)` of §`ssec:gap`. -/
def form (A : Type*) [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    (Fin G.n → A) →ₗ[A] A :=
  ∑ i : G.Idx lam, algebraMap Kb A (c i : Kb) • LinearMap.proj (R := A) (φ := fun _ => A) i.1

/-- A relation system `R = (R_λ)`, `R_λ` an `E_λ`-subspace of `E_λ^{I_λ}` (§`ssec:gap`). It
encodes the `E`-rational subspace `L = R^⊥` (Definition `def:rational`). -/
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
  DenisAxSchanuel.addSubst (G.φ i).Q0 (G.expCoeffC C i) f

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
logarithmic coordinates (`prop:intrinsic`). -/
def germIdeal (H : Set (Fin G.n → C)) : Ideal (MvPowerSeries (Fin G.n) C) :=
  Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin G.n) C))
    (G.expSeries C) f) '' (MvPolynomial.vanishingIdeal C H : Set (MvPolynomial (Fin G.n) C)))

end Formal

/-! ### Special subgroups -/

section Special

variable {G}
variable (C : Type*) [Field C] [Algebra Kb C]

/-- `S_L = ν^{-1}(L) ⊆ Lie G_C` (Definition `def:rational`). -/
def RelSys.lieSet (R : G.RelSys) : Set (Fin G.n → C) := {x | R.Sat x}

/-- The ideal of the special subgroup `H_L` over `C`: polynomials `f` with `f(e_G(x)) = 0` for
every formal family `(S, x)` over `C` with `ν(x) ∈ L ⊗ Frac S`. -/
def RelSys.specialIdeal (R : G.RelSys) : Ideal (MvPolynomial (Fin G.n) C) :=
  ⨅ 𝔭 : {𝔭 : Ideal (MvPowerSeries (Fin G.n) C) // 𝔭.IsPrime ∧ R.Sat (G.xS C 𝔭)},
    RingHom.ker (MvPolynomial.eval₂Hom (algebraMap C (SS C G.n 𝔭.1)) (G.eS C 𝔭.1))

/-- The special subgroup `H_L ⊆ G_C` (Definition `def:special`), as a set of `C`-points. -/
def RelSys.specialSet (R : G.RelSys) : Set (Fin G.n → C) :=
  MvPolynomial.zeroLocus C (R.specialIdeal C)

variable (G)

/-- `H ⊆ G_C` is a special subgroup. -/
def IsSpecial (H : Set (Fin G.n → C)) : Prop := ∃ R : G.RelSys, H = R.specialSet C

/-- `X ⊆ G_C` is weakly special: a translate of a special subgroup. -/
def IsWeaklySpecial (X : Set (Fin G.n → C)) : Prop :=
  ∃ (γ : Fin G.n → C) (R : G.RelSys), X = transl γ (R.specialSet C)

variable {G}

/-- `H_R` is the special closure `J_X` of `X` (Corollary `cor:closure`): `X ⊆ x₀ + H_R` for some
`x₀ ∈ X`, and `H_R` is contained in every special `H` with this property. -/
def RelSys.IsClosureOf (R : G.RelSys) (X : Set (Fin G.n → C)) : Prop :=
  (∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)) ∧
    ∀ R' : G.RelSys, (∃ x₀ ∈ X, X ⊆ transl x₀ (R'.specialSet C)) →
      R.specialSet C ⊆ R'.specialSet C

variable (G)

/-- `dim J_X`: the least `dim L` with `X ⊆ x₀ + H_L`, `x₀ ∈ X`. -/
def closureDim (X : Set (Fin G.n → C)) : ℕ :=
  sInf {d | ∃ R : G.RelSys, R.dim = d ∧ ∃ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)}

/-- `W` is weakly optimal in `V` (§`sec:WZP`): `W ⊆ V` irreducible and every irreducible
`W'` with `W ⊊ W' ⊆ V` has larger defect, `δ(W') > δ(W)` with `δ = dim J - dim`. -/
def IsWeaklyOptimal (W V : Set (Fin G.n → C)) : Prop :=
  IsIrred W ∧ W ⊆ V ∧ ∀ W' : Set (Fin G.n → C), IsIrred W' → W ⊆ W' → W' ⊆ V → W' ≠ W →
    (G.closureDim C W : WithBot ℕ∞) + varDim W' < (G.closureDim C W' : WithBot ℕ∞) + varDim W

end Special

/-! ### The action of `A = 𝔽_q[T]` -/

/-- `φ_a` for `a ∈ 𝔽_q[T]` over any field: `∑_k a_k φ_{T^k}`. -/
def _root_.WeakZilberPink.phiAG {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (φ : DrinfeldData Fq K) (a : Polynomial Fq) : ℕ → K := fun j =>
  ∑ k ∈ a.support, algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
    addCompPowG (Fintype.card Fq) φ.phiCoeffsG k j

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
def _root_.WeakZilberPink.OnPrime [IsUltrametricDist K] {n : ℕ} {ρ : Fin n → ℝ}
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

/-! ### Hasse-Schmidt fields (§ Hasse-Schmidt fields and the exponential) -/

section HasseSchmidt

variable (Kb) in
/-- A Hasse-Schmidt field of rank `h` over `Kb`: a ring map `D : K → K⟦t_1,…,t_h⟧` with
`D(f) ≡ f mod (t)` and `D = id` on `Kb`. No iterativity. This is the shared structure
`WeakZilberPink.HSStructure` of `Infra/HasseSchmidt.lean` with `σ = Fin h` (statement audit 1,
2026-12-24); its API provides `H f` (the map `D`), `H.constField` (`K^D`), `H.delta k`
(the derivation `δ_k = D^{(ε_k)}`), `H.jacRank` (rank of `(δ_k x_i)`) and `H.IsExpPair`. -/
abbrev _root_.WeakZilberPink.HSField (K : Type*) [Field K] [Algebra Kb K] (h : ℕ) :=
  HSStructure Kb K (Fin h)

/-- The additive substitution of `Infra/HasseSchmidt.lean` is the one of `DenisAxSchanuel`
(identical definitions; both names are in scope here, so write them qualified). -/
theorem _root_.WeakZilberPink.addSubst_eq_das {σ C : Type*} [Field C] (Q : ℕ) (c : ℕ → C)
    (w : MvPowerSeries σ C) : WeakZilberPink.addSubst Q c w = DenisAxSchanuel.addSubst Q c w :=
  rfl

variable {K : Type*} [Field K] [Algebra Kb K] {h : ℕ}

/-- `(x, z)` is an exponential pair for `φ_1, …, φ_n` (eq. `eq:HSE`):
`D(z_i) = z_i + e_{φ_i}(D(x_i) - x_i)`. -/
def IsExpPair (H : HSField Kb K h) (x z : Fin G.n → K) : Prop :=
  ∀ i, H.IsExpPair (G.φ i).Q0 (G.expCoeffC K i) (x i) (z i)

/-- `R_F(x)`: the relation system of `x` modulo the constant field `F`. -/
def relSysModConst (H : HSField Kb K h) (x : Fin G.n → K) : G.RelSys :=
  G.relSysPred (fun y => y ∈ H.constField) x

end HasseSchmidt

/-! ### Ultraproducts of formal families (`thm:ultraAS`, `prop:multiscale`) -/

section Ultra

variable {ι : Type*} (U : Ultrafilter ι) (C : ι → Type*) [∀ N, Field (C N)] [∀ N, Algebra Kb (C N)]

/-- The honest relation system `R_∞` of `x* = [x_N]` (`thm:ultraAS`): the relations `c` with
`ℓ_c(x_N) = 0` for `U`-almost all `N`. (By Łoś it is the relation system `R(x*)` of `x*` in the
ultraproduct of the `Frac S_N`.) -/
def honestRelSys (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) : G.RelSys :=
  ⟨fun lam => Submodule.span (G.E lam)
    {c | ∀ᶠ N in (U : Filter ι), G.form (SS (C N) G.n (𝔭 N)) lam c (G.nu (G.xS (C N) (𝔭 N))) = 0}⟩

end Ultra

end ProdModule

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

theorem ultraMap_mk {ι : Type*} (U : Ultrafilter ι) {K L : ι → Type*} [∀ i, Field (K i)]
    [∀ i, Field (L i)] (f : ∀ i, K i →+* L i) (g : ∀ i, K i) :
    ultraMap U f (Ultraproduct.mk U K g) = Ultraproduct.mk U L (fun i => f i (g i)) := rfl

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

end WeakZilberPink

module

public import DrinfeldWeakZilberPink.Bridge
public import DrinfeldWeakZilberPink.Foundations.FormalASProof
public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Infra.HSFormal
public import DrinfeldWeakZilberPink.Infra.HSFrob
public import DrinfeldWeakZilberPink.Proofs.AnalyticAS
public import DrinfeldWeakZilberPink.Proofs.HSAS
public import DrinfeldWeakZilberPink.Proofs.FormalASVariety
public import DrinfeldWeakZilberPink.Proofs.LieSet
public import DrinfeldWeakZilberPink.Proofs.SpecialChar
public import DrinfeldWeakZilberPink.Proofs.FormalCriterion
public import DrinfeldWeakZilberPink.Proofs.InvariantD
public import DrinfeldWeakZilberPink.Proofs.SpecialGeneric
public import DrinfeldWeakZilberPink.Proofs.SpecialSubset
public import DrinfeldWeakZilberPink.Proofs.SpecialStructure
public import DrinfeldWeakZilberPink.Proofs.SpecialClosure
public import DrinfeldWeakZilberPink.Proofs.Wire
public import DrinfeldWeakZilberPink.Proofs.UltraASWire
public import DrinfeldWeakZilberPink.Proofs.Periodic
public import DrinfeldWeakZilberPink.Proofs.InvariantIsogenous
public import DrinfeldWeakZilberPink.Proofs.AL
public import DrinfeldWeakZilberPink.Proofs.SpecialExp
public import DrinfeldWeakZilberPink.Proofs.Anomalous

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError false

/-!
# Main results

The statements of the paper *Uniform Ax-Schanuel and Weak Zilber-Pink for Drinfeld Modules*, in
the definitions of `Defs.lean`, grouped by section: special subgroups (Section 3), Ax-Schanuel and
Ax-Lindemann for products (Section 4, Theorem C), uniform Ax-Schanuel (Section 5, Theorem A),
weak Zilber-Pink (Section 6, Theorem B), invariant curves and special characteristic (Section 7,
Theorems D and E), then the intermediate statements of Section 5 on Hasse-Schmidt fields and
ultraproducts, Corollaries 3.5 and 6.5, and the analytic parts of Lemma 3.3 and Theorem 4.3. Each
docstring quotes the paper and explains how the statement is encoded.

The statements that rest on the Ax-Schanuel theorem of the earlier preprint (Theorem 2.4,
Theorem 1(a) of *A Unified Schanuel Inequality for Drinfeld Modules*) assume `H_Pink` (Pink's
open image theorem) and `H_Tate` (the Tate conjecture for Drinfeld modules) as hypotheses, as the
release `unified-drinfeld-schanuel` does. Each statement is proved from the development through
`Bridge.lean`.
-/

universe u v

namespace DrinfeldWeakZilberPink

open UnifiedDrinfeldSchanuel ProdModule
open scoped RatFunc

noncomputable section


variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## Section 3: special subgroups -/

section Special

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **Lemma 3.3(a).** "`S_L` is an irreducible algebraic subgroup of `Lie G` of dimension
`d = dim L`." -/
theorem lieSet_isConnAlgSubgroup (R : G.RelSys) :
    IsConnAlgSubgroup (R.lieSet C) ∧ varDim (R.lieSet C) = (R.dim : WithBot ℕ∞) := by
  have h := WeakZilberPink.lieSet_isConnAlgSubgroup_proof G.toLab (C := C) R.toLab
  wzp_bridge
  exact h

/-- **Lemma 3.3(b), algebraic part; Definition 3.2.** "`H_L` is a connected
algebraic subgroup and `dim H_L = dim H'_L = d`." -/
theorem special_isConnAlgSubgroup (R : G.RelSys) :
    IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) := by
  have h := WeakZilberPink.special_isConnAlgSubgroup_proof G.toLab (C := C) R.toLab
  wzp_bridge
  exact h

/-- **After Definition 3.2.** "Every special subgroup is defined over `k̄`, and `H_L` over `C`
means the base change of its `k̄`-form. Its ideal is generated over `k̄`." -/
theorem specialIdeal_baseChange (R : G.RelSys) :
    R.specialIdeal C = Ideal.map (MvPolynomial.map (algebraMap Kb C)) (R.specialIdeal Kb) := by
  have h := WeakZilberPink.specialIdeal_baseChange_proof G.toLab (C := C) R.toLab
  wzp_bridge
  exact h

/-- **Lemma 3.3(d), first part.** "`L ↦ H_L` is an inclusion preserving bijection from the
`E`-rational subspaces onto the special subgroups." -/
theorem specialSet_subset_iff (R R' : G.RelSys) :
    R.specialSet C ⊆ R'.specialSet C ↔ R.subspace Kb ≤ R'.subspace Kb := by
  have h := WeakZilberPink.specialSet_subset_iff_proof G.toLab (C := C) R.toLab R'.toLab
  wzp_bridge
  exact h

/-- Bookkeeping for Lemma 3.3(d): the relation system `interL` encodes `L ∩ L'` and `sumL`
encodes `L + L'`. -/
theorem subspace_interL_sumL (R R' : G.RelSys) :
    (R.interL R').subspace Kb = R.subspace Kb ⊓ R'.subspace Kb ∧
      (R.sumL R').subspace Kb = R.subspace Kb ⊔ R'.subspace Kb := by
  exact WeakZilberPink.subspace_interL_sumL_proof G.toLab R.toLab R'.toLab

/-- **Lemma 3.3(d), second part.** "`(H_{L_1} ∩ H_{L_2})^0 = H_{L_1 ∩ L_2}` and
`H_{L_1} + H_{L_2} = H_{L_1 + L_2}`." The identity component is the irreducible component through
`0` (which lies in every subgroup). -/
theorem specialSet_inter_add (R R' : G.RelSys) :
    IsComponentOf ((R.interL R').specialSet C) (R.specialSet C ∩ R'.specialSet C) ∧
      (R.sumL R').specialSet C = Set.image2 (· + ·) (R.specialSet C) (R'.specialSet C) := by
  have h := WeakZilberPink.specialSet_inter_add_proof G.toLab (C := C) R.toLab R'.toLab
  wzp_bridge
  exact h

/-- **Lemma 3.4 (formal criterion).** "Let `S` be a complete local domain over `C`, let
`z ∈ 𝔪_S^n` and `x = log_G(z)`. Then `f(z) = 0` for every `f` in the ideal of `H_L` if and only if
`ν(x) ∈ L ⊗_C Frac S`." Stated for `S = C⟦X_1,…,X_N⟧ ⧸ 𝔭` and in exponential form: `x` arbitrary
in `𝔪_S^n` and `z = e_G(x)` (equivalent, since `e_G` and `log_G` are inverse formal
automorphisms). -/
theorem formal_criterion (R : G.RelSys) {N : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin N) C))
    [𝔭.IsPrime] (x : Fin G.n → MvPowerSeries (Fin N) C)
    (hx : ∀ i, MvPowerSeries.constantCoeff (x i) = 0) :
    (∀ f ∈ R.specialIdeal C, MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ 𝔭))
        (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (x i))) f = 0) ↔
      R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i)) := by
  have h := WeakZilberPink.formal_criterion_proof G.toLab (C := C) R.toLab 𝔭 x hx
  wzp_bridge
  exact h

/-- **Corollary 3.5 (special closure).** "Let `X ⊆ G_C` be irreducible. There is a smallest special
subgroup `J_X` such that `X ⊆ x_0 + J_X` for some, equivalently every, `x_0 ∈ X`." -/
theorem special_closure (X : Set (Fin G.n → C)) (hX : IsIrred X) :
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ ∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C) := by
  have h := WeakZilberPink.special_closure_proof G.toLab X hX
  wzp_bridge
  exact h

/-- **Proposition 4.4 (bi-algebraic characterization), formal part.** "Let `H ⊆ G_C` be a
connected algebraic subgroup of dimension `d`. Let `z` be the generic formal point of `Ĥ_0` and
`x = log_G(z)`. Then the locus of `(x, z)` over `C` has dimension at least `2d`, with equality if
and only if `H` is special." The generic formal point in logarithmic coordinates is
`S = C⟦X⟧ ⧸ germIdeal H`, `x = X mod germIdeal H`, `z = e_G(x)`. -/
theorem intrinsic (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (H : Set (Fin G.n → C))
    (hH : IsConnAlgSubgroup H) (d : ℕ) (hd : varDim H = (d : WithBot ℕ∞)) :
    ((2 * d : ℕ) : Cardinal) ≤ G.locusTrdeg C (G.germIdeal C H) ∧
      (G.locusTrdeg C (G.germIdeal C H) = ((2 * d : ℕ) : Cardinal) ↔ G.IsSpecial C H) := by
  have h := WeakZilberPink.intrinsic_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) H
    ((Bridge.isConnAlgSubgroup_iff H).2 hH) d hd
  wzp_bridge
  exact h

/-- **Proposition 4.5(a).** "Let `a ∈ A ∖ 𝔽_q` and let `H ⊆ G_C` be a connected algebraic
subgroup with `Φ_a(H) ⊆ H`. Then `H` is a sub-`Φ`-module and is special. In particular every
sub-`Φ`-module is special." -/
theorem submodule_special (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (a : Polynomial Fq)
    (ha : 0 < a.natDegree) (H : Set (Fin G.n → C)) (hH : IsConnAlgSubgroup H)
    (hinv : ∀ y ∈ H, G.Phi C a y ∈ H) :
    G.IsSubModule C H ∧ G.IsSpecial C H := by
  have h := WeakZilberPink.submodule_special_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) a ha H
    ((Bridge.isConnAlgSubgroup_iff H).2 hH) (by wzp_bridge; exact hinv)
  wzp_bridge
  exact h

/-- **Proposition 4.5(b).** "A special subgroup `H_L` is a sub-`Φ`-module if and only if `L` is
the sum of its intersections with the blocks `C^{I_{λ,μ}}`, `I_{λ,μ} = {i ∈ I_λ : m_i = μ}`."
Since `L = ⊕_λ L_λ`, this says that `L` is stable under the projections onto the `m`-blocks. -/
theorem submodule_iff_blocks (R : G.RelSys) :
    G.IsSubModule C (R.specialSet C) ↔
      ∀ v ∈ R.subspace Kb, ∀ μ : ℕ, (fun i => if G.m i = μ then v i else 0) ∈ R.subspace Kb := by
  have h := WeakZilberPink.submodule_iff_blocks_proof G.toLab (C := C) R.toLab
  wzp_bridge
  exact h

/-- **Proposition 4.5(c) (last assertion of Theorem C).** "The special subgroups are exactly the sub-`Φ`-modules if and only if
the `m_i` are constant on each class `I_λ`, if and only if any two factors with isogenous
normalizations have the same rank, if and only if any two factors with isogenous normalizations are
isogenous." (Over `Kb`; special subgroups and sub-modules are defined over `k̄`.) -/
theorem special_eq_submodule_iff (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) :
    ((∀ H : Set (Fin G.n → Kb), G.IsSpecial Kb H ↔ G.IsSubModule Kb H) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → (G.φ i).r = (G.φ j).r) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b) := by
  have h := WeakZilberPink.special_eq_submodule_iff_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT)
  wzp_bridge
  exact h

end Special

/-! ## Section 4: Ax-Schanuel and Ax-Lindemann for products (Theorem C) -/

section AS

variable (G : ProdModule Fq Kb)

/-- **Theorem 4.1 (formal Ax-Schanuel, Theorem C), first assertion.** "Let `(S, x)` be a formal family of
dimension `h` over an algebraically closed field `C ⊇ k̄`. Then
`trdeg_C C(x, e_G(x)) ≥ h + dim L_x`." For every
`h ≤ dim S` there are `h + dim L_x` algebraically independent elements among the `x_i`, `e_G(x)_i`. -/
theorem formalAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭)) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.relSysOf (G.xS C 𝔭)).dim ∧
      AlgebraicIndependent C (fun j : s => G.graphL C 𝔭 j.1) := by
  have h := WeakZilberPink.formalAS_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) 𝔭 h hh
  wzp_bridge
  exact h

/-- **Theorem 4.1, second and third assertions.** "If `(S, x)` lies on `W ⊆ 𝔸^n × 𝔸^n`, then
`dim W ≥ h + dim L_x`. If moreover `dim W < h + n`, then `e_G(x)` lies on `H_L` for an `E`-rational
`L` with `codim L ≥ h + n - dim W`." `W = V(I)`; `codim L ≥ h + n - dim W` is written
`h + dim L ≤ dim W`. -/
theorem formalAS_variety (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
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
  have h' := WeakZilberPink.formalAS_variety_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) 𝔭 h hh I
    (by wzp_bridge; exact hW)
  wzp_bridge
  exact h'

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **Theorem 4.2 (analytic Ax-Schanuel).** "Let `W ⊆ Lie G × G` be algebraic over `C_∞`,
let `𝔹` be a closed polydisc with radii in `|C_∞^×|`, and let `Y` be an irreducible component of
the analytic set `{u ∈ 𝔹 : (u, e_G(u)) ∈ W}`. Then `dim W ≥ dim Y + dim L_Y`. In particular, if
`dim W < dim Y + n`, then `e_G(Y)` lies in a proper weakly special subvariety."
`𝔹` is centred at `0`, `Y = V(𝔓)` for a
prime `𝔓` of the affinoid algebra `K⟨U/ρ⟩` containing every `P(U, e_G(U))`, `P ∈ I(W)`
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
  have h := WeakZilberPink.analyticAS_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) I ρ hρ 𝔓
    (by wzp_bridge; exact hI)
  wzp_bridge
  exact h

/-- **Theorem 4.3 (Ax-Lindemann, Theorem C), first assertion.** "Let `V ⊆ G` be algebraic over `C_∞`, let
`Z ⊆ Lie G` be irreducible algebraic, let `a ∈ Z`, and let `𝔹` be a polydisc about `a` with radii
in `|C_∞^×|` such that `e_G(Z ∩ 𝔹) ⊆ V`. Put `L = L_Z`. Then `Z ⊆ a + S_L` and
`e_G(a) + H_L ⊆ V`." -/
theorem AL (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (V Z : Set (Fin G.n → K))
    (hV : IsZarClosed V) (hZ : IsIrred Z) (a : Fin G.n → K) (ha : a ∈ Z)
    (ρ : Fin G.n → ℝ) (hρ : ∀ i, ∃ c : K, c ≠ 0 ∧ ‖c‖ = ρ i)
    (hZV : ∀ u ∈ Z, (∀ i, ‖u i - a i‖ ≤ ρ i) → G.expPt K u ∈ V) :
    Z ⊆ transl a ((G.relSysSet Z a).lieSet K) ∧
      transl (G.expPt K a) ((G.relSysSet Z a).specialSet K) ⊆ V := by
  have h := WeakZilberPink.ALProof.AL_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) V Z hV hZ a ha ρ hρ
    (by wzp_bridge; exact hZV)
  wzp_bridge
  exact h

end AS

/-! ## Section 5: uniform Ax-Schanuel (Theorem A) -/

section Uniform

variable (G : ProdModule Fq Kb)

/-- **Theorem 5.1 (uniform Ax-Schanuel, Theorem A).** "Let `P` be a variety over `k̄` and
`W ⊆ 𝔸^n × 𝔸^n × P` a closed subset over `k̄`, with fibres `W_c`. There is a finite set `𝓛_W` of
`E`-rational subspaces, containing `Lie G^♮`, with the following property. Let `C ⊇ k̄` be
algebraically closed, `c ∈ P(C)`, `a, b ∈ C^n`, and let `(S, x)` be a formal family over `C` of
dimension `h` such that the equations of `W_c` vanish at `(a + x, b + e_G(x))`. Then there is
`L ∈ 𝓛_W` with `ν(x) ∈ L ⊗_C Frac S` and `h + dim L ≤ dim W_c`."
`P` is taken affine, `P = 𝔸^m` (points of `𝔸^m ∖ P` have empty fibres), `W = V(I)`. -/
theorem UAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ (RelSys.lieAll : G.RelSys) ∈ 𝓛 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧ (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I c) := by
  obtain ⟨𝓛, hfin, hlie, hall⟩ := WeakZilberPink.UAS_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) I
  refine ⟨RelSys.ofLab '' 𝓛, hfin.image _, ⟨_, hlie, rfl⟩, ?_⟩
  intro C _ _ _ c a b 𝔭 h𝔭 h hh hI
  obtain ⟨R, hR, hsat, hdim⟩ := hall C c a b 𝔭 h𝔭 h hh (by wzp_bridge; exact hI)
  exact ⟨RelSys.ofLab R, ⟨R, hR, rfl⟩, hsat, hdim⟩

/-- **Theorem 5.2.** "Let `K_0 ⊇ k̄` be algebraically closed, let `P` be a variety over `K_0`,
and let `𝒲 ⊆ 𝔸^n × 𝔸^n × P` be a constructible subset over `K_0`, with fibres `W_c`. There is a
finite set `𝓛` of `E`-rational subspaces with the following property. Let `C ⊇ K_0` be
algebraically closed, `c ∈ P(C)`, `a, b ∈ C^n`, and let `(S, x)` be a formal family over `C` of
dimension `h` such that `f(a + x, b + e_G(x)) = 0` for every polynomial `f` over `C` vanishing on
`W_c`. Then there is `L ∈ 𝓛` with `ν(x) ∈ L ⊗ Frac S` and `h + dim L ≤ dim W_c`."
`P = 𝔸^m` as in `UAS`. -/
theorem UASgeneral (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    {K₀ : Type u} [Field K₀] [IsAlgClosed K₀] [Algebra Kb K₀] {m : ℕ}
    (W : Constr K₀ ((Fin G.n ⊕ Fin G.n) ⊕ Fin m)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra K₀ C] [Algebra Kb C]
        [IsScalarTower Kb K₀ C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ MvPolynomial.vanishingIdeal C (fibreSet (W.pts C) c),
          MvPolynomial.aeval (Sum.elim
            (fun i => algebraMap C (SS C G.n 𝔭) (a i) + G.xS C 𝔭 i)
            (fun i => algebraMap C (SS C G.n 𝔭) (b i) + G.eS C 𝔭 i)) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧
          (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibreSet (W.pts C) c) := by
  obtain ⟨𝓛, hfin, hall⟩ := WeakZilberPink.UASgeneral_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) (Bridge.constrToLab W)
  refine ⟨RelSys.ofLab '' 𝓛, hfin.image _, ?_⟩
  intro C _ _ _ _ _ c a b 𝔭 h𝔭 h hh hI
  obtain ⟨R, hR, hsat, hdim⟩ := hall C c a b 𝔭 h𝔭 h hh (by wzp_bridge; exact hI)
  exact ⟨RelSys.ofLab R, ⟨R, hR, rfl⟩, hsat, hdim⟩

end Uniform

/-! ## Section 6: weak Zilber-Pink (Theorem B) -/

section WZP

variable (G : ProdModule Fq Kb)

/-- **Theorem 6.1 (weak CIT, Theorem B(a)), parts (a) and (b).** "Let `(U_p)_{p ∈ P}` be a parametric family of
irreducible subvarieties of `G` over `k̄`. There is a finite set `𝒥` of proper special subgroups
with the following property. Let `C ⊇ k̄` be algebraically closed, `p ∈ P(C)`, `J` a special
subgroup, `γ ∈ G(C)`, and let `X` be an atypical component of `U_p ∩ (γ + J)`. Then there is
`H ∈ 𝒥` such that the following hold for every `x_0 ∈ X`. (a) `X ⊆ x_0 + H` and
`dim X + dim H ≤ dim U_p + dim J`. (b) Let `J' = (J ∩ H)^0`, so that `X ⊆ x_0 + J'`. For every
irreducible component `V'` of `U_p ∩ (x_0 + H)` containing `X`, `X` is a component of
`V' ∩ (x_0 + J')` and `dim X = dim V' + dim J' - dim H`."
`P = V(IP) ⊆ 𝔸^m`, `U = V(IU) ⊆ 𝔸^n × 𝔸^m` (fibres `fibre IU p`), irreducible fibres over every
`C`. Atypical: `dim U_p + dim J < dim X + n`. `J' = H_{L_J ∩ L_H}` (`interL`, by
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
  obtain ⟨𝒥, hfin, hprop, hall⟩ := WeakZilberPink.weakCIT_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) IP IU hirr
  refine ⟨RelSys.ofLab '' 𝒥, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact hprop H hH
  intro C _ _ _ p hp J γ X hX hat
  obtain ⟨H, hH, hx⟩ := hall C p hp J.toLab γ X (by wzp_bridge; exact hX) hat
  refine ⟨RelSys.ofLab H, ⟨H, hH, rfl⟩, ?_⟩
  rw [← RelSys.toLab_ofLab H] at hx
  wzp_bridge
  exact hx

/-- **Theorem 6.4 (finiteness of weakly optimal closures, Theorem B(b)).** "For a parametric family `(V_c)` of
irreducible subvarieties of `G` over `k̄` there is a finite set `Σ` of special subgroups such that
`J_W ∈ Σ` for every algebraically closed `C ⊇ k̄`, every `c ∈ P(C)` and every `W` weakly optimal in
`V_c`." Families as in `weakCIT`. -/
theorem optimal (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W (fibre IU p) →
          ∃ R ∈ Sig, R.IsClosureOf C W := by
  obtain ⟨Sig, hfin, hall⟩ := WeakZilberPink.optimal_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) IP IU hirr
  refine ⟨RelSys.ofLab '' Sig, hfin.image _, ?_⟩
  intro C _ _ _ p hp W hW
  obtain ⟨R, hR, hcl⟩ := hall C p hp W (by wzp_bridge; exact hW)
  refine ⟨RelSys.ofLab R, ⟨R, hR, rfl⟩, ?_⟩
  rw [← RelSys.toLab_ofLab R] at hcl
  wzp_bridge
  exact hcl

end WZP

/-! ## Section 7: invariant curves and special characteristic (Theorems D and E) -/

section Examples

variable (G : ProdModule Fq Kb) {K : Type u} [Field K] [IsAlgClosed K] [Algebra Kb K]

/-- **Theorem 7.7 (Theorem D), main assertion.** "Let `K ⊇ k̄` be algebraically closed,
`a ∈ A ∖ 𝔽_q`, and let `V ⊂ G_K` be an irreducible curve with `Φ_a(V) ⊆ V`. Then `V = x_0 + B`,
where `x_0 ∈ G(k̄)` satisfies `Φ_a(x_0) = x_0` and `B` is a one-dimensional sub-`Φ`-module."
(No Ax-Schanuel input.) -/
theorem invariant (a : Polynomial Fq) (ha : 0 < a.natDegree) (V : Set (Fin G.n → K))
    (hV : IsIrred V) (hdim : varDim V = 1) (hinv : ∀ y ∈ V, G.Phi K a y ∈ V) :
    ∃ x₀ : Fin G.n → Kb, G.Phi K a (ofBase x₀) = ofBase x₀ ∧
      ∃ B : Set (Fin G.n → K), G.IsSubModule K B ∧ varDim B = 1 ∧ V = transl (ofBase x₀) B := by
  have h := WeakZilberPink.invariant_proof G.toLab a ha V hV hdim (by wzp_bridge; exact hinv)
  wzp_bridge
  exact h

/-- **Theorem 7.7, isogeny assertion.** "The factors `φ_i` for which the coordinate `y_i` is not
constant on `V` are pairwise isogenous." -/
theorem invariant_isogenous (a : Polynomial Fq) (ha : 0 < a.natDegree) (V : Set (Fin G.n → K))
    (hV : IsIrred V) (hdim : varDim V = 1) (hinv : ∀ y ∈ V, G.Phi K a y ∈ V) (i j : Fin G.n)
    (hi : ¬ ∃ c : K, ∀ y ∈ V, y i = c) (hj : ¬ ∃ c : K, ∀ y ∈ V, y j = c) :
    ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b := by
  have h := WeakZilberPink.invariant_isogenous_proof G.toLab a ha V hV hdim
    (by wzp_bridge; exact hinv) i j hi hj
  wzp_bridge
  exact h

/-- **Theorem 7.7, converse.** "If `B` is a one-dimensional sub-`Φ`-module and
`Φ_a(x_0) - x_0 ∈ B`, then `Φ_a(x_0 + B) = x_0 + B`." -/
theorem invariant_converse (a : Polynomial Fq) (ha : 0 < a.natDegree) (B : Set (Fin G.n → K))
    (hB : G.IsSubModule K B) (hdim : varDim B = 1) (x₀ : Fin G.n → K)
    (hx : G.Phi K a x₀ - x₀ ∈ B) :
    G.Phi K a '' transl x₀ B = transl x₀ B := by
  have h := WeakZilberPink.invariant_converse_proof G.toLab a ha B
    (by wzp_bridge; exact hB) hdim x₀ (by wzp_bridge; exact hx)
  wzp_bridge
  exact h

/-- **Theorem 7.9.** "Let `V ⊆ G_K` be irreducible with `Φ_a(V) ⊆ V` for some `a ∈ A ∖ 𝔽_q`,
and suppose that `V` contains a periodic point `x_0` of `Φ_a`. Then `V = x_0 + B` for a
sub-`Φ`-module `B`." Periodic: `Φ_{a^k}(x_0) = x_0` with `k ≥ 1`. -/
theorem periodic (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (a : Polynomial Fq)
    (ha : 0 < a.natDegree) (V : Set (Fin G.n → K)) (hV : IsIrred V)
    (hinv : ∀ y ∈ V, G.Phi K a y ∈ V) (x₀ : Fin G.n → K) (hx₀ : x₀ ∈ V) (k : ℕ) (hk : 0 < k)
    (hper : G.Phi K (a ^ k) x₀ = x₀) :
    ∃ B : Set (Fin G.n → K), G.IsSubModule K B ∧ V = transl x₀ B := by
  have h := WeakZilberPink.periodic_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) a ha V hV
    (by wzp_bridge; exact hinv) x₀ hx₀ k hk (by wzp_bridge; exact hper)
  wzp_bridge
  exact h

end Examples

/-- **Proposition 7.4 (Theorem E).** "Let `K` be an algebraically closed field of
characteristic `p`, let `ψ` be the Drinfeld module of special characteristic with
`ψ_T(Z) = Z^q`, and let `G = ψ^4`, with special subgroups the connected sub-`A`-modules. Let
`V = {xy = 1} ⊂ 𝔾_a^2` and `U = V × V`. There is no finite set `𝒥` of proper connected
sub-modules with the property of Theorem 6.1(a) for the surface `U`." Stated over the
single field `K` (stronger than failure of the property quantified over all `C`). -/
theorem specialchar_counterexample {K : Type*} [Field K] [IsAlgClosed K] [Algebra Fq K] :
    ¬ ∃ 𝒥 : Set (Set (Fin 4 → K)), 𝒥.Finite ∧
      (∀ H ∈ 𝒥, IsSubModSpecialChar (Fq := Fq) H ∧ H ≠ Set.univ) ∧
      ∀ J : Set (Fin 4 → K), IsSubModSpecialChar (Fq := Fq) J → ∀ (γ : Fin 4 → K)
        (X : Set (Fin 4 → K)), IsComponentOf X (hyperbolaSq K ∩ transl γ J) →
        varDim (hyperbolaSq K) + varDim J < varDim X + 4 →
        ∃ H ∈ 𝒥, ∀ x₀ ∈ X, X ⊆ transl x₀ H ∧
          varDim X + varDim H ≤ varDim (hyperbolaSq K) + varDim J := by
  have h := WeakZilberPink.Proofs.SpecialChar.specialchar_counterexample_proof (Fq := Fq) (K := K)
  wzp_bridge
  exact h

/-! ## Section 5: Hasse-Schmidt fields and ultraproducts (intermediate statements) -/

section HS

/-- **Lemma 5.5.** "Let `S` be a complete local domain containing `k̄`, with fraction field `K` and
maximal ideal `𝔪`, and let `D` be a Hasse-Schmidt structure on `K`. For every additive power series
`e(Z) = ∑_j c_j Z^{q^j}` with `c_j ∈ k̄` and every `z ∈ 𝔪`, `D(e(z)) = e(z) + e(D(z) - z)`."
Stated for `S = C⟦X_1,…,X_N⟧ ⧸ 𝔭`, `z = f mod 𝔭` with `f(0) = 0`. -/
theorem HSE {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {N h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin N) C)) [𝔭.IsPrime] (H : HSField Kb (LL C N 𝔭) h)
    (c : ℕ → Kb) (f : MvPowerSeries (Fin N) C) (hf : MvPowerSeries.constantCoeff f = 0) :
    H (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭
        (addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f))) =
      algebraMap (LL C N 𝔭) _ (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭
        (addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f))) +
      addSubst (Fintype.card Fq) (fun j => algebraMap Kb (LL C N 𝔭) (c j))
        (H (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭 f)) -
          algebraMap (LL C N 𝔭) _ (algebraMap (SS C N 𝔭) (LL C N 𝔭) (Ideal.Quotient.mk 𝔭 f))) := by
  have h' := WeakZilberPink.HSE_proof (Fq := Fq) 𝔭 H.toLab c f hf
  wzp_bridge
  exact h'

/-- **Lemma 5.6.** "Let `(S, x)` be a formal family of dimension `h ≥ 1` over an algebraically
closed field `C ⊇ k̄`, with fraction field `K`. There is a `C`-linear Hasse-Schmidt structure `D` of
rank `h` on `K` with: (i) the Jacobian rank of `x` is `h`; (ii) `⋂_k ker δ_k = K^p`;
(iii) [...] `K^D = C`." Item (iii) is stated through its last clause `K^D = C`; the other clauses
of (iii) (normalization `S'`) are proof internals. `p = ringChar Fq`. -/
theorem HSformal {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] (hh : ringKrullDim (SS C n 𝔭) = h)
    (h1 : 1 ≤ h) :
    ∃ H : HSField Kb (LL C n 𝔭) h,
      (∀ c : C, H (algebraMap C (LL C n 𝔭) c) =
        algebraMap (LL C n 𝔭) _ (algebraMap C (LL C n 𝔭) c)) ∧
      H.jacRank (fun i => algebraMap (SS C n 𝔭) (LL C n 𝔭)
        (Ideal.Quotient.mk 𝔭 (MvPowerSeries.X i))) = h ∧
      (∀ f : LL C n 𝔭, (∀ k, H.delta k f = 0) ↔ ∃ g : LL C n 𝔭, f = g ^ ringChar Fq) ∧
      (H.constField : Set (LL C n 𝔭)) = Set.range (algebraMap C (LL C n 𝔭)) := by
  obtain ⟨H, h1, h2, h3, h4⟩ := WeakZilberPink.HSformal_proof (Fq := Fq) (Kb := Kb) 𝔭 hh h1
  exact ⟨HSStructure.ofLab H, h1, h2, h3, h4⟩

/-- **Lemma 5.6(iii), Frobenius clauses**. The clauses of (iii) consumed by Lemma 5.8(b) and Proposition 5.10, stated without
the normalization `S'`: (a) "`𝔪_{S'} ∩ ⋂_e K^{p^e} = 0`": a nonzero `u = f mod 𝔭 ∈ 𝔪_S` is not a
`p^e`-th power in `K` for some `e`; (b) Lemma 5.8(b) at one `N`: if `u = f mod 𝔭 ∈ 𝔪_S` equals
`g^{p^e}` in `K`, then for every Hasse-Schmidt structure `H` on `K` and every additive series
`e_ψ = ∑_j c_j Z^{q^j}` over `k̄` with `c_j = c'_j^{p^e}`, `e_ψ(u) = E^{p^e}` for some `E ∈ K`
with `(g, E)` an exponential pair for `e_{ψ'} = ∑_j c'_j Z^{q^j}` (so `(u, e_ψ(u))` is an
exponential pair for the rescaled structure `D_{[e]}`, by `HSStructure.coeff_smul_map_pow`).
`p = ringChar Fq`, `q = |Fq|`. -/
theorem HSformal_frob {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime] :
    (∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      Ideal.Quotient.mk 𝔭 f ≠ 0 →
      ∃ e : ℕ, ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) ≠ g ^ (ringChar Fq ^ e)) ∧
    (∀ (H : HSField Kb (LL C n 𝔭) h) (c c' : ℕ → Kb) (e : ℕ),
      (∀ j, c' j ^ (ringChar Fq ^ e) = c j) →
      ∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) = g ^ (ringChar Fq ^ e) →
      ∃ E : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭
          (addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f)) =
            E ^ (ringChar Fq ^ e) ∧
        H E = algebraMap (LL C n 𝔭) _ E +
          addSubst (Fintype.card Fq) (fun j => algebraMap Kb (LL C n 𝔭) (c' j))
            (H g - algebraMap (LL C n 𝔭) _ g)) := by
  obtain ⟨h1, h2⟩ := WeakZilberPink.HSformal_frob_proof (Fq := Fq) (Kb := Kb) (h := h) 𝔭
  exact ⟨h1, fun H c c' e hc f hf g hg => h2 H.toLab c c' e hc f hf g hg⟩

/-- **Theorem 5.7 (Ax-Schanuel for Hasse-Schmidt fields).** "Let `(K, D)` be a Hasse-Schmidt field
of rank `h` over `k̄` with constant field `F`, let `(x, z)` be an exponential pair for
`φ_1, …, φ_n`, and let `ρ` be the Jacobian rank of `x`. Then
`trdeg_F F(x, z) ≥ ρ + n - |R_F(x)|`." Here `n - |R_F(x)| = dim R_F(x)^⊥ = (relSysModConst).dim`;
the conclusion is in the "algebraically independent subfamily" form. -/
theorem HSAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    {K : Type u} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x z : Fin G.n → K) (hxz : G.IsExpPair H x z) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = H.jacRank x + (G.relSysModConst H x).dim ∧
      AlgebraicIndependent H.constField (fun j : s => Sum.elim x z j.1) := by
  have h := WeakZilberPink.HSAS_proof (Bridge.hPink hP) (Bridge.hTate hT) G.toLab H.toLab x z
    ((ProdModule.isExpPair_toLab G H x z).2 hxz)
  exact h

/-- **Theorem 5.11 (Ax-Schanuel in the ultraproduct).** "Let `R_∞` be the honest relation
system of `x*`, consisting of the `c` with `ℓ_c(x_N) = 0` for `𝒰`-almost all `N`. Then
`trdeg_𝒞 𝒞(x*, e_G(x*)) ≥ h + n - |R_∞|`." Here `x* = [x_N]`, `e_G(x*) = [e_G(x_N)]` in
`K* = ∏ Frac S_N / 𝒰`, `n - |R_∞| = (honestRelSys).dim`, and the formal families have dimension
at least `h` for `𝒰`-almost all `N` (the manuscript's `dim S_N = h` for all `N`; the conclusion
is monotone in `h`). Conclusion in the "algebraically independent subfamily" form. -/
theorem ultraAS (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)]
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) [∀ N, (𝔭 N).IsPrime] (h : ℕ)
    (hh : ∀ᶠ N in (𝒰 : Filter ι), (h : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N))) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.honestRelSys 𝒰 C 𝔭).dim ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) G.n (𝔭 N)))).fieldRange
        (fun j : s => Ultraproduct.mk 𝒰 (fun N => LL (C N) G.n (𝔭 N))
          (fun N => G.graphL (C N) (𝔭 N) j.1)) := by
  have h' := WeakZilberPink.ultraAS_proof (Bridge.hPink hP) (Bridge.hTate hT) G.toLab 𝒰 C 𝔭 h hh
  wzp_bridge
  exact h'

/-- **Proposition 5.10 (multi-scale Schanuel).** "Let each of `ψ_1, …, ψ_s` be one of the
representatives `ψ_λ`, and let `u_j = [u_{j,N}]` with `u_{j,N} ∈ 𝔪_{S_N}`. Suppose that, for each
`λ`, the `u_j` attached to `ψ_λ` are honestly linearly independent over `E_λ`. Then
`trdeg_𝒞 𝒞(u, e_ψ(u)) ≥ s`." `ψ_j = ψ_{lam j}`, `u_{j,N} = f j N mod 𝔭_N` with `f j N(0) = 0`,
`e_ψ(u_j) = [e_{ψ_{lam j}}(u_{j,N})]` (formal substitution). Honest independence: a family
`c ∈ E_λ^{\{j : lam j = λ\}}` with `∑ c_j u_{j,N} = 0` for `𝒰`-almost all `N` is zero. The formal
families may have any number `M` of variables and any dimension. -/
theorem multiscale (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)] {M : ℕ}
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin M) (C N))) [∀ N, (𝔭 N).IsPrime]
    {s : ℕ} (lam : Fin s → Fin G.cd.ℓ) (f : Fin s → ∀ N, MvPowerSeries (Fin M) (C N))
    (hf : ∀ j N, MvPowerSeries.constantCoeff (f j N) = 0)
    (hind : ∀ l : Fin G.cd.ℓ, ∀ c : {j : Fin s // lam j = l} → G.E l,
      (∀ᶠ N in (𝒰 : Filter ι), ∑ j, algebraMap Kb (SS (C N) M (𝔭 N)) (c j : Kb) *
        Ideal.Quotient.mk (𝔭 N) (f j.1 N) = 0) → c = 0) :
    ∃ t : Finset (Fin s ⊕ Fin s), t.card = s ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) M (𝔭 N)))).fieldRange
        (fun j : t => Ultraproduct.mk 𝒰 (fun N => LL (C N) M (𝔭 N)) (fun N =>
          algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
            (Sum.elim (fun j => f j N)
              (fun j => addSubst (G.cd.ψ (lam j)).Q0
                (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam j)).expCoeff k)) (f j N)) j.1)))) := by
  have h := WeakZilberPink.multiscale_proof (Bridge.hPink hP) (Bridge.hTate hT) G.toLab 𝒰 C 𝔭 lam f hf hind
  wzp_bridge
  exact h

end HS

/-! ## Special closures and the anomalous locus (Corollaries 3.5 and 6.5) -/

section Additions

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **Corollary 3.5, last clause.** "The translate `⟨X⟩ = x_0 + J_X` is the smallest weakly
special subvariety containing `X`." Here `J_X = H_R` for any `R` with `R.IsClosureOf C X`. -/
theorem weaklySpecial_closure (X : Set (Fin G.n → C)) (hX : IsIrred X) (R : G.RelSys)
    (hR : R.IsClosureOf C X) (x₀ : Fin G.n → C) (hx₀ : x₀ ∈ X) :
    X ⊆ transl x₀ (R.specialSet C) ∧ G.IsWeaklySpecial C (transl x₀ (R.specialSet C)) ∧
      ∀ Y : Set (Fin G.n → C), G.IsWeaklySpecial C Y → X ⊆ Y → transl x₀ (R.specialSet C) ⊆ Y := by
  have h := WeakZilberPink.weaklySpecial_closure_proof G.toLab X hX R.toLab
    ((isClosureOf_toLab G C R X).2 hR) x₀ hx₀
  wzp_bridge
  exact h

/-- **Corollary 6.5 (anomalous locus).** "An irreducible `X ⊆ V` of positive dimension is
*anomalous* in `V` if `X ⊆ b + J` for a special `J` with `dim X > max(0, dim V + dim J - n)`.
Let `V ⊆ G_C` be irreducible. The union `V^an` of the anomalous subvarieties of `V` is Zariski
closed. Explicitly, with `Σ` given by Theorem 6.4 for the single variety `V`,
`V^an = ⋃_{H ∈ Σ} {v ∈ V : dim_v (V ∩ (v + H)) > max(0, dim V + dim H - n)}`."
`dim X > max(0, e)` is written `1 ≤ dim X` and `dim V + dim J < dim X + n` (no truncated
subtraction). The local dimension condition `dim_v (V ∩ (v + H)) > max(0, e)` is written as the
existence of an irreducible `X ∋ v` in `V ∩ (v + H)` with the same inequalities. The set `Σ` is
only asserted to be finite (in the manuscript it is the `Σ` of Theorem 6.4, which is the content
of the proof). -/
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
  obtain ⟨hcl, Sig, hfin, heq⟩ := WeakZilberPink.anomalous_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) V hV
  rw [biUnion_toLab] at heq
  refine ⟨?_, RelSys.toLab ⁻¹' Sig, hfin.preimage (toLab_injective G).injOn, ?_⟩
  · wzp_bridge
    exact hcl
  · wzp_bridge
    exact heq

end Additions

/-! ## Lemma 3.3(b), (c) analytic part and Theorem 4.3, maximal case -/

section S6

variable (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [IsUltrametricDist K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **Lemma 3.3(b), analytic part.** "Over `C_∞` we have `e_G(S_L) = H_L(C_∞)`." -/
theorem special_exp_image (R : G.RelSys) : G.expPt K '' R.lieSet K = R.specialSet K := by
  have h := WeakZilberPink.special_exp_image_proof G.toLab (K := K) R.toLab
  wzp_bridge
  exact h

/-- **Lemma 3.3(c).** "`e_G^{-1}(H_L) = S_L + Λ_G`, and there is `ε > 0` with
`e_G^{-1}(H_L) ∩ B_ε = S_L ∩ B_ε`." -/
theorem exp_preimage_special (R : G.RelSys) :
    {u | G.expPt K u ∈ R.specialSet K} =
        Set.image2 (· + ·) (R.lieSet K) {l | G.expPt K l = 0} ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ u : Fin G.n → K, (∀ i, ‖u i‖ < ε) →
        (G.expPt K u ∈ R.specialSet K ↔ u ∈ R.lieSet K) := by
  have h := WeakZilberPink.exp_preimage_special_proof G.toLab (K := K) R.toLab
  wzp_bridge
  exact h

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
  have h := WeakZilberPink.AL_maximal_proof G.toLab (Bridge.hPink hP) (Bridge.hTate hT) V Z hV hZ a ha
    (by wzp_bridge; exact hZV) (by wzp_bridge; exact hmax)
  wzp_bridge
  exact h


end S6

end

end DrinfeldWeakZilberPink

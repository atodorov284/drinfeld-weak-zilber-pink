module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Foundations.FormalAS
public import DrinfeldWeakZilberPink.Unified.SupportingV2
public import DrinfeldWeakZilberPink.Infra.RelSys

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `thm:formalAS` in the frozen form (`WeakZilberPink.Statement.formalAS`)

`formalAS_proof` has exactly the type of the frozen `formalAS` (`Statement.lean`). It is the
`DenisAxSchanuel`-style theorem `WeakZilberPink.formalAS` (`FormalAS.lean`) transported from the
product `G` over `Kb = k̄` to the base change over `C`:

* base change of `DrinfeldData`, morphisms, `NormData`, `ClassData` along `f : Kb →ₐ[k] C`
  (`ProdModule.famC`, `ProdModule.normC`, `ProdModule.cdC`); morphisms over `C` between base
  changes descend to `Kb` (`isMorphG_descend`: their coefficients are algebraic over `k`, and `Kb`
  is algebraically closed), so `E_{φ_C} = f(E_φ)` and the classes stay non-isogenous;
* `expObs (famC) = graphL` (`addX_inputCoeff_X`, `expCoeff_mapAlgHom`);
* `dim L_x`: `dimLx (cdC) = (relSysOf x).dim` (`dimLx_eq_relSysOf_dim`).
-/

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Generic transport lemmas -/

section Transport

variable {A B : Type*} [Field A] [Field B] [Algebra (RatFunc Fq) A] [Algebra (RatFunc Fq) B]
variable (f : A →ₐ[RatFunc Fq] B)

theorem phiCoeffsG_mapAlgHom (φ : DrinfeldData Fq A) (j : ℕ) :
    (φ.mapAlgHom f).phiCoeffsG j = f (φ.phiCoeffsG j) := by
  unfold DrinfeldData.phiCoeffsG
  split_ifs
  · simp [theta]
  · rfl

theorem addIdG_map (j : ℕ) : (addIdG : ℕ → B) j = f ((addIdG : ℕ → A) j) := by
  unfold addIdG; split_ifs <;> simp

theorem addCompPowG_map (Q : ℕ) (D : ℕ → A) (m j : ℕ) :
    addCompPowG Q (fun i => f (D i)) m j = f (addCompPowG Q D m j) := by
  induction m generalizing j with
  | zero => exact addIdG_map f j
  | succ m ih =>
    show addCompG Q (fun i => f (D i)) (addCompPowG Q (fun i => f (D i)) m) j = _
    rw [show addCompPowG Q (fun i => f (D i)) m = fun i => f (addCompPowG Q D m i) from funext ih]
    exact addCompG_ringHom f.toRingHom Q D _ j

theorem isMorphG_mapAlgHom {φ ψ : DrinfeldData Fq A} {b : ℕ → A} (hb : IsMorphG φ ψ b) :
    IsMorphG (φ.mapAlgHom f) (ψ.mapAlgHom f) (fun i => f (b i)) := by
  obtain ⟨hφ, hψ, ⟨N, hN⟩, hc⟩ := hb
  refine ⟨hφ, hψ, ⟨N, fun i hi => by simp [hN i hi]⟩, ?_⟩
  funext j
  have e1 : (φ.mapAlgHom f).phiCoeffsG = fun i => f (φ.phiCoeffsG i) :=
    funext (phiCoeffsG_mapAlgHom f φ)
  have e2 : (ψ.mapAlgHom f).phiCoeffsG = fun i => f (ψ.phiCoeffsG i) :=
    funext (phiCoeffsG_mapAlgHom f ψ)
  have h1 := addCompG_ringHom f.toRingHom (Fintype.card Fq) b φ.phiCoeffsG j
  have h2 := addCompG_ringHom f.toRingHom (Fintype.card Fq) ψ.phiCoeffsG b j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
  rw [e1, e2, h1, h2]
  exact congrArg f (congrFun hc j)

theorem isMorphG_of_mapAlgHom {φ ψ : DrinfeldData Fq A} {b : ℕ → A}
    (hb : IsMorphG (φ.mapAlgHom f) (ψ.mapAlgHom f) (fun i => f (b i))) : IsMorphG φ ψ b := by
  obtain ⟨hφ, hψ, ⟨N, hN⟩, hc⟩ := hb
  refine ⟨hφ, hψ, ⟨N, fun i hi => f.toRingHom.injective (by simpa using hN i hi)⟩, ?_⟩
  funext j
  have e1 : (φ.mapAlgHom f).phiCoeffsG = fun i => f (φ.phiCoeffsG i) :=
    funext (phiCoeffsG_mapAlgHom f φ)
  have e2 : (ψ.mapAlgHom f).phiCoeffsG = fun i => f (ψ.phiCoeffsG i) :=
    funext (phiCoeffsG_mapAlgHom f ψ)
  have := congrFun hc j
  have h1 := addCompG_ringHom f.toRingHom (Fintype.card Fq) b φ.phiCoeffsG j
  have h2 := addCompG_ringHom f.toRingHom (Fintype.card Fq) ψ.phiCoeffsG b j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1 h2
  rw [e1, e2, h1, h2] at this
  exact f.toRingHom.injective this

end Transport

/-! ### Descent from `C` to `Kb = k̄` -/

section Descent

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable {C : Type*} [Field C] [IsAlgClosed C] [Algebra Kb C] [Algebra (RatFunc Fq) C]
  [IsScalarTower (RatFunc Fq) Kb C]

/-- An element of `C` algebraic over `k` comes from `Kb`. -/
theorem mem_range_of_isAlgebraic {x : C} (hx : IsAlgebraic (RatFunc Fq) x) :
    x ∈ Set.range (algebraMap Kb C) := by
  have hx' : IsAlgebraic Kb x := hx.tower_top Kb
  have hint : IsIntegral Kb x := hx'.isIntegral
  have : FiniteDimensional Kb (IntermediateField.adjoin Kb {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic Kb (IntermediateField.adjoin Kb {x}) := Algebra.IsAlgebraic.of_finite _ _
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
    (IntermediateField.adjoin Kb {x})
  have hmem : x ∈ IntermediateField.adjoin Kb {x} := IntermediateField.mem_adjoin_simple_self Kb x
  rw [hbot] at hmem
  exact IntermediateField.mem_bot.1 hmem

/-- **Descent of morphisms.** A morphism over `C` between base changes of Drinfeld modules over
`Kb` is the base change of a morphism over `Kb`. -/
theorem isMorphG_descend {φ ψ : DrinfeldData Fq Kb} {b : ℕ → C}
    (hb : IsMorphG (φ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb C))
      (ψ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb C)) b) :
    ∃ b' : ℕ → Kb, b = (fun i => algebraMap Kb C (b' i)) ∧ IsMorphG φ ψ b' := by
  have hr : ∀ i, b i ∈ Set.range (algebraMap Kb C) := fun i =>
    mem_range_of_isAlgebraic (isMorphG_coeff_isAlgebraic hb i)
  choose b' hb' using hr
  have hbeq : b = fun i => algebraMap Kb C (b' i) := funext fun i => (hb' i).symm
  refine ⟨b', hbeq, isMorphG_of_mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb C) ?_⟩
  rw [hbeq] at hb
  exact hb

/-- `E_{φ_C} = f(E_φ)`. -/
theorem endField_mapAlgHom (φ : DrinfeldData Fq Kb) :
    endField (φ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb C)) =
      (endField φ).map (IsScalarTower.toAlgHom (RatFunc Fq) Kb C) := by
  set f := IsScalarTower.toAlgHom (RatFunc Fq) Kb C
  unfold endField
  rw [IntermediateField.adjoin_map]
  congr 1
  ext d
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', rfl, hb'⟩ := isMorphG_descend hb
    exact ⟨b' 0, ⟨b', hb', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b', hb', rfl⟩, rfl⟩
    exact ⟨fun i => f (b' i), isMorphG_mapAlgHom f hb', rfl⟩

theorem finInsepDegree_endField_mapAlgHom (φ : DrinfeldData Fq Kb) :
    Field.finInsepDegree (RatFunc Fq)
        (endField (φ.mapAlgHom (IsScalarTower.toAlgHom (RatFunc Fq) Kb C))) =
      Field.finInsepDegree (RatFunc Fq) (endField φ) := by
  rw [endField_mapAlgHom]
  exact (Field.finInsepDegree_eq_of_equiv _ _ _
    ((endField φ).equivMap (IsScalarTower.toAlgHom (RatFunc Fq) Kb C))).symm

end Descent

/-! ### Base change of `G` to `C` -/

section BaseChange

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable (C : Type*) [Field C] [IsAlgClosed C] [Algebra Kb C] [Algebra (RatFunc Fq) C]
  [IsScalarTower (RatFunc Fq) Kb C]

/-- `f : Kb →ₐ[k] C`. -/
abbrev fKb : Kb →ₐ[RatFunc Fq] C := IsScalarTower.toAlgHom (RatFunc Fq) Kb C

/-- The family over `C` of the base changes `φ_{i,C}`, all lengths one. -/
def ProdModule.famC : Family Fq C :=
  ⟨G.n, fun i => (G.φ i).mapAlgHom (fKb C), fun _ => 1, fun _ => Nat.one_pos⟩

/-- Base change of the normalization data. -/
def ProdModule.normC (i : Fin G.n) : NormData ((G.famC C).φ i) where
  m := (G.N i).m
  m_eq := by
    show (G.N i).m = Field.finInsepDegree (RatFunc Fq) (endField ((G.φ i).mapAlgHom (fKb C)))
    rw [finInsepDegree_endField_mapAlgHom]; exact (G.N i).m_eq
  φ' := (G.N i).φ'.mapAlgHom (fKb C)
  P := fun j => fKb C ((G.N i).P j)
  P_morph := isMorphG_mapAlgHom (fKb C) (G.N i).P_morph
  P_zero := by simp [(G.N i).P_zero]
  D := fun j => fKb C ((G.N i).D j)
  D_morph := isMorphG_mapAlgHom (fKb C) (G.N i).D_morph
  D_pow := by
    funext j
    rw [addCompPowG_map, (G.N i).D_pow, phiCoeffsG_mapAlgHom]
  φnat := (G.N i).φnat.mapAlgHom (fKb C)
  φnat_s := (G.N i).φnat_s
  φnat_coeff := fun j => by
    rw [phiCoeffsG_mapAlgHom, (G.N i).φnat_coeff, map_pow]

/-- Base change of the isogeny classes. -/
def ProdModule.cdC : ClassData (G.famC C) (G.normC C) where
  ℓ := G.cd.ℓ
  cls := G.cd.cls
  cls_surj := G.cd.cls_surj
  ψ := fun lam => (G.cd.ψ lam).mapAlgHom (fKb C)
  ψ_s := G.cd.ψ_s
  iso := fun i j => fKb C (G.cd.iso i j)
  iso_morph := fun i => isMorphG_mapAlgHom (fKb C) (G.cd.iso_morph i)
  iso_ne := fun i h => G.cd.iso_ne i (funext fun j => (fKb (Fq := Fq) C).toRingHom.injective
    (by have := congrFun h j; simpa using this))
  sep := fun lam lam' hne b hb => by
    obtain ⟨b', rfl, hb'⟩ := isMorphG_descend hb
    have := G.cd.sep lam lam' hne b' hb'
    subst this
    funext j; simp

theorem famC_s (i : Fin (G.famC C).n) : ((G.famC C).φ i).s = 1 := G.s_eq i

end BaseChange

/-! ### The coordinates `(x, e_G(x))` -/

theorem addX_inputCoeff_X {C : Type*} [Field C] {n : ℕ} (Q : ℕ) (i : Fin n) :
    addX Q (DrinfeldData.inputCoeff : ℕ → C) i = MvPowerSeries.X i := by
  classical
  ext m
  rw [MvPowerSeries.coeff_X]
  show (if h : ∃ k, m = Finsupp.single i (Q ^ k) then DrinfeldData.inputCoeff (Nat.find h)
    else 0) = _
  by_cases hm : m = Finsupp.single i 1
  · have hex : ∃ k, m = Finsupp.single i (Q ^ k) := ⟨0, by simpa using hm⟩
    rw [dite_cond_eq_true (eq_true hex), if_pos hm]
    have : Nat.find hex = 0 := (Nat.find_eq_zero hex).mpr (by simpa using hm)
    simp [this, DrinfeldData.inputCoeff]
  · rw [if_neg hm]
    split_ifs with hex
    · have : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        exact hm (by simpa using this)
      simp [this, DrinfeldData.inputCoeff]
    · rfl

section Coords

variable {Kb : Type*} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)
variable (C : Type*) [Field C] [IsAlgClosed C] [Algebra Kb C] [Algebra (RatFunc Fq) C]
  [IsScalarTower (RatFunc Fq) Kb C]

theorem expObs_famC (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) :
    expObs (G.famC C) 𝔭 = G.graphL C 𝔭 := by
  funext j
  rcases j with i | i
  · show algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭)
        (algebraMap C (SS C G.n 𝔭) 0 + Ideal.Quotient.mk 𝔭 (addX _ DrinfeldData.inputCoeff i)) = _
    rw [map_zero, zero_add]
    exact congrArg (fun z => algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭) (Ideal.Quotient.mk 𝔭 z))
      (addX_inputCoeff_X _ _)
  · show algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭)
        (algebraMap C (SS C G.n 𝔭) 0 + Ideal.Quotient.mk 𝔭
          (addX ((G.φ i).mapAlgHom (fKb C)).Q0 ((G.φ i).mapAlgHom (fKb C)).expCoeff i)) = _
    rw [map_zero, zero_add]
    have : ((G.φ i).mapAlgHom (fKb C)).expCoeff = G.expCoeffC C i := by
      funext m; rw [DrinfeldData.expCoeff_mapAlgHom]; rfl
    rw [this]
    rfl

/-- **`dim L_x`**: the count of `FormalAS.lean` is the dimension of the frozen `L_x`
(proved, via `relSysOf_dim_eq_sum` and `finrank_span_eq_of_compat` of `Infra/RelSys.lean`). Route: (A) for each class `λ` let `Φ_λ : E_λ^{I_λ} → S`,
`c ↦ ∑ c_i ν(x)_i`; `R(x)_λ = span {c | Φ_λ c = 0} = ker Φ_λ`, and `ν(x)_i = cd_C.u 0 𝔭 i`
(scalar tower `Kb → C → S`), so `dimLx` is `∑_λ finrank_E (range Φ_λ) = ∑_λ (|I_λ| - dim_E R_λ)`,
transporting `E_{ψ_{λ,C}} = f(E_λ)` (`endField_mapAlgHom`) with `rank_eq_of_equiv_equiv`;
(B) with an `E_λ`-basis `b_{λ,t}` of each `R_λ`, `R.subspace Kb = ker Ψ`,
`Ψ v = (form λ b_{λ,t} v)_{λ,t}`; the rows of `Ψ` are `Kb`-independent (vectors over the subfield
`E_λ ⊆ Kb` independent over `E_λ` stay independent over `Kb`, and blocks have disjoint supports),
so `dim = n - ∑_λ dim_E R_λ`. -/
theorem dimLx_eq_relSysOf_dim (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime] :
    dimLx (G.cdC C) 𝔭 = (G.relSysOf (G.xS C 𝔭)).dim := by
  rw [G.relSysOf_dim_eq_sum]
  unfold dimLx
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hu : ∀ i, (G.cdC C).u (fun _ => 0) 𝔭 i = G.nu (G.xS C 𝔭) i := by
    intro i
    simp [ClassData.u, ProdModule.cdC, ProdModule.normC, Family.xi, Family.arg, FormalArg.toS,
      ProdModule.nu, ProdModule.xS, ProdModule.β, ProdModule.m,
      IsScalarTower.algebraMap_apply Kb C (SS C G.n 𝔭)]
    rfl
  have hset : {y | ∃ i, (G.cdC C).cls i = lam ∧ y = (G.cdC C).u (fun _ => 0) 𝔭 i} =
      {y : SS C G.n 𝔭 | ∃ i, G.cd.cls i = lam ∧ y = G.nu (G.xS C 𝔭) i} := by
    ext y
    simp only [Set.mem_setOf_eq, hu]
    rfl
  rw [hset]
  have hmem : ∀ e : G.E lam, fKb (Fq := Fq) C (e : Kb) ∈ endField ((G.cdC C).ψ lam) := by
    intro e
    show _ ∈ endField ((G.cd.ψ lam).mapAlgHom (fKb C))
    rw [endField_mapAlgHom]
    exact ⟨e, e.2, rfl⟩
  symm
  refine finrank_span_eq_of_compat (fun e => ⟨fKb (Fq := Fq) C (e : Kb), hmem e⟩) ⟨fun e e' h => ?_,
    fun y => ?_⟩ (fun e => ?_) _
  · exact Subtype.ext ((fKb (Fq := Fq) C).toRingHom.injective (congrArg Subtype.val h))
  · have hy : (y : C) ∈ (G.E lam).map (fKb (Fq := Fq) C) := by
      have := y.2
      change (y : C) ∈ endField ((G.cd.ψ lam).mapAlgHom (fKb C)) at this
      rwa [endField_mapAlgHom] at this
    obtain ⟨e, he, hey⟩ := hy
    exact ⟨⟨e, he⟩, Subtype.ext hey⟩
  · show algebraMap C (SS C G.n 𝔭) (fKb C (e : Kb)) = algebraMap Kb (SS C G.n 𝔭) (e : Kb)
    rw [IsScalarTower.algebraMap_apply Kb C (SS C G.n 𝔭)]
    rfl

end Coords

/-! ### The frozen statement -/

/-- **`thm:formalAS`, first assertion, frozen form** (`WeakZilberPink.formalAS` of
`Statement.lean`, same type). -/
theorem formalAS_proof {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
    [Algebra.IsAlgebraic (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
    {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]
    (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h : ℕ) (hh : (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭)) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.relSysOf (G.xS C 𝔭)).dim ∧
      AlgebraicIndependent C (fun j : s => G.graphL C 𝔭 j.1) := by
  let _ : Algebra (RatFunc Fq) C :=
    ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  have : IsScalarTower (RatFunc Fq) Kb C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨s, hs, hind⟩ := @formalAS_das Fq _ _ C _ _ _ hP hT (G.famC C) (famC_s G C) (G.normC C)
    (G.cdC C) 𝔭 ‹_› h hh
  refine ⟨s, hs.trans (congrArg (h + ·) (dimLx_eq_relSysOf_dim G C 𝔭)), ?_⟩
  rw [← expObs_famC G C 𝔭]
  exact hind

end

end WeakZilberPink

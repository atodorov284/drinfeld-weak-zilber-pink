module

public import DrinfeldWeakZilberPink.Defs
public import DrinfeldWeakZilberPink.Foundations.Defs

@[expose] public section


set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# Identification of the definitions

The development states its results with its own copies of the definitions of `Defs.lean`: those
of the unified release in namespace `DenisAxSchanuel` and those of this paper in namespace
`WeakZilberPink`. This file transports the structures of `Defs.lean` to those of the development
(`toLab`, `ofLab`) and proves that every definition of `Defs.lean` agrees with its counterpart at
the transported data, so that the theorems of the development give the statements of `Main.lean`
and `Supporting.lean`. The hypotheses `H_Pink` and `H_Tate` of `Defs.lean` imply those of the
development.

* Definitional (`rfl`/`Iff.rfl`): the variety notions, families, `m`, `β`, `E`, `Idx`, `nu`,
  `form`, `RelSys.subspace`, `dim`, `Sat`, `lieAll`, `interL`, `sumL`, `relSysPred`, `relSysOf`,
  `relSysSet`, `xS`, `lieSet`, `relSysAnalytic`, `honestRelSys`, the Hasse-Schmidt API.
* Propositional: `expCoeff` (well-founded recursion on both sides) and everything built on the
  exponential (`expCoeffC`, `expSeries`, `expSubst`, `eS`, `graphL`, `shiftedPt`, `locusTrdeg`,
  `germIdeal`, `specialIdeal`, `specialSet`, `IsSpecial`, `IsClosureOf`, `closureDim`,
  `IsWeaklyOptimal`, `expPt`, `graphSer`, `graphEval`, `IsExpPair`); `addCompPow` (recursion) and
  `Phi`, `IsSubModule`; the hypotheses `H_Pink`, `H_Tate` (release implies lab); `CinfField`.
-/

open scoped RatFunc

universe u v w

namespace DrinfeldWeakZilberPink.Bridge

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ### Transports of the shared structures -/

section Shared

variable {C : Type*} [Field C] [Algebra (RatFunc Fq) C]

/-- The lab copy of a release `DrinfeldData` (same fields). -/
abbrev ddToLab (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) : DenisAxSchanuel.DrinfeldData Fq C :=
  ⟨φ.s, φ.s_pos, φ.r, φ.r_pos, φ.κ, φ.κ_alg, φ.κ_top, φ.κ_supp⟩

/-- The release copy of a lab `DrinfeldData`. -/
abbrev ddOfLab (φ : DenisAxSchanuel.DrinfeldData Fq C) : UnifiedDrinfeldSchanuel.DrinfeldData Fq C :=
  ⟨φ.s, φ.s_pos, φ.r, φ.r_pos, φ.κ, φ.κ_alg, φ.κ_top, φ.κ_supp⟩

/-- The coefficients of `e_φ` (well-founded recursion on both sides): release and lab agree. -/
theorem expCoeff_eq (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) :
    (ddToLab φ).expCoeff = φ.expCoeff := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [DenisAxSchanuel.DrinfeldData.expCoeff, UnifiedDrinfeldSchanuel.DrinfeldData.expCoeff]
    | succ n =>
      rw [DenisAxSchanuel.DrinfeldData.expCoeff, UnifiedDrinfeldSchanuel.DrinfeldData.expCoeff]
      refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
      rw [ih (n - j) (by omega)]
      rfl

theorem addCompPow_eq (Q : ℕ) (D : ℕ → C) (m : ℕ) :
    DenisAxSchanuel.addCompPowG Q D m = UnifiedDrinfeldSchanuel.addCompPow Q D m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show DenisAxSchanuel.addCompG Q D (DenisAxSchanuel.addCompPowG Q D m) =
      UnifiedDrinfeldSchanuel.addComp Q D (UnifiedDrinfeldSchanuel.addCompPow Q D m)
    rw [ih]
    rfl

/-- The lab copy of a release normalization. -/
abbrev normToLab {φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C}
    (N : UnifiedDrinfeldSchanuel.NormData φ) : DenisAxSchanuel.NormData (ddToLab φ) where
  m := N.m
  m_eq := N.m_eq
  φ' := ddToLab N.φ'
  P := N.P
  P_morph := N.P_morph
  P_zero := N.P_zero
  D := N.D
  D_morph := N.D_morph
  D_pow := (addCompPow_eq _ _ _).trans N.D_pow
  φnat := ddToLab N.φnat
  φnat_s := N.φnat_s
  φnat_coeff := N.φnat_coeff

/-- The lab copy of a release family. -/
abbrev familyToLab (F : UnifiedDrinfeldSchanuel.Family Fq C) : DenisAxSchanuel.Family Fq C :=
  ⟨F.n, fun i => ddToLab (F.φ i), F.l, F.l_pos⟩

/-- The lab copy of a release choice of isogeny classes. -/
abbrev classToLab {F : UnifiedDrinfeldSchanuel.Family Fq C}
    {N : ∀ i, UnifiedDrinfeldSchanuel.NormData (F.φ i)}
    (cd : UnifiedDrinfeldSchanuel.ClassData F N) :
    DenisAxSchanuel.ClassData (familyToLab F) (fun i => normToLab (N i)) where
  ℓ := cd.ℓ
  cls := cd.cls
  cls_surj := cd.cls_surj
  ψ := fun lam => ddToLab (cd.ψ lam)
  ψ_s := cd.ψ_s
  iso := cd.iso
  iso_morph := cd.iso_morph
  iso_ne := cd.iso_ne
  sep := cd.sep

/-- The release copy of a lab normalization of `ddToLab φ`. -/
abbrev normOfLab {φ : DenisAxSchanuel.DrinfeldData Fq C} (N : DenisAxSchanuel.NormData φ) :
    UnifiedDrinfeldSchanuel.NormData (ddOfLab φ) where
  m := N.m
  m_eq := N.m_eq
  φ' := ddOfLab N.φ'
  P := N.P
  P_morph := N.P_morph
  P_zero := N.P_zero
  D := N.D
  D_morph := N.D_morph
  D_pow := (addCompPow_eq _ _ _).symm.trans N.D_pow
  φnat := ddOfLab N.φnat
  φnat_s := N.φnat_s
  φnat_coeff := N.φnat_coeff

end Shared

/-- Pink's theorem in the release form implies the lab form. -/
theorem hPink (h : UnifiedDrinfeldSchanuel.H_Pink.{w} Fq) : DenisAxSchanuel.H_Pink.{w} Fq := by
  intro K₀ _ _ hfg ψ hs hEnd
  obtain ⟨b, hb⟩ := h K₀ hfg (ddOfLab ψ) hs hEnd
  exact ⟨b, fun g hg hfix => hb g ⟨hg.bij, hg.add, hg.comm⟩ hfix⟩

/-- The Tate conjecture in the release form implies the lab form. -/
theorem hTate (h : UnifiedDrinfeldSchanuel.H_Tate.{w} Fq) : DenisAxSchanuel.H_Tate.{w} Fq := by
  intro K₀ _ _ hfg φ ψ hφ hψ f hf hadd hconst hT hgal
  exact h K₀ hfg (ddOfLab φ) (ddOfLab ψ) hφ hψ f hf hadd hconst hT hgal

/-- A `C_∞`-like field in the sense of the release is one in the sense of the lab. -/
instance (priority := 100) cinfField {K : Type*} [NormedField K] [Algebra (RatFunc Fq) K]
    [h : UnifiedDrinfeldSchanuel.CinfField Fq K] : DenisAxSchanuel.CinfField Fq K :=
  ⟨h.ultrametric, h.complete, h.algClosed, h.norm_theta, h.norm_const⟩

/-! ### Varieties and families (identical definitions) -/

section Varieties

variable {σ : Type*} {C : Type*} [Field C]

theorem isZarClosed_iff (X : Set (σ → C)) :
    WeakZilberPink.IsZarClosed X ↔ DrinfeldWeakZilberPink.IsZarClosed X := Iff.rfl

theorem isIrred_iff (X : Set (σ → C)) :
    WeakZilberPink.IsIrred X ↔ DrinfeldWeakZilberPink.IsIrred X := Iff.rfl

theorem varDim_eq (X : Set (σ → C)) :
    WeakZilberPink.varDim X = DrinfeldWeakZilberPink.varDim X := rfl

theorem isComponentOf_iff (X Y : Set (σ → C)) :
    WeakZilberPink.IsComponentOf X Y ↔ DrinfeldWeakZilberPink.IsComponentOf X Y := Iff.rfl

theorem transl_eq (γ : σ → C) (X : Set (σ → C)) :
    WeakZilberPink.transl γ X = DrinfeldWeakZilberPink.transl γ X := rfl

theorem isAlgSubgroup_iff (H : Set (σ → C)) :
    WeakZilberPink.IsAlgSubgroup H ↔ DrinfeldWeakZilberPink.IsAlgSubgroup H :=
  ⟨fun h => ⟨h.closed, h.zero_mem, h.add_mem, h.neg_mem⟩,
    fun h => ⟨h.closed, h.zero_mem, h.add_mem, h.neg_mem⟩⟩

theorem isConnAlgSubgroup_iff (H : Set (σ → C)) :
    WeakZilberPink.IsConnAlgSubgroup H ↔ DrinfeldWeakZilberPink.IsConnAlgSubgroup H := by
  unfold WeakZilberPink.IsConnAlgSubgroup DrinfeldWeakZilberPink.IsConnAlgSubgroup
  rw [isAlgSubgroup_iff]

theorem ofBase_eq {Kb : Type*} [Field Kb] [Algebra Kb C] (x : σ → Kb) :
    WeakZilberPink.ofBase (C := C) x = DrinfeldWeakZilberPink.ofBase x := rfl

end Varieties

section Families

variable {Kb : Type*} [Field Kb] {ι : Type*} {m : ℕ} {C : Type*} [Field C] [Algebra Kb C]

theorem fibre_eq (I : Ideal (MvPolynomial (ι ⊕ Fin m) Kb)) (c : Fin m → C) :
    WeakZilberPink.fibre I c = DrinfeldWeakZilberPink.fibre I c := rfl

/-- The lab copy of a release constructible set. -/
def constrToLab {K₀ : Type*} [Field K₀] {σ : Type*} (W : DrinfeldWeakZilberPink.Constr K₀ σ) :
    WeakZilberPink.Constr K₀ σ :=
  ⟨W.k, W.I, W.g⟩

theorem constr_pts_eq {K₀ : Type*} [Field K₀] {σ : Type*} (W : DrinfeldWeakZilberPink.Constr K₀ σ)
    (C : Type*) [Field C] [Algebra K₀ C] : (constrToLab W).pts C = W.pts C := rfl

theorem fibreSet_eq (S : Set ((ι ⊕ Fin m) → C)) (c : Fin m → C) :
    WeakZilberPink.fibreSet S c = DrinfeldWeakZilberPink.fibreSet S c := rfl

end Families

/-! ### Products of Drinfeld modules -/

end DrinfeldWeakZilberPink.Bridge

namespace DrinfeldWeakZilberPink

open Bridge

variable {Fq : Type*} [Field Fq] [Fintype Fq]

namespace ProdModule

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]

/-- The lab copy of a release product. -/
abbrev toLab (G : ProdModule Fq Kb) : WeakZilberPink.ProdModule Fq Kb where
  n := G.n
  φ := fun i => ddToLab (G.φ i)
  s_eq := G.s_eq
  N := fun i => normToLab (G.N i)
  cd := classToLab G.cd

/-- The release copy of a lab product. -/
abbrev ofLab (G : WeakZilberPink.ProdModule Fq Kb) : ProdModule Fq Kb where
  n := G.n
  φ := fun i => ddOfLab (G.φ i)
  s_eq := G.s_eq
  N := fun i => normOfLab (G.N i)
  cd :=
    { ℓ := G.cd.ℓ
      cls := G.cd.cls
      cls_surj := G.cd.cls_surj
      ψ := fun lam => ddOfLab (G.cd.ψ lam)
      ψ_s := G.cd.ψ_s
      iso := G.cd.iso
      iso_morph := G.cd.iso_morph
      iso_ne := G.cd.iso_ne
      sep := G.cd.sep }

theorem toLab_ofLab (G : WeakZilberPink.ProdModule Fq Kb) : (ofLab G).toLab = G := rfl

/-- An existence statement about lab products gives one about release products. -/
theorem exists_toLab {P : WeakZilberPink.ProdModule Fq Kb → Prop}
    (h : ∃ G, P G) : ∃ G : ProdModule Fq Kb, P G.toLab :=
  let ⟨G, hG⟩ := h
  ⟨ofLab G, hG⟩

variable (G : ProdModule Fq Kb)

/-- The lab copy of a release relation system. -/
abbrev RelSys.toLab {G : ProdModule Fq Kb} (R : G.RelSys) : G.toLab.RelSys := ⟨R.R⟩

/-- The release copy of a lab relation system of `G.toLab`. -/
abbrev RelSys.ofLab {G : ProdModule Fq Kb} (R : G.toLab.RelSys) : G.RelSys := ⟨R.R⟩

@[simp] theorem RelSys.toLab_ofLab {G : ProdModule Fq Kb} (R : G.toLab.RelSys) :
    (RelSys.ofLab R).toLab = R := rfl

@[simp] theorem RelSys.ofLab_toLab {G : ProdModule Fq Kb} (R : G.RelSys) :
    RelSys.ofLab R.toLab = R := rfl

theorem n_toLab : G.toLab.n = G.n := rfl

theorem m_toLab (i : Fin G.n) : G.toLab.m i = G.m i := rfl

theorem β_toLab (i : Fin G.n) : G.toLab.β i = G.β i := rfl

theorem cls_toLab : G.toLab.cd.cls = G.cd.cls := rfl

theorem ℓ_toLab : G.toLab.cd.ℓ = G.cd.ℓ := rfl

theorem E_toLab (lam : Fin G.cd.ℓ) : G.toLab.E lam = G.E lam := rfl

theorem r_toLab (i : Fin G.n) : (G.toLab.φ i).r = (G.φ i).r := rfl

theorem isMorphG_iff {C : Type*} [Field C] [Algebra (RatFunc Fq) C]
    (φ ψ : UnifiedDrinfeldSchanuel.DrinfeldData Fq C) (b : ℕ → C) :
    DenisAxSchanuel.IsMorphG (ddToLab φ) (ddToLab ψ) b ↔ UnifiedDrinfeldSchanuel.IsMorphG φ ψ b :=
  Iff.rfl

theorem nu_toLab {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) :
    G.toLab.nu x = G.nu x := rfl

theorem subspace_toLab (R : G.RelSys) (A : Type*) [CommRing A] [Algebra Kb A] :
    R.toLab.subspace A = R.subspace A := rfl

theorem dim_toLab (R : G.RelSys) : R.toLab.dim = R.dim := rfl

theorem sat_toLab (R : G.RelSys) {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) :
    R.toLab.Sat x ↔ R.Sat x := Iff.rfl

theorem lieAll_toLab : (RelSys.lieAll : G.RelSys).toLab = WeakZilberPink.ProdModule.RelSys.lieAll :=
  rfl

theorem interL_toLab (R R' : G.RelSys) : R.toLab.interL R'.toLab = (R.interL R').toLab := rfl

theorem sumL_toLab (R R' : G.RelSys) : R.toLab.sumL R'.toLab = (R.sumL R').toLab := rfl

theorem relSysPred_toLab {A : Type*} [CommRing A] [Algebra Kb A] (P : A → Prop)
    (x : Fin G.n → A) : G.toLab.relSysPred P x = (G.relSysPred P x).toLab := rfl

theorem relSysOf_toLab {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) :
    G.toLab.relSysOf x = (G.relSysOf x).toLab := rfl

theorem relSysSet_toLab {C : Type*} [Field C] [Algebra Kb C] (Z : Set (Fin G.n → C))
    (a : Fin G.n → C) : G.toLab.relSysSet Z a = (G.relSysSet Z a).toLab := rfl

/-! #### The exponential -/

section Formal

variable (C : Type*) [Field C] [Algebra Kb C]

theorem expCoeffC_toLab (i : Fin G.n) : G.toLab.expCoeffC C i = G.expCoeffC C i := by
  funext j
  show algebraMap Kb C ((ddToLab (G.φ i)).expCoeff j) = _
  rw [expCoeff_eq]
  rfl

theorem expSeries_toLab (i : Fin G.n) : G.toLab.expSeries C i = G.expSeries C i := by
  show DenisAxSchanuel.addX _ (G.toLab.expCoeffC C i) i = _
  rw [expCoeffC_toLab]
  rfl

theorem expSubst_toLab {σ : Type*} (i : Fin G.n) (f : MvPowerSeries σ C) :
    G.toLab.expSubst C i f = G.expSubst C i f := by
  show DenisAxSchanuel.addSubst _ (G.toLab.expCoeffC C i) f = _
  rw [expCoeffC_toLab]
  rfl

theorem xS_toLab (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : G.toLab.xS C 𝔭 = G.xS C 𝔭 := rfl

theorem eS_toLab (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) : G.toLab.eS C 𝔭 = G.eS C 𝔭 := by
  funext i
  show Ideal.Quotient.mk 𝔭 (G.toLab.expSeries C i) = _
  rw [expSeries_toLab]
  rfl

theorem graphL_toLab (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) :
    G.toLab.graphL C 𝔭 = G.graphL C 𝔭 := by
  unfold WeakZilberPink.ProdModule.graphL ProdModule.graphL
  rw [eS_toLab]
  rfl

theorem shiftedPt_toLab {m : ℕ} (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (a b : Fin G.n → C)
    (c : Fin m → C) : G.toLab.shiftedPt C 𝔭 a b c = G.shiftedPt C 𝔭 a b c := by
  unfold WeakZilberPink.ProdModule.shiftedPt ProdModule.shiftedPt
  rw [eS_toLab]
  rfl

theorem locusTrdeg_toLab (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) :
    G.toLab.locusTrdeg C 𝔭 = G.locusTrdeg C 𝔭 := by
  unfold WeakZilberPink.ProdModule.locusTrdeg ProdModule.locusTrdeg
  rw [eS_toLab]
  rfl

theorem germIdeal_toLab (H : Set (Fin G.n → C)) : G.toLab.germIdeal C H = G.germIdeal C H := by
  unfold WeakZilberPink.ProdModule.germIdeal ProdModule.germIdeal
  have : G.toLab.expSeries C = G.expSeries C := funext (expSeries_toLab G C)
  rw [this]

end Formal

/-! #### Special subgroups -/

section Special

variable (C : Type*) [Field C] [Algebra Kb C]

theorem lieSet_toLab (R : G.RelSys) : R.toLab.lieSet C = R.lieSet C := rfl

theorem specialIdeal_toLab (R : G.RelSys) : R.toLab.specialIdeal C = R.specialIdeal C := by
  unfold WeakZilberPink.ProdModule.RelSys.specialIdeal ProdModule.RelSys.specialIdeal
  simp only [eS_toLab]
  rfl

theorem specialSet_toLab (R : G.RelSys) : R.toLab.specialSet C = R.specialSet C := by
  unfold WeakZilberPink.ProdModule.RelSys.specialSet ProdModule.RelSys.specialSet
  rw [specialIdeal_toLab]

theorem isSpecial_toLab (H : Set (Fin G.n → C)) : G.toLab.IsSpecial C H ↔ G.IsSpecial C H := by
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨RelSys.ofLab R, specialSet_toLab G C (RelSys.ofLab R)⟩
  · rintro ⟨R, rfl⟩
    exact ⟨R.toLab, (specialSet_toLab G C R).symm⟩

theorem isWeaklySpecial_toLab (X : Set (Fin G.n → C)) :
    G.toLab.IsWeaklySpecial C X ↔ G.IsWeaklySpecial C X := by
  constructor
  · rintro ⟨γ, R, rfl⟩
    exact ⟨γ, RelSys.ofLab R, by rw [← specialSet_toLab]; rfl⟩
  · rintro ⟨γ, R, rfl⟩
    exact ⟨γ, R.toLab, by rw [specialSet_toLab]; rfl⟩

theorem isClosureOf_toLab (R : G.RelSys) (X : Set (Fin G.n → C)) :
    R.toLab.IsClosureOf C X ↔ R.IsClosureOf C X := by
  unfold WeakZilberPink.ProdModule.RelSys.IsClosureOf ProdModule.RelSys.IsClosureOf
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa only [specialSet_toLab, transl_eq] using h1, fun R' h => ?_⟩
    have := h2 R'.toLab (by simpa only [specialSet_toLab, transl_eq] using h)
    simpa only [specialSet_toLab] using this
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa only [specialSet_toLab, transl_eq] using h1, fun R' h => ?_⟩
    have := h2 (RelSys.ofLab R') (by
      simpa only [← specialSet_toLab, RelSys.toLab_ofLab, transl_eq] using h)
    simpa only [← specialSet_toLab, RelSys.toLab_ofLab] using this

theorem closureDim_toLab (X : Set (Fin G.n → C)) : G.toLab.closureDim C X = G.closureDim C X := by
  unfold WeakZilberPink.ProdModule.closureDim ProdModule.closureDim
  congr 1
  ext d
  constructor
  · rintro ⟨R, hR, h⟩
    exact ⟨RelSys.ofLab R, hR, by
      simpa only [← specialSet_toLab, RelSys.toLab_ofLab, transl_eq] using h⟩
  · rintro ⟨R, hR, h⟩
    exact ⟨R.toLab, hR, by simpa only [specialSet_toLab, transl_eq] using h⟩

theorem isWeaklyOptimal_toLab (W V : Set (Fin G.n → C)) :
    G.toLab.IsWeaklyOptimal C W V ↔ G.IsWeaklyOptimal C W V := by
  unfold WeakZilberPink.ProdModule.IsWeaklyOptimal ProdModule.IsWeaklyOptimal
  simp only [closureDim_toLab, isIrred_iff, varDim_eq]

end Special

/-! #### The action of `A = 𝔽_q[T]` -/

theorem phiAG_toLab {K : Type*} [Field K] [Algebra (RatFunc Fq) K]
    (φ : UnifiedDrinfeldSchanuel.DrinfeldData Fq K) (a : Polynomial Fq) :
    WeakZilberPink.phiAG (ddToLab φ) a = DrinfeldWeakZilberPink.phiAG φ a := by
  funext j
  unfold WeakZilberPink.phiAG DrinfeldWeakZilberPink.phiAG
  simp only [addCompPow_eq]
  rfl

theorem phi_toLab (C : Type*) [Field C] [Algebra Kb C] (a : Polynomial Fq) (y : Fin G.n → C) :
    G.toLab.Phi C a y = G.Phi C a y := by
  funext i
  show UnifiedDrinfeldSchanuel.evalAdd _ (WeakZilberPink.phiAG (ddToLab (G.φ i)) a) (y i) = _
  rw [phiAG_toLab]
  rfl

theorem isSubModule_toLab (C : Type*) [Field C] [Algebra Kb C] (B : Set (Fin G.n → C)) :
    G.toLab.IsSubModule C B ↔ G.IsSubModule C B := by
  unfold WeakZilberPink.ProdModule.IsSubModule ProdModule.IsSubModule
  simp only [phi_toLab, isConnAlgSubgroup_iff]

/-! #### Analytic objects -/

section Analytic

variable (K : Type*) [NormedField K] [Algebra Kb K]

theorem expPt_toLab (u : Fin G.n → K) : G.toLab.expPt K u = G.expPt K u := by
  funext i
  show DenisAxSchanuel.addConst _ (G.toLab.expCoeffC K i) (u i) = _
  rw [expCoeffC_toLab]
  rfl

theorem graphSer_toLab : G.toLab.graphSer K = G.graphSer K := by
  unfold WeakZilberPink.ProdModule.graphSer ProdModule.graphSer
  rw [show G.toLab.expSeries K = G.expSeries K from funext (expSeries_toLab G K)]

theorem graphEval_toLab (P : MvPolynomial (Fin G.n ⊕ Fin G.n) K) :
    G.toLab.graphEval K P = G.graphEval K P := by
  unfold WeakZilberPink.ProdModule.graphEval ProdModule.graphEval
  rw [graphSer_toLab]

variable {K}

theorem onPrime_iff [IsUltrametricDist K] {n : ℕ} {ρ : Fin n → ℝ}
    (𝔓 : Ideal (UnifiedDrinfeldSchanuel.polydiscRing K ρ)) (F : MvPowerSeries (Fin n) K) :
    WeakZilberPink.OnPrime 𝔓 F ↔ DrinfeldWeakZilberPink.OnPrime 𝔓 F := Iff.rfl

theorem relSysAnalytic_toLab [IsUltrametricDist K] {ρ : Fin G.n → ℝ}
    (𝔓 : Ideal (UnifiedDrinfeldSchanuel.polydiscRing K ρ)) :
    G.toLab.relSysAnalytic 𝔓 = (G.relSysAnalytic 𝔓).toLab := rfl

end Analytic

end ProdModule

/-! ### Hasse-Schmidt structures -/

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K]

/-- The lab copy of a release Hasse-Schmidt structure. -/
def toLab (D : HSStructure k₀ K σ) : WeakZilberPink.HSStructure k₀ K σ :=
  ⟨D.toRingHom, D.constantCoeff_apply', D.map_algebraMap'⟩

/-- The release copy of a lab Hasse-Schmidt structure. -/
def ofLab (D : WeakZilberPink.HSStructure k₀ K σ) : HSStructure k₀ K σ :=
  ⟨D.toRingHom, D.constantCoeff_apply', D.map_algebraMap'⟩

theorem toLab_apply (D : HSStructure k₀ K σ) (f : K) : D.toLab f = D f := rfl

theorem ofLab_apply (D : WeakZilberPink.HSStructure k₀ K σ) (f : K) : ofLab D f = D f := rfl

@[simp] theorem toLab_ofLab (D : WeakZilberPink.HSStructure k₀ K σ) : (ofLab D).toLab = D := rfl

theorem constField_toLab (D : HSStructure k₀ K σ) : D.toLab.constField = D.constField := rfl

theorem delta_toLab [DecidableEq σ] (D : HSStructure k₀ K σ) (k : σ) (f : K) :
    D.toLab.delta k f = D.delta k f := rfl

theorem jacRank_toLab [DecidableEq σ] [Fintype σ] (D : HSStructure k₀ K σ) {ι : Type*}
    [Fintype ι] (x : ι → K) : D.toLab.jacRank x = D.jacRank x := rfl

theorem isExpPair_toLab (D : HSStructure k₀ K σ) (Q : ℕ) (c : ℕ → K) (x z : K) :
    D.toLab.IsExpPair Q c x z ↔ D.IsExpPair Q c x z := Iff.rfl

end HSStructure

namespace ProdModule

variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

theorem isExpPair_toLab {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x z : Fin G.n → K) : G.toLab.IsExpPair H.toLab x z ↔ G.IsExpPair H x z := by
  unfold WeakZilberPink.ProdModule.IsExpPair ProdModule.IsExpPair
  simp only [expCoeffC_toLab]
  rfl

theorem relSysModConst_toLab {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x : Fin G.n → K) : G.toLab.relSysModConst H.toLab x = (G.relSysModConst H x).toLab := rfl

theorem honestRelSys_toLab {ι : Type*} (U : Ultrafilter ι) (C : ι → Type*) [∀ N, Field (C N)]
    [∀ N, Algebra Kb (C N)] (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) :
    G.toLab.honestRelSys U C 𝔭 = (G.honestRelSys U C 𝔭).toLab := rfl

end ProdModule

/-! ### Special characteristic -/

theorem isSubModSpecialChar_iff {K : Type*} [Field K] [Algebra Fq K] {N : ℕ} (H : Set (Fin N → K)) :
    WeakZilberPink.IsSubModSpecialChar (Fq := Fq) H ↔ IsSubModSpecialChar (Fq := Fq) H := by
  unfold WeakZilberPink.IsSubModSpecialChar IsSubModSpecialChar
  rw [Bridge.isConnAlgSubgroup_iff]

theorem hyperbolaSq_eq (K : Type*) [Field K] :
    WeakZilberPink.hyperbolaSq K = hyperbolaSq K := rfl

end DrinfeldWeakZilberPink

namespace DrinfeldWeakZilberPink.ProdModule

variable {Fq : Type*} [Field Fq] [Fintype Fq] {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb]
  (G : ProdModule Fq Kb)

theorem exists_relSys_toLab (P : G.toLab.RelSys → Prop) :
    (∃ R, P R) ↔ ∃ R : G.RelSys, P R.toLab :=
  ⟨fun ⟨R, h⟩ => ⟨RelSys.ofLab R, h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩

theorem forall_relSys_toLab (P : G.toLab.RelSys → Prop) :
    (∀ R, P R) ↔ ∀ R : G.RelSys, P R.toLab :=
  ⟨fun h R => h R.toLab, fun h R => h (RelSys.ofLab R)⟩

theorem toLab_injective : Function.Injective (RelSys.toLab : G.RelSys → G.toLab.RelSys) :=
  fun _ _ h => congrArg RelSys.ofLab h

theorem biUnion_toLab {α : Type*} (Sig : Set G.toLab.RelSys) (g : G.toLab.RelSys → Set α) :
    ⋃ R ∈ Sig, g R = ⋃ R ∈ (RelSys.toLab ⁻¹' Sig : Set G.RelSys), g R.toLab := by
  ext v
  simp only [Set.mem_iUnion, Set.mem_preimage]
  exact ⟨fun ⟨R, hR, h⟩ => ⟨RelSys.ofLab R, hR, h⟩, fun ⟨_, hR, h⟩ => ⟨_, hR, h⟩⟩

end DrinfeldWeakZilberPink.ProdModule

/-! ### The transfer tactic -/

/-- Rewrites every lab definition at transported data into the release definition. -/
macro "wzp_bridge" : tactic => `(tactic| simp only [
  DrinfeldWeakZilberPink.Bridge.isZarClosed_iff, DrinfeldWeakZilberPink.Bridge.isIrred_iff,
  DrinfeldWeakZilberPink.Bridge.varDim_eq, DrinfeldWeakZilberPink.Bridge.isComponentOf_iff,
  DrinfeldWeakZilberPink.Bridge.transl_eq, DrinfeldWeakZilberPink.Bridge.isAlgSubgroup_iff,
  DrinfeldWeakZilberPink.Bridge.isConnAlgSubgroup_iff, DrinfeldWeakZilberPink.Bridge.ofBase_eq,
  DrinfeldWeakZilberPink.Bridge.fibre_eq, DrinfeldWeakZilberPink.Bridge.constr_pts_eq,
  DrinfeldWeakZilberPink.Bridge.fibreSet_eq,
  DrinfeldWeakZilberPink.ProdModule.exists_relSys_toLab,
  DrinfeldWeakZilberPink.ProdModule.forall_relSys_toLab, DrinfeldWeakZilberPink.Bridge.expCoeff_eq,
  DrinfeldWeakZilberPink.ProdModule.n_toLab, DrinfeldWeakZilberPink.ProdModule.m_toLab,
  DrinfeldWeakZilberPink.ProdModule.r_toLab, DrinfeldWeakZilberPink.ProdModule.cls_toLab,
  DrinfeldWeakZilberPink.ProdModule.isMorphG_iff,
  DrinfeldWeakZilberPink.ProdModule.subspace_toLab, DrinfeldWeakZilberPink.ProdModule.dim_toLab,
  DrinfeldWeakZilberPink.ProdModule.sat_toLab, DrinfeldWeakZilberPink.ProdModule.interL_toLab,
  DrinfeldWeakZilberPink.ProdModule.sumL_toLab, DrinfeldWeakZilberPink.ProdModule.relSysOf_toLab,
  DrinfeldWeakZilberPink.ProdModule.relSysSet_toLab,
  DrinfeldWeakZilberPink.ProdModule.expSubst_toLab, DrinfeldWeakZilberPink.ProdModule.xS_toLab,
  DrinfeldWeakZilberPink.ProdModule.eS_toLab, DrinfeldWeakZilberPink.ProdModule.graphL_toLab,
  DrinfeldWeakZilberPink.ProdModule.shiftedPt_toLab,
  DrinfeldWeakZilberPink.ProdModule.locusTrdeg_toLab,
  DrinfeldWeakZilberPink.ProdModule.germIdeal_toLab,
  DrinfeldWeakZilberPink.ProdModule.lieSet_toLab,
  DrinfeldWeakZilberPink.ProdModule.specialIdeal_toLab,
  DrinfeldWeakZilberPink.ProdModule.specialSet_toLab,
  DrinfeldWeakZilberPink.ProdModule.isSpecial_toLab,
  DrinfeldWeakZilberPink.ProdModule.isWeaklySpecial_toLab,
  DrinfeldWeakZilberPink.ProdModule.isClosureOf_toLab,
  DrinfeldWeakZilberPink.ProdModule.isWeaklyOptimal_toLab,
  DrinfeldWeakZilberPink.ProdModule.phi_toLab, DrinfeldWeakZilberPink.ProdModule.isSubModule_toLab,
  DrinfeldWeakZilberPink.ProdModule.expPt_toLab, DrinfeldWeakZilberPink.ProdModule.graphEval_toLab,
  DrinfeldWeakZilberPink.ProdModule.expSeries_toLab,
  DrinfeldWeakZilberPink.ProdModule.onPrime_iff,
  DrinfeldWeakZilberPink.ProdModule.relSysAnalytic_toLab,
  DrinfeldWeakZilberPink.HSStructure.toLab_apply,
  DrinfeldWeakZilberPink.HSStructure.constField_toLab,
  DrinfeldWeakZilberPink.HSStructure.delta_toLab, DrinfeldWeakZilberPink.HSStructure.jacRank_toLab,
  DrinfeldWeakZilberPink.ProdModule.isExpPair_toLab,
  DrinfeldWeakZilberPink.ProdModule.relSysModConst_toLab,
  DrinfeldWeakZilberPink.ProdModule.honestRelSys_toLab,
  DrinfeldWeakZilberPink.ProdModule.expCoeffC_toLab, DrinfeldWeakZilberPink.ProdModule.β_toLab,
  DrinfeldWeakZilberPink.isSubModSpecialChar_iff, DrinfeldWeakZilberPink.hyperbolaSq_eq] at *)

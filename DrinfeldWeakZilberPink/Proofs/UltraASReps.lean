module

public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Proofs.UltraASAux
public import DrinfeldWeakZilberPink.Unified.Drinfeld.PhaseCMain

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task A4: frozen `thm:HSAS` for tuples of representatives

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, end of the subsection
"Ax-Schanuel for Hasse-Schmidt fields": for a tuple of representatives `ψ_{λ_j}` the normalization
data can be taken trivial (`m_i = 1`, `β_i = 1`), and the relation systems are the `E_λ`-linear
relations among the arguments attached to the same class.

* `trivNormData`: normalization data with `m = 1`, `φ' = φ^♮ = ψ`, `P = id`, `D = ψ_T`, for a
  module with separable endomorphism field (`classData_endField_sep_rel` for the
  representatives).
* `repModule G lam`: the product of the `ψ_{lam j}` padded by one copy of each `ψ_l`, with
  trivial normalization data and identity isogenies.
* `HSAS_reps`: the frozen `HSAS` applied to `repModule` (padding arguments `0`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (Fq Kb) in
/-- The frozen statement of `thm:HSAS` (`WeakZilberPink.HSAS hP hT`), task A3. -/
def HSASProp : Prop :=
  ∀ (G : ProdModule Fq Kb) {K : Type u} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x z : Fin G.n → K), G.IsExpPair H x z →
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = H.jacRank x + (G.relSysModConst H x).dim ∧
      AlgebraicIndependent H.constField (fun j : s => Sum.elim x z j.1)

/-! ### Relations modulo the constants, for tuples of representatives -/

/-- For a tuple `u` attached to the representatives `ψ_{lam j}`, the `E_l`-linear relations among
the `u_j` of class `l` modulo the constant field: `c` with `∑_j c_j u_j ∈ K^D`. -/
def relModConst (G : ProdModule Fq Kb) {K : Type*} [Field K] [Algebra Kb K] {h : ℕ}
    (H : HSField Kb K h) {J : Type} [Fintype J] (lam : J → Fin G.cd.ℓ) (u : J → K)
    (l : Fin G.cd.ℓ) : Submodule (G.E l) ({j : J // lam j = l} → G.E l) where
  carrier := {c | ∑ j, algebraMap Kb K (c j : Kb) * u j.1 ∈ H.constField}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Pi.add_apply, IntermediateField.coe_add, map_add, add_mul,
      Finset.sum_add_distrib] at *
    exact add_mem ha hb
  zero_mem' := by simp
  smul_mem' r a ha := by
    simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul,
      map_mul, mul_assoc] at *
    rw [← Finset.mul_sum]
    exact mul_mem (H.algebraMap_mem_constField _) ha

/-! ### Trivial normalization data and the padded product of representatives -/

/-- Normalization data with `m = 1` for a module with separable endomorphism field. -/
def trivNormData (ψ : DrinfeldData Fq Kb) (hs : ψ.s = 1)
    (hm : 1 = Field.finInsepDegree (RatFunc Fq) (endField ψ)) : NormData ψ where
  m := 1
  m_eq := hm
  φ' := ψ
  P := addIdG
  P_morph := (isMorphG_id ψ hs).1
  P_zero := by simp [addIdG]
  D := ψ.phiCoeffsG
  D_morph := isMorphG_phiCoeffsG ψ hs
  D_pow := by
    show addCompG (Fintype.card Fq) ψ.phiCoeffsG addIdG = _
    exact addCompG_addIdG_right (Fq := Fq) _
  φnat := ψ
  φnat_s := hs
  φnat_coeff j := (pow_one _).symm

/-- The representatives have separable endomorphism fields. -/
theorem one_eq_finInsepDegree_rep (G : ProdModule Fq Kb) (l : Fin G.cd.ℓ) :
    1 = Field.finInsepDegree (RatFunc Fq) (endField (G.cd.ψ l)) := by
  have := classData_endField_sep_rel G.cd l
  exact (Algebra.IsSeparable.finInsepDegree_eq (F := RatFunc Fq)
    (E := endField (G.cd.ψ l))).symm

section Reps

variable (G : ProdModule Fq Kb) {J : Type} [Fintype J] (lam : J → Fin G.cd.ℓ)

variable (J) in
/-- Indices of the padded product: `J ⊕ Fin ℓ`. -/
def repEquiv : Fin (Fintype.card (J ⊕ Fin G.cd.ℓ)) ≃ J ⊕ Fin G.cd.ℓ :=
  (Fintype.equivFin _).symm

/-- The class of an index of the padded product. -/
def repCls (i : Fin (Fintype.card (J ⊕ Fin G.cd.ℓ))) : Fin G.cd.ℓ :=
  Sum.elim lam id (repEquiv G J i)

/-- The product of the `ψ_{lam j}` padded by one copy of each `ψ_l`, with trivial normalization
data and identity isogenies. -/
def repModule : ProdModule Fq Kb where
  n := Fintype.card (J ⊕ Fin G.cd.ℓ)
  φ i := G.cd.ψ (repCls G lam i)
  s_eq i := G.cd.ψ_s _
  N i := trivNormData _ (G.cd.ψ_s _) (one_eq_finInsepDegree_rep G _)
  cd :=
    { ℓ := G.cd.ℓ
      cls := repCls G lam
      cls_surj := fun l => ⟨(repEquiv G J).symm (Sum.inr l), by simp [repCls]⟩
      ψ := G.cd.ψ
      ψ_s := G.cd.ψ_s
      iso := fun _ => addIdG
      iso_morph := fun i => (isMorphG_id (G.cd.ψ (repCls G lam i)) (G.cd.ψ_s _)).1
      iso_ne := fun i => (isMorphG_id (G.cd.ψ (repCls G lam i)) (G.cd.ψ_s _)).2
      sep := G.cd.sep }

theorem repModule_nu {A : Type*} [CommRing A] [Algebra Kb A]
    (x : Fin (repModule G lam).n → A) : (repModule G lam).nu x = x := by
  funext i
  simp [ProdModule.nu, ProdModule.m, ProdModule.β, repModule, trivNormData, addIdG]

theorem repCls_symm_inl (j : J) : repCls G lam ((repEquiv G J).symm (Sum.inl j)) = lam j := by
  simp [repCls]

theorem repCls_symm_inr (l : Fin G.cd.ℓ) :
    repCls G lam ((repEquiv G J).symm (Sum.inr l)) = l := by
  simp [repCls]

/-- The index of `j` in the class `l = lam j` of the padded product. -/
def repIdxInl (l : Fin G.cd.ℓ) (j : {j : J // lam j = l}) : (repModule G lam).Idx l :=
  ⟨(repEquiv G J).symm (Sum.inl j.1), (repCls_symm_inl G lam j.1).trans j.2⟩

/-- The padding index of the class `l`. -/
def repIdxPad (l : Fin G.cd.ℓ) : (repModule G lam).Idx l :=
  ⟨(repEquiv G J).symm (Sum.inr l), repCls_symm_inr G lam l⟩

theorem repIdx_cases (l : Fin G.cd.ℓ) (i : (repModule G lam).Idx l) :
    (∃ j, i = repIdxInl G lam l j) ∨ i = repIdxPad G lam l := by
  obtain ⟨i, hi⟩ := i
  have hi' : Sum.elim lam id (repEquiv G J i) = l := hi
  rcases hw : repEquiv G J i with j | m
  · rw [hw] at hi'
    refine Or.inl ⟨⟨j, hi'⟩, Subtype.ext ?_⟩
    show i = (repEquiv G J).symm (Sum.inl j)
    rw [← hw]
    exact ((repEquiv G J).symm_apply_apply (i : Fin (Fintype.card (J ⊕ Fin G.cd.ℓ)))).symm
  · rw [hw] at hi'
    refine Or.inr (Subtype.ext ?_)
    show i = (repEquiv G J).symm (Sum.inr l)
    have hm : m = l := hi'
    rw [← hm, ← hw]
    exact ((repEquiv G J).symm_apply_apply (i : Fin (Fintype.card (J ⊕ Fin G.cd.ℓ)))).symm

theorem repIdxInl_injective (l : Fin G.cd.ℓ) : Function.Injective (repIdxInl G lam l) := by
  intro j j' h
  have := congrArg Subtype.val h
  have h2 := Sum.inl.inj ((repEquiv G J).symm.injective this)
  exact Subtype.ext h2

theorem repIdxInl_ne_pad (l : Fin G.cd.ℓ) (j : {j : J // lam j = l}) :
    repIdxInl G lam l j ≠ repIdxPad G lam l := by
  intro h
  have := congrArg Subtype.val h
  exact Sum.inl_ne_inr ((repEquiv G J).symm.injective this)

end Reps

/-- **Frozen `thm:HSAS` for a tuple of representatives** (manuscript, end of the subsection
"Ax-Schanuel for Hasse-Schmidt fields": "for such a tuple the normalization data can be taken
trivial, with all `m_i = 1` and `β_i = 1`, and the relation systems are the `E_λ`-linear relations
among the arguments attached to the same class"). Route: apply `hHSAS` to the product module
`G'` of the `ψ_{lam j}` padded by one copy of each `ψ_l` (argument `0`), so that the class map is
surjective; trivial `NormData` (`m = 1`, needs `finInsepDegree (endField ψ_l) = 1`, i.e.
`E_{ψ_l}/k` separable, as `ψ_l` is isogenous to some `φ_i^♮`), `ClassData` with the same
representatives and identity isogenies; then `relSysModConst` of `G'` is `relModConst` plus the
padding unit vectors, and the padding zeros are never in an independent subfamily. -/
theorem HSAS_reps (hHSAS : HSASProp.{u} Fq Kb) (G : ProdModule Fq Kb) {K : Type u} [Field K]
    [Algebra Kb K] {h : ℕ} (H : HSField Kb K h) {J : Type} [Fintype J] (lam : J → Fin G.cd.ℓ)
    (u z : J → K)
    (hexp : ∀ j, H.IsExpPair (G.cd.ψ (lam j)).Q0
      (fun k => algebraMap Kb K ((G.cd.ψ (lam j)).expCoeff k)) (u j) (z j)) :
    ∃ t : Finset (J ⊕ J),
      H.jacRank u + Fintype.card J ≤ t.card + ∑ l, Module.finrank (G.E l) (relModConst G H lam u l) ∧
      AlgebraicIndependent H.constField (fun j : t => Sum.elim u z j.1) := by
  classical
  set G' := repModule G lam with hG'
  set e := repEquiv G J with he
  let x' : Fin G'.n → K := fun i => Sum.elim u 0 (e i)
  let z' : Fin G'.n → K := fun i => Sum.elim z 0 (e i)
  have hx'inl : ∀ j, x' (e.symm (Sum.inl j)) = u j := fun j => by simp [x']
  have hz'inl : ∀ j, z' (e.symm (Sum.inl j)) = z j := fun j => by simp [z']
  have hx'pad : ∀ l, x' (e.symm (Sum.inr l)) = 0 := fun l => by simp [x']
  have hz'pad : ∀ l, z' (e.symm (Sum.inr l)) = 0 := fun l => by simp [z']
  have hQpos : ∀ l, 0 < (G.cd.ψ l).Q0 := fun l => by
    rw [DrinfeldData.Q0, G.cd.ψ_s l, pow_one]; exact Fintype.card_pos
  have hxz : G'.IsExpPair H x' z' := by
    intro i
    show H.IsExpPair (G.cd.ψ (repCls G lam i)).Q0
      (fun k => algebraMap Kb K ((G.cd.ψ (repCls G lam i)).expCoeff k)) (x' i) (z' i)
    obtain ⟨w, rfl⟩ := e.symm.surjective i
    rcases w with j | l
    · rw [repCls_symm_inl, hx'inl, hz'inl]
      exact hexp j
    · rw [hx'pad, hz'pad]
      unfold HSStructure.IsExpPair
      simp only [map_zero, sub_zero, zero_add]
      exact (addSubst_zero (σ := Fin h) _ (hQpos _) _).symm
  obtain ⟨s, hs, hind⟩ := hHSAS G' H x' z' hxz
  -- the Jacobian rank
  have hjac : H.jacRank u ≤ H.jacRank x' := by
    have := Matrix.rank_submatrix_le (Matrix.of fun (i : Fin G'.n) (k : Fin h) => H.delta k (x' i))
      (fun j => e.symm (Sum.inl j)) id
    unfold HSStructure.jacRank
    refine le_of_eq_of_le ?_ this
    congr 1
    ext j k
    show H.delta k (u j) = H.delta k (x' (e.symm (Sum.inl j)))
    rw [hx'inl]
  -- the relation spaces
  have hKb : ∀ c : Kb, algebraMap Kb K c ∈ H.constField := H.algebraMap_mem_constField
  have hform : ∀ (l : Fin G.cd.ℓ) (c : G'.Idx l → G'.E l),
      G'.form K l c (G'.nu x') =
        ∑ j : {j : J // lam j = l}, algebraMap Kb K (c (repIdxInl G lam l j) : Kb) * u j.1 := by
    intro l c
    rw [repModule_nu]
    refine (form_apply G' (show Fin G'.cd.ℓ from l) c x').trans ?_
    symm
    have h1 : ∀ i ∉ Set.range (repIdxInl G lam l),
        algebraMap Kb K (c i : Kb) * x' i.1 = 0 := by
      intro i hi
      rcases repIdx_cases G lam l i with ⟨j, rfl⟩ | rfl
      · exact absurd ⟨j, rfl⟩ hi
      · show _ * x' (e.symm (Sum.inr l)) = 0
        rw [hx'pad, mul_zero]
    have h2 : ∀ j : {j : J // lam j = l}, algebraMap Kb K (c (repIdxInl G lam l j) : Kb) * u j.1 =
        algebraMap Kb K (c (repIdxInl G lam l j) : Kb) * x' (repIdxInl G lam l j).1 := by
      intro j
      show _ = _ * x' (e.symm (Sum.inl j.1))
      rw [hx'inl]
    convert Fintype.sum_of_injective (M := K) (repIdxInl G lam l) (repIdxInl_injective G lam l)
      (fun j => algebraMap Kb K (c (repIdxInl G lam l j) : Kb) * u j.1)
      (fun i => algebraMap Kb K (c i : Kb) * x' i.1) h1 h2 using 2
    congr 1; exact Subsingleton.elim _ _
  have hR : ∀ l : Fin G.cd.ℓ, Module.finrank (G'.E l) ((G'.relSysModConst H x').R l) ≤
      Module.finrank (G'.E l) (relModConst G' H lam u l) + 1 := by
    intro l
    set R' := (G'.relSysModConst H x').R l
    set W := relModConst G' H lam u l
    let ρ : R' →ₗ[G'.E l] W :=
      { toFun := fun c => ⟨fun j => (c : G'.Idx l → G'.E l) (repIdxInl G lam l j), by
          have hc := (G'.mem_relSysModConst_iff H x' l c hKb).1 c.2
          rw [hform] at hc
          exact hc⟩
        map_add' := fun a b => rfl
        map_smul' := fun r a => rfl }
    let π : R' →ₗ[G'.E l] G'.E l :=
      (LinearMap.proj (repIdxPad G lam l)).comp R'.subtype
    let Φ := ρ.prod π
    have hΦ : Function.Injective Φ := by
      intro a b hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      refine Subtype.ext (funext fun i => ?_)
      rcases repIdx_cases G lam l i with ⟨j, rfl⟩ | rfl
      · exact congrFun (congrArg Subtype.val h1) j
      · exact h2
    have := LinearMap.finrank_le_finrank_of_injective hΦ
    rwa [Module.finrank_prod, Module.finrank_self] at this
  -- the subfamily
  let ι' : J ⊕ J → Fin G'.n ⊕ Fin G'.n :=
    Sum.map (fun j => e.symm (Sum.inl j)) (fun j => e.symm (Sum.inl j))
  have hι' : Function.Injective ι' :=
    Sum.map_injective.2 ⟨fun a b h => Sum.inl.inj (e.symm.injective h),
      fun a b h => Sum.inl.inj (e.symm.injective h)⟩
  have hval : ∀ w, Sum.elim x' z' (ι' w) = Sum.elim u z w := by
    rintro (j | j)
    · exact hx'inl j
    · exact hz'inl j
  have hsub : ∀ w ∈ s, w ∈ Set.range ι' := by
    intro w hw
    have hne : Sum.elim x' z' w ≠ 0 := (hind.ne_zero ⟨w, hw⟩)
    rcases w with i | i
    · obtain ⟨v, rfl⟩ := e.symm.surjective i
      rcases v with j | l
      · exact ⟨Sum.inl j, rfl⟩
      · exact absurd (hx'pad l) hne
    · obtain ⟨v, rfl⟩ := e.symm.surjective i
      rcases v with j | l
      · exact ⟨Sum.inr j, rfl⟩
      · exact absurd (hz'pad l) hne
  let t : Finset (J ⊕ J) := s.preimage ι' hι'.injOn
  have htcard : t.card = s.card := by
    refine Finset.card_bij (fun w _ => ι' w) (fun w hw => Finset.mem_preimage.1 hw)
      (fun a _ b _ h => hι' h) (fun w hw => ?_)
    obtain ⟨v, rfl⟩ := hsub w hw
    exact ⟨v, Finset.mem_preimage.2 hw, rfl⟩
  have htind : AlgebraicIndependent H.constField (fun j : t => Sum.elim u z j.1) := by
    have := hind.comp (fun j : t => (⟨ι' j.1, Finset.mem_preimage.1 j.2⟩ : s))
      (fun a b h => Subtype.ext (hι' (congrArg Subtype.val h)))
    convert this using 1
    funext j
    exact (hval j.1).symm
  refine ⟨t, ?_, htind⟩
  have hdc := (G'.relSysModConst H x').dim_add_card
  have hn : G'.n = Fintype.card J + G.cd.ℓ := by
    show Fintype.card (J ⊕ Fin G.cd.ℓ) = _
    rw [Fintype.card_sum, Fintype.card_fin]
  have hcard : (G'.relSysModConst H x').card ≤
      ∑ l : Fin G.cd.ℓ, Module.finrank (G'.E l) (relModConst G' H lam u l) + G.cd.ℓ := by
    show ∑ l : Fin G.cd.ℓ, Module.finrank (G'.E l) ((G'.relSysModConst H x').R l) ≤ _
    calc _ ≤ ∑ l : Fin G.cd.ℓ, (Module.finrank (G'.E l) (relModConst G' H lam u l) + 1) :=
          Finset.sum_le_sum fun l _ => hR l
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  have hsum : ∑ l : Fin G.cd.ℓ, Module.finrank (G'.E l) (relModConst G' H lam u l) =
      ∑ l, Module.finrank (G.E l) (relModConst G H lam u l) := rfl
  rw [← hsum, htcard, hs]
  omega

end

end WeakZilberPink


module

public import DrinfeldWeakZilberPink.Proofs.Intrinsic
public import DrinfeldWeakZilberPink.Proofs.Submodules
public import DrinfeldWeakZilberPink.Proofs.SubmoduleBlocks
public import DrinfeldWeakZilberPink.Proofs.UAS
public import DrinfeldWeakZilberPink.Proofs.UASGeneral
public import DrinfeldWeakZilberPink.Proofs.WeakCIT
public import DrinfeldWeakZilberPink.Proofs.Optimal
public import DrinfeldWeakZilberPink.Proofs.LieSet
public import DrinfeldWeakZilberPink.Proofs.SpecialStructure
public import DrinfeldWeakZilberPink.Proofs.SpecialClosure
public import DrinfeldWeakZilberPink.Proofs.SpecialSubset
public import DrinfeldWeakZilberPink.Proofs.SpecialGeneric
public import DrinfeldWeakZilberPink.Proofs.FormalCriterion
public import DrinfeldWeakZilberPink.Proofs.UltraASWire

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Wiring: frozen Section 3/4/5/6 statements from the `_of` assemblies

No new mathematics. Each `*_proof` below has literally the type of the frozen statement of the same
name in `Statement.lean` (checked in `WeakZilberPink/Check.lean`); the hypotheses of the `_of`
assemblies are discharged by the proved frozen statements

* `lieSet_isConnAlgSubgroup_proof` (`Proofs/LieSet.lean`),
* `special_isConnAlgSubgroup_proof` (`Proofs/SpecialStructure.lean`),
* `special_closure_proof` (`Proofs/SpecialClosure.lean`),
* `specialSet_subset_iff_proof` (`Proofs/SpecialSubset.lean`),
* `specialIdeal_baseChange_proof` (`Proofs/SpecialGeneric.lean`),
* `formal_criterion_proof` (`Proofs/FormalCriterion.lean`).

`UAS`, `UASgeneral`, `weakCIT` and `optimal` are first wired as `X_proof_of_ultraAS`, taking the
frozen `ultraAS` (at the given `Fq`, `Kb`) as the hypothesis `hU : UltraASFrozen Fq Kb`, and then
unconditionally as `X_proof` from `ultraAS_proof` (`Proofs/UltraASWire.lean`, sorry-free).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-! ## Section 3/4: unconditional -/

section Special

variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **`prop:intrinsic`**, the frozen `intrinsic`. -/
theorem intrinsic_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (H : Set (Fin G.n → C))
    (hH : IsConnAlgSubgroup H) (d : ℕ) (hd : varDim H = (d : WithBot ℕ∞)) :
    ((2 * d : ℕ) : Cardinal) ≤ G.locusTrdeg C (G.germIdeal C H) ∧
      (G.locusTrdeg C (G.germIdeal C H) = ((2 * d : ℕ) : Cardinal) ↔ G.IsSpecial C H) :=
  Intrinsic.intrinsic_of G (fun R => (lieSet_isConnAlgSubgroup_proof G R).2)
    (fun R => special_isConnAlgSubgroup_proof G R) hP hT H hH d hd

/-- **`prop:submodules`(a)**, the frozen `submodule_special`. -/
theorem submodule_special_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (a : Polynomial Fq)
    (ha : 0 < a.natDegree) (H : Set (Fin G.n → C)) (hH : IsConnAlgSubgroup H)
    (hinv : ∀ y ∈ H, G.Phi C a y ∈ H) :
    G.IsSubModule C H ∧ G.IsSpecial C H :=
  Submodules.submodule_special_of G (fun R => (lieSet_isConnAlgSubgroup_proof G R).2)
    (fun R => special_isConnAlgSubgroup_proof G R) hP hT a ha H hH hinv

/-- **`prop:submodules`(b)**, the frozen `submodule_iff_blocks`. -/
theorem submodule_iff_blocks_proof (R : G.RelSys) :
    G.IsSubModule C (R.specialSet C) ↔
      ∀ v ∈ R.subspace Kb, ∀ μ : ℕ, (fun i => if G.m i = μ then v i else 0) ∈ R.subspace Kb :=
  SubmoduleBlocks.submodule_iff_blocks_of G R (special_isConnAlgSubgroup_proof G R).1

/-- **`prop:submodules`(c)**, the frozen `special_eq_submodule_iff`. -/
theorem special_eq_submodule_iff_proof (hP : H_Pink.{v} Fq) (hT : H_Tate.{v} Fq) :
    ((∀ H : Set (Fin G.n → Kb), G.IsSpecial Kb H ↔ G.IsSubModule Kb H) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → (G.φ i).r = (G.φ j).r) ∧
      ((∀ i j, G.cd.cls i = G.cd.cls j → G.m i = G.m j) ↔
        ∀ i j, G.cd.cls i = G.cd.cls j → ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b) :=
  Submodules.special_eq_submodule_iff_of G (fun R => (lieSet_isConnAlgSubgroup_proof G R).2)
    (fun R => special_isConnAlgSubgroup_proof G R)
    (fun R => SubmoduleBlocks.submodule_iff_blocks_of G R (special_isConnAlgSubgroup_proof G R).1)
    hP hT

end Special

/-! ## Section 5/6: conditional on the frozen `ultraAS` -/

/-- The frozen statement `WeakZilberPink.ultraAS` (`StatementAux.lean`) at the given `Fq`, `Kb`
and universe `u`, verbatim. -/
def UltraASFrozen.{w, w₁, w₂} (Fq : Type w₁) [Field Fq] [Fintype Fq] (Kb : Type w₂) [Field Kb]
    [Algebra (RatFunc Fq) Kb] : Prop :=
  ∀ (_hP : H_Pink.{w} Fq) (_hT : H_Tate.{w} Fq) (G : ProdModule Fq Kb)
    {ι : Type w} (𝒰 : Ultrafilter ι) (C : ι → Type w) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)]
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) [∀ N, (𝔭 N).IsPrime] (h : ℕ)
    (_hh : ∀ᶠ N in (𝒰 : Filter ι), (h : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N))),
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.honestRelSys 𝒰 C 𝔭).dim ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) G.n (𝔭 N)))).fieldRange
        (fun j : s => Ultraproduct.mk 𝒰 (fun N => LL (C N) G.n (𝔭 N))
          (fun N => G.graphL (C N) (𝔭 N) j.1))

theorem ultraASConcl_of_frozen (hU : UltraASFrozen.{u} Fq Kb) (G : ProdModule Fq Kb)
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) : UAS.UltraASConcl.{u} G :=
  fun 𝒰 C _ _ _ 𝔭 _ h hh => hU hP hT G 𝒰 C 𝔭 h hh

section Uniform

variable (G : ProdModule Fq Kb)

/-- **`thm:UAS`**, the frozen `UAS`, from the frozen `ultraAS`. -/
theorem UAS_proof_of_ultraAS (hU : UltraASFrozen.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) {m : ℕ}
    (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ (RelSys.lieAll : G.RelSys) ∈ 𝓛 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧ (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I c) :=
  UAS.UAS_of G (ultraASConcl_of_frozen hU G hP hT) I

/-- **`thm:UASgeneral`**, the frozen `UASgeneral`, from the frozen `ultraAS`. -/
theorem UASgeneral_proof_of_ultraAS (hU : UltraASFrozen.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq)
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
          (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibreSet (W.pts C) c) :=
  UAS.UASgeneral_of G (ultraASConcl_of_frozen hU G hP hT) W

end Uniform

section WZP

variable (G : ProdModule Fq Kb)

/-- **`thm:weakCIT`**, the frozen `weakCIT`, from the frozen `ultraAS`. -/
theorem weakCIT_proof_of_ultraAS (hU : UltraASFrozen.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) {m : ℕ}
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
                varDim X + (H.dim : WithBot ℕ∞) = varDim V' + ((J.interL H).dim : WithBot ℕ∞) :=
  WeakCIT.weakCIT_of G
    (fun I => UAS.UAS_of G (ultraASConcl_of_frozen hU G hP hT) I)
    (fun _ _ _ _ R R' => specialSet_subset_iff_proof G R R')
    (fun _ _ _ _ X hX => special_closure_proof G X hX)
    (fun _ _ _ _ R => special_isConnAlgSubgroup_proof G R)
    (fun _ _ _ _ R => specialIdeal_baseChange_proof G R)
    IP IU hirr

/-- **`thm:optimal`**, the frozen `optimal`, from the frozen `ultraAS`. -/
theorem optimal_proof_of_ultraAS (hU : UltraASFrozen.{u} Fq Kb) (hP : H_Pink.{u} Fq)
    (hT : H_Tate.{u} Fq) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W (fibre IU p) →
          ∃ R ∈ Sig, R.IsClosureOf C W :=
  Optimal.optimal_of G (ultraASConcl_of_frozen hU G hP hT)
    (fun _ _ _ _ R R' => specialSet_subset_iff_proof G R R')
    (fun _ _ _ _ X hX => special_closure_proof G X hX)
    (fun _ _ _ _ R => specialIdeal_baseChange_proof G R)
    (fun _ _ _ _ R => lieSet_isConnAlgSubgroup_proof G R)
    (fun _ _ _ _ R _ 𝔭 _ x hx => formal_criterion_proof G R 𝔭 x hx)
    IP IU hirr

end WZP

/-! ## Section 5/6: unconditional, from `ultraAS_proof` -/

/-- The frozen `ultraAS` holds (`ultraAS_proof`, `Proofs/UltraASWire.lean`). -/
theorem ultraASFrozen_holds : UltraASFrozen.{u} Fq Kb := by
  intro hP hT G ι 𝒰 C _ _ _ 𝔭 _ h hh
  exact ultraAS_proof hP hT G 𝒰 C 𝔭 h hh

section Full

variable (G : ProdModule Fq Kb)

/-- **`thm:UAS`**, the frozen `UAS`. -/
theorem UAS_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (I : Ideal (MvPolynomial ((Fin G.n ⊕ Fin G.n) ⊕ Fin m) Kb)) :
    ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ (RelSys.lieAll : G.RelSys) ∈ 𝓛 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (c : Fin m → C)
        (a b : Fin G.n → C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (_ : 𝔭.IsPrime) (h : ℕ),
        (h : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n 𝔭) →
        (∀ f ∈ I, MvPolynomial.aeval (G.shiftedPt C 𝔭 a b c) f = 0) →
        ∃ R ∈ 𝓛, R.Sat (G.xS C 𝔭) ∧ (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibre I c) :=
  UAS_proof_of_ultraAS G ultraASFrozen_holds hP hT I

/-- **`thm:UASgeneral`**, the frozen `UASgeneral`. -/
theorem UASgeneral_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq)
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
          (h : WithBot ℕ∞) + (R.dim : WithBot ℕ∞) ≤ varDim (fibreSet (W.pts C) c) :=
  UASgeneral_proof_of_ultraAS G ultraASFrozen_holds hP hT W

/-- **`thm:weakCIT`**, the frozen `weakCIT`. -/
theorem weakCIT_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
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
                varDim X + (H.dim : WithBot ℕ∞) = varDim V' + ((J.interL H).dim : WithBot ℕ∞) :=
  weakCIT_proof_of_ultraAS G ultraASFrozen_holds hP hT IP IU hirr

/-- **`thm:optimal`**, the frozen `optimal`. -/
theorem optimal_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W (fibre IU p) →
          ∃ R ∈ Sig, R.IsClosureOf C W :=
  optimal_proof_of_ultraAS G ultraASFrozen_holds hP hT IP IU hirr

end Full

end

end WeakZilberPink

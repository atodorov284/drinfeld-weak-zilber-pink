module

public import DrinfeldWeakZilberPink.Proofs.UASGeneral
public import DrinfeldWeakZilberPink.Proofs.FormalASVariety
public import DrinfeldWeakZilberPink.Infra.AddSubstBasics
public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Infra.FibreDim
public import DrinfeldWeakZilberPink.Proofs.FormalPoint

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `thm:optimal`, `lem:inherit`, `lem:closuresfinite` (tasks B2, B3)

Goal document: `goals/weak-zilber-pink/STATEMENTS.md` §4, wave 4, tasks B2 and B3. Manuscript:
`~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section `sec:WZP`, Lemmas
`lem:inherit`, `lem:closuresfinite` and Theorem `thm:optimal` (the record
`INV-20261224-wzp-drinfeld-deduction-b37bc86e`, Lemma 6.1, Lemma 6.2, Theorem 6.4).

## Structure

The manuscript proves `thm:optimal` by induction on the dimension of an ambient special subgroup
`H`, for parametric families of irreducible subvarieties lying in cosets of `H`. The families that
occur are the iterated families of components `V ↦ components of V ∩ (w + H_{L₁})` of the given
family. We encode a family as a set of subvarieties for every algebraically closed `C : Type u`
(`VFam`) and use two properties.

* `UASClosure F`: Theorem `thm:UASgeneral` applied to the family `S_{L'} × (V_c - b)` and to the
  germ of `W - w` at a smooth point `w`, together with `lem:formal` and `cor:closure`. There is a
  finite set `𝓛` such that for every member `V`, every irreducible `W ⊆ V` with special closure
  `J_W = H_R` there is `L ∈ 𝓛` with `L_J ⊆ L` and `dim L + dim W ≤ dim J + dim V`.
* `BddFam F`: the members are cut out by polynomials of bounded degree, uniformly in `C`
  (`FibreDim.CutOutDeg`). This replaces "parametric family after stratification": it holds for
  the given family `fibre IU p` (`bddFam_base`), it passes to families of components of
  intersections with special cosets (`bddFam_restrict`, from the degree bound for components
  `FibreDim.component_cutOutDeg_fin` and `specialIdeal_baseChange`), and it implies `UASClosure`
  (`uasClosure_of_bddFam`, through `UAS.UAS_of` for the universal family of varieties cut out in
  degree `≤ δ`, as in `Proofs/UASGeneral.lean`).

The induction itself (`main_induction`) and the deduction of the frozen statement
(`optimal_of`) use only `UASClosure` for all iterated families and the Section 3 inputs
`specialSet_subset_iff` and `special_closure` (explicit hypotheses `SubsetIffHyp`, `ClosureHyp`
while task S4/S5 is open).

## Status

Everything is proved. The formal point `exists_formal_point` of an irreducible `W` at a smooth
point (`S = 𝒪̂_{W,w}` written as `C⟦X⟧ ⧸ 𝔭` in logarithmic coordinates, of dimension `dim W`, with
`g ↦ g(w + e_G(x))` having kernel `I(W)`) is `FormalPoint.exists_formal_point` from
`Proofs/FormalPoint.lean`. `exists_germ` derives from it, with
`lem:formal`, the form used by `uasClosure_of_bddFam`. The product bound
`dim (S_L × V) ≤ dim L + dim V` is `varDim_prodSet_le`.

The Section 3 statements are taken as explicit hypotheses with exactly the frozen types
(`SubsetIffHyp`, `ClosureHyp`, `BaseChangeHyp`, `LieSetHyp`, `FormalCritHyp`), and
`thm:ultraAS` as `UAS.UltraASConcl` (as in `Proofs/UASGeneral.lean`).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule MvPolynomial
open scoped RatFunc

noncomputable section

namespace Optimal

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-! ### Section 3 inputs (frozen statements, as hypotheses while open) -/

/-- The frozen `specialSet_subset_iff` at universe `u`. -/
def SubsetIffHyp : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R R' : G.RelSys),
    R.specialSet C ⊆ R'.specialSet C ↔ R.subspace Kb ≤ R'.subspace Kb

/-- The frozen `special_closure` at universe `u`. -/
def ClosureHyp : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (X : Set (Fin G.n → C)), IsIrred X →
    ∃ R : G.RelSys, R.IsClosureOf C X ∧ ∀ x₀ ∈ X, X ⊆ transl x₀ (R.specialSet C)

/-- The frozen `specialIdeal_baseChange` at universe `u`. -/
def BaseChangeHyp : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys),
    R.specialIdeal C = Ideal.map (MvPolynomial.map (algebraMap Kb C)) (R.specialIdeal Kb)

/-- The frozen `lieSet_isConnAlgSubgroup` at universe `u`. -/
def LieSetHyp : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys),
    IsConnAlgSubgroup (R.lieSet C) ∧ varDim (R.lieSet C) = (R.dim : WithBot ℕ∞)

/-- The frozen `formal_criterion` at universe `u`. -/
def FormalCritHyp : Prop :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (R : G.RelSys) {N : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin N) C)) [𝔭.IsPrime] (x : Fin G.n → MvPowerSeries (Fin N) C)
    (_ : ∀ i, MvPowerSeries.constantCoeff (x i) = 0),
    (∀ f ∈ R.specialIdeal C, MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin N) C ⧸ 𝔭))
        (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (x i))) f = 0) ↔
      R.Sat (fun i => Ideal.Quotient.mk 𝔭 (x i))

/-! ### Families of subvarieties -/

/-- A family of subvarieties of `G_C`, for every algebraically closed `C ⊇ k̄` in `Type u`. -/
abbrev VFam : Type _ :=
  ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], Set (Set (Fin G.n → C))

/-- The family `(U_p)_{p ∈ P}` of the frozen statement: `P = V(IP)`, `U_p = fibre IU p`. -/
def baseFam {m : ℕ} (IP : Ideal (MvPolynomial (Fin m) Kb))
    (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) : VFam.{u} G :=
  fun C _ _ _ => {V | ∃ p ∈ MvPolynomial.zeroLocus C IP, V = fibre IU p}

/-- The family of irreducible components of `V ∩ (w + H_L)` through `w`, for `V` in `F` and
`w ∈ V` (the family `𝒱_L` of the proof of `thm:optimal`). -/
def restrictFam (F : VFam.{u} G) (L : G.RelSys) : VFam.{u} G :=
  fun C _ _ _ => {V₁ | ∃ V ∈ F C, ∃ w ∈ V₁, IsComponentOf V₁ (V ∩ transl w (L.specialSet C))}

/-- Iterated families of components. -/
def iterFam (F : VFam.{u} G) : List G.RelSys → VFam.{u} G
  | [] => F
  | L :: Ls => restrictFam G (iterFam F Ls) L

/-- Uniform Ax-Schanuel applied to special closures of subvarieties of members of `F` (the step
used in `lem:closuresfinite` and in the case `t_H > 0` of `thm:optimal`). -/
def UASClosure (F : VFam.{u} G) : Prop :=
  ∃ 𝓛 : Set G.RelSys, 𝓛.Finite ∧ ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
    ∀ V ∈ F C, ∀ W : Set (Fin G.n → C), IsIrred W → W ⊆ V → ∀ R : G.RelSys, R.IsClosureOf C W →
      (∀ x₀ ∈ W, W ⊆ transl x₀ (R.specialSet C)) → ∃ L ∈ 𝓛, R.subspace Kb ≤ L.subspace Kb ∧
        (L.dim : WithBot ℕ∞) + varDim W ≤ (R.dim : WithBot ℕ∞) + varDim V

/-- Members are cut out in bounded degree, uniformly in `C`. -/
def BddFam (F : VFam.{u} G) : Prop :=
  ∃ δ : ℕ, ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C,
    FibreDim.CutOutDeg δ V

/-! ### Elementary facts on closed sets and components -/

section Closed

variable {σ : Type*} {C : Type*} [Field C]

theorem isZarClosed_inter {X Y : Set (σ → C)} (hX : IsZarClosed X) (hY : IsZarClosed Y) :
    IsZarClosed (X ∩ Y) := by
  obtain ⟨I, rfl⟩ := hX
  obtain ⟨J, rfl⟩ := hY
  refine ⟨I ⊔ J, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, mem_zeroLocus_iff]
  constructor
  · rintro ⟨hI, hJ⟩ f hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [map_add, hI a ha, hJ b hb, add_zero]
  · intro h
    exact ⟨fun f hf => h f (Ideal.mem_sup_left hf), fun f hf => h f (Ideal.mem_sup_right hf)⟩

theorem isZarClosed_transl (γ : σ → C) {X : Set (σ → C)} (hX : IsZarClosed X) :
    IsZarClosed (transl γ X) := by
  obtain ⟨I, rfl⟩ := hX
  let φ : MvPolynomial σ C →ₐ[C] MvPolynomial σ C :=
    aeval fun i => MvPolynomial.X i - MvPolynomial.C (γ i)
  refine ⟨I.map φ, ?_⟩
  ext y
  simp only [transl, Set.mem_image, mem_zeroLocus_iff]
  have key : ∀ f, aeval y (φ f) = aeval (y - γ) f := by
    intro f
    rw [show aeval y (aeval (fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) f) =
      aeval (fun i => aeval y (MvPolynomial.X i - MvPolynomial.C (γ i) : MvPolynomial σ C)) f
      from aeval_bind₁ y _ f]
    exact congrArg (fun g => aeval g f) (funext fun i => by simp)
  constructor
  · rintro ⟨x, hx, rfl⟩ f hf
    refine Submodule.span_induction (p := fun f _ => aeval (γ + x) f = 0) ?_ (map_zero _)
      (fun f g _ _ hf hg => by rw [map_add, hf, hg, add_zero])
      (fun a f _ hf => by rw [smul_eq_mul, map_mul, hf, mul_zero]) hf
    rintro _ ⟨g, hg, rfl⟩
    rw [key, add_sub_cancel_left]
    exact hx g hg
  · intro h
    refine ⟨y - γ, fun f hf => ?_, by abel⟩
    rw [← key]
    exact h _ (Ideal.mem_map_of_mem _ hf)

variable [Finite σ] [IsAlgClosed C]

/-- Every irreducible subset of a closed set lies in an irreducible component. -/
theorem exists_component_superset {Y W : Set (σ → C)} (hY : IsZarClosed Y) (hW : IsIrred W)
    (hWY : W ⊆ Y) : ∃ V, IsComponentOf V Y ∧ W ⊆ V := by
  have hle : vanishingIdeal C Y ≤ vanishingIdeal C W := vanishingIdeal_anti_mono hWY
  haveI := hW.2
  obtain ⟨p, hp, hpW⟩ := Ideal.exists_minimalPrimes_le hle
  haveI : p.IsPrime := hp.1.1
  have hVp : vanishingIdeal C (zeroLocus C p) = p := IsPrime.vanishingIdeal_zeroLocus p
  obtain ⟨I, rfl⟩ := hY
  refine ⟨zeroLocus C p, ⟨⟨⟨p, rfl⟩, by rw [hVp]; infer_instance⟩, ?_, ?_⟩, ?_⟩
  · -- `zeroLocus p ⊆ Y`
    have : I ≤ p := (le_vanishingIdeal_zeroLocus I).trans hp.1.2
    exact zeroLocus_anti_mono this
  · intro X' hX' hpX' hX'Y
    obtain ⟨⟨J, rfl⟩, hJ⟩ := hX'
    have h1 : vanishingIdeal C (zeroLocus C I) ≤ vanishingIdeal C (zeroLocus C J) :=
      vanishingIdeal_anti_mono hX'Y
    have h2 : vanishingIdeal C (zeroLocus C J) ≤ p := by
      rw [← hVp]; exact vanishingIdeal_anti_mono hpX'
    have h3 : vanishingIdeal C (zeroLocus C J) = p :=
      le_antisymm h2 (hp.2 ⟨hJ, h1⟩ h2)
    apply le_antisymm
    · intro y hy f hf
      rw [← h3] at hf
      exact hf y hy
    · exact hpX'
  · intro y hy f hf
    exact hpW hf y hy

end Closed

/-! ### Dimensions -/

section Dim

variable {G}

theorem dim_le_dim {R R' : G.RelSys} (h : R.subspace Kb ≤ R'.subspace Kb) : R.dim ≤ R'.dim :=
  Submodule.finrank_mono h

theorem subspace_lieAll : (RelSys.lieAll : G.RelSys).subspace Kb = ⊤ := by
  rw [eq_top_iff]
  intro v _
  simp only [RelSys.subspace, RelSys.lieAll, Submodule.mem_iInf, Submodule.mem_bot]
  intro lam c hc
  subst hc
  simp [ProdModule.form]

theorem irred_nonempty {σ C : Type*} [Field C] {X : Set (σ → C)} (hX : IsIrred X) :
    X.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hX.2.ne_top vanishingIdeal_empty

/-- The dimension of an irreducible subvariety of `C^σ`, `σ` finite, is a natural number. -/
theorem varDim_irred_nat {σ C : Type*} [Finite σ] [Field C] {X : Set (σ → C)} (hX : IsIrred X) :
    ∃ k : ℕ, varDim X = k := by
  haveI := hX.2
  have h0 : (0 : WithBot ℕ∞) ≤ varDim X := ringKrullDim_nonneg_of_nontrivial
  have h1 := UAS.varDim_le_card X
  generalize varDim X = d at h0 h1
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe d =>
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h1' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((Nat.card σ : ℕ∞) : WithBot ℕ∞) := h1
      rw [WithBot.coe_le_coe] at h1'
      exact absurd h1' (not_le.2 (ENat.natCast_lt_top _))
    | coe k => exact ⟨k, rfl⟩

variable (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- `dim J_X = dim L` for the relation system of the closure. -/
theorem closureDim_eq (hSub : SubsetIffHyp.{u} G) {X : Set (Fin G.n → C)} {R : G.RelSys}
    (hR : R.IsClosureOf C X) : G.closureDim C X = R.dim := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨R, rfl, hR.1⟩
  · have hne : {d | ∃ R' : G.RelSys, R'.dim = d ∧ ∃ x₀ ∈ X, X ⊆ transl x₀ (R'.specialSet C)}.Nonempty :=
      ⟨R.dim, R, rfl, hR.1⟩
    obtain ⟨R', hR'd, hR'⟩ := Nat.sInf_mem hne
    unfold closureDim
    rw [← hR'd]
    exact dim_le_dim ((hSub C R R').1 (hR.2 R' hR'))

/-- `IsClosureOf` depends only on `L = R^⊥`. -/
theorem isClosureOf_of_subspace_eq (hSub : SubsetIffHyp.{u} G) {X : Set (Fin G.n → C)}
    {R R' : G.RelSys} (hR : R.IsClosureOf C X) (h : R'.subspace Kb = R.subspace Kb) :
    R'.IsClosureOf C X := by
  have hS : R'.specialSet C = R.specialSet C :=
    le_antisymm ((hSub C R' R).2 h.le) ((hSub C R R').2 h.ge)
  unfold RelSys.IsClosureOf
  rw [hS]
  exact hR

end Dim

/-! ### `lem:inherit` -/

section Inherit

variable {G} {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

/-- **`lem:inherit`, first assertion.** A weakly optimal `W ⊆ V` is weakly optimal in every
irreducible `V'` with `W ⊆ V' ⊆ V`. -/
theorem inherit_weaklyOptimal {W V V' : Set (Fin G.n → C)} (hW : G.IsWeaklyOptimal C W V)
    (hWV' : W ⊆ V') (hV'V : V' ⊆ V) : G.IsWeaklyOptimal C W V' :=
  ⟨hW.1, hWV', fun W' hW' hWW' hW'V' hne => hW.2.2 W' hW' hWW' (hW'V'.trans hV'V) hne⟩

/-- **`lem:inherit`, second assertion.** A weakly optimal `W ⊆ V` is an irreducible component of
`V ∩ (x₀ + H_R)` for every `R` and `x₀ ∈ W` with `W ⊆ x₀ + H_R` and `dim L_R = dim J_W` (e.g.
`H_R = J_W`). -/
theorem inherit_component {W V : Set (Fin G.n → C)} (hW : G.IsWeaklyOptimal C W V)
    {R : G.RelSys} {x₀ : Fin G.n → C} (hx₀ : x₀ ∈ W) (hWR : W ⊆ transl x₀ (R.specialSet C))
    (hdim : R.dim = G.closureDim C W) :
    IsComponentOf W (V ∩ transl x₀ (R.specialSet C)) := by
  refine ⟨hW.1, Set.subset_inter hW.2.1 hWR, fun W' hW' hWW' hW'Y => ?_⟩
  by_contra hne
  have h := hW.2.2 W' hW' hWW' (hW'Y.trans Set.inter_subset_left) hne
  have h1 : G.closureDim C W' ≤ G.closureDim C W := by
    rw [← hdim]
    exact Nat.sInf_le ⟨R, rfl, x₀, hWW' hx₀, hW'Y.trans Set.inter_subset_right⟩
  have h2 : varDim W ≤ varDim W' := varDim_mono hWW'
  have h1' : (G.closureDim C W' : WithBot ℕ∞) ≤ G.closureDim C W := by exact_mod_cast h1
  exact absurd h (not_lt.2 (add_le_add h1' h2))

/-- **`lem:inherit`, second assertion, closure form.** If `H_R = J_W`, then `W` is a component of
`V ∩ (w + J_W)` for every `w ∈ W`. -/
theorem inherit_component_closure (hSub : SubsetIffHyp.{u} G) {W V : Set (Fin G.n → C)}
    (hW : G.IsWeaklyOptimal C W V) {R : G.RelSys} (hR : R.IsClosureOf C W)
    (hRx : ∀ x₀ ∈ W, W ⊆ transl x₀ (R.specialSet C)) {w : Fin G.n → C} (hw : w ∈ W) :
    IsComponentOf W (V ∩ transl w (R.specialSet C)) :=
  inherit_component hW hw (hRx w hw) (closureDim_eq C hSub hR).symm

end Inherit

/-! ### Iterated families -/

section Iter

variable {G}

theorem irred_of_mem_iterFam {F : VFam.{u} G}
    (hF : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C, IsIrred V) :
    ∀ (Ls : List G.RelSys) (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
      ∀ V ∈ iterFam G F Ls C, IsIrred V
  | [], C, _, _, _, V, hV => hF C V hV
  | _ :: _, _, _, _, _, _, ⟨_, _, _, _, hcomp⟩ => hcomp.1

end Iter

/-! ### `lem:closuresfinite` -/

/-- **`lem:closuresfinite`**, from `UASClosure`: the special closures of the members of a family
form a finite set. -/
theorem closuresfinite_of (hSub : SubsetIffHyp.{u} G) (hCl : ClosureHyp.{u} G) (F : VFam.{u} G)
    (hF : UASClosure G F)
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C, IsIrred V) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧ ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
      ∀ V ∈ F C, ∃ R ∈ Sig, R.IsClosureOf C V := by
  obtain ⟨𝓛, h𝓛fin, h𝓛⟩ := hF
  refine ⟨𝓛, h𝓛fin, fun C _ _ _ V hV => ?_⟩
  obtain ⟨R, hR, hRx⟩ := hCl C V (hirr C V hV)
  obtain ⟨L, hL, hRL, hdim⟩ := h𝓛 C V hV V (hirr C V hV) subset_rfl R hR hRx
  obtain ⟨k, hk⟩ := varDim_irred_nat (hirr C V hV)
  rw [hk] at hdim
  have hdim' : L.dim ≤ R.dim := by
    have : ((L.dim + k : ℕ) : WithBot ℕ∞) ≤ ((R.dim + k : ℕ) : WithBot ℕ∞) := by
      push_cast; exact hdim
    exact Nat.le_of_add_le_add_right (by exact_mod_cast this)
  have heq : R.subspace Kb = L.subspace Kb := Submodule.eq_of_le_of_finrank_le hRL hdim'
  exact ⟨L, hL, isClosureOf_of_subspace_eq C hSub hR heq.symm⟩

/-! ### The induction of `thm:optimal` -/

/-- **`thm:optimal`, the statement `P(d)` of the manuscript's induction.** For every iterated
family whose members lie in cosets of `H_{RH}` (in the form `J_V ⊆ H_{RH}`) with `dim RH ≤ d`,
the closures of weakly optimal subvarieties of members come from a finite set. -/
theorem main_induction (hSub : SubsetIffHyp.{u} G) (hCl : ClosureHyp.{u} G) (F : VFam.{u} G)
    (hF : ∀ Ls, UASClosure G (iterFam G F Ls))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C, IsIrred V) :
    ∀ (d : ℕ) (Ls : List G.RelSys) (RH : G.RelSys), RH.dim ≤ d →
      (∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ iterFam G F Ls C,
        ∀ R : G.RelSys, R.IsClosureOf C V → R.subspace Kb ≤ RH.subspace Kb) →
      ∃ Sig : Set G.RelSys, Sig.Finite ∧
        ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ iterFam G F Ls C,
          ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W V →
          ∀ R : G.RelSys, R.IsClosureOf C W → (∀ x₀ ∈ W, W ⊆ transl x₀ (R.specialSet C)) →
            ∃ R' ∈ Sig, R'.subspace Kb = R.subspace Kb := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro Ls RH hRH hcos
  classical
  obtain ⟨𝓛, h𝓛fin, h𝓛⟩ := hF Ls
  have hchild : ∀ L : G.RelSys, ¬ RH.subspace Kb ≤ L.subspace Kb →
      ∃ Sig : Set G.RelSys, Sig.Finite ∧
        ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
          ∀ V ∈ iterFam G F (L.interL RH :: Ls) C,
          ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W V →
          ∀ R : G.RelSys, R.IsClosureOf C W → (∀ x₀ ∈ W, W ⊆ transl x₀ (R.specialSet C)) →
            ∃ R' ∈ Sig, R'.subspace Kb = R.subspace Kb := by
    intro L hL
    have hsub : (L.interL RH).subspace Kb = L.subspace Kb ⊓ RH.subspace Kb :=
      (subspace_interL_sumL_proof G L RH).1
    have hlt : (L.interL RH).dim < RH.dim := by
      apply Submodule.finrank_lt_finrank_of_lt
      rw [hsub]
      refine lt_of_le_of_ne inf_le_right fun h => hL ?_
      rw [← h]
      exact inf_le_left
    refine ih _ (lt_of_lt_of_le hlt hRH) _ _ le_rfl ?_
    rintro C _ _ _ V₁ ⟨V, -, w, hwV₁, hcomp⟩ R hR
    exact (hSub C R _).1
      (hR.2 _ ⟨w, hwV₁, hcomp.2.1.trans Set.inter_subset_right⟩)
  choose! S hSfin hS using hchild
  refine ⟨𝓛 ∪ ⋃ L ∈ {L ∈ 𝓛 | ¬ RH.subspace Kb ≤ L.subspace Kb}, S L,
    h𝓛fin.union ((h𝓛fin.subset (Set.sep_subset _ _)).biUnion fun L hL => hSfin L hL.2), ?_⟩
  intro C _ _ _ V hV W hW R hR hRx
  have hVirr : IsIrred V := irred_of_mem_iterFam hirr Ls C V hV
  have hWirr : IsIrred W := hW.1
  have hWV : W ⊆ V := hW.2.1
  obtain ⟨w, hw⟩ := irred_nonempty hWirr
  -- `J_V ⊆ H_{RH}` and `J_W ⊆ J_V`
  obtain ⟨RV, hRV, hRVx⟩ := hCl C V hVirr
  have hRVH : RV.subspace Kb ≤ RH.subspace Kb := hcos C V hV RV hRV
  have hRRV : R.subspace Kb ≤ RV.subspace Kb :=
    (hSub C R RV).1 (hR.2 RV ⟨w, hw, hWV.trans (hRVx w (hWV hw))⟩)
  have hRH' : R.subspace Kb ≤ RH.subspace Kb := hRRV.trans hRVH
  obtain ⟨L, hL, hRL, hdim⟩ := h𝓛 C V hV W hWirr hWV R hR hRx
  by_cases hHL : RH.subspace Kb ≤ L.subspace Kb
  · -- case `t_H ≤ 0`: weak optimality forces `W = V`
    have hWeq : W = V := by
      by_contra hne
      have h := hW.2.2 V hVirr hWV subset_rfl (Ne.symm hne)
      rw [closureDim_eq C hSub hR, closureDim_eq C hSub hRV] at h
      have h1 : (RV.dim : WithBot ℕ∞) ≤ L.dim := by
        exact_mod_cast (dim_le_dim hRVH).trans (dim_le_dim hHL)
      have h2 : (RV.dim : WithBot ℕ∞) + varDim W ≤ (R.dim : WithBot ℕ∞) + varDim V :=
        (add_le_add h1 le_rfl).trans hdim
      exact absurd (h.trans_le h2) (lt_irrefl _)
    subst hWeq
    obtain ⟨k, hk⟩ := varDim_irred_nat hVirr
    rw [hk] at hdim
    have hdim' : L.dim ≤ R.dim := by
      have : ((L.dim + k : ℕ) : WithBot ℕ∞) ≤ ((R.dim + k : ℕ) : WithBot ℕ∞) := by
        push_cast; exact hdim
      exact Nat.le_of_add_le_add_right (by exact_mod_cast this)
    exact ⟨L, Or.inl hL, (Submodule.eq_of_le_of_finrank_le hRL hdim').symm⟩
  · -- case `t_H > 0`: descend to `H₁ = H_{L ∩ L_H}`
    set L₁ := L.interL RH
    have hRL₁ : R.subspace Kb ≤ L₁.subspace Kb := by
      rw [(subspace_interL_sumL_proof G L RH).1]
      exact le_inf hRL hRH'
    have hWH₁ : W ⊆ transl w (L₁.specialSet C) := by
      refine (hRx w hw).trans ?_
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, (hSub C R L₁).2 hRL₁ hy, rfl⟩
    have hYcl : IsZarClosed (V ∩ transl w (L₁.specialSet C)) :=
      isZarClosed_inter hVirr.1 (isZarClosed_transl w ⟨_, rfl⟩)
    obtain ⟨V₁, hV₁, hWV₁⟩ :=
      exists_component_superset hYcl hWirr (Set.subset_inter hWV hWH₁)
    have hV₁mem : V₁ ∈ iterFam G F (L₁ :: Ls) C := ⟨V, hV, w, hWV₁ hw, hV₁⟩
    have hW₁ : G.IsWeaklyOptimal C W V₁ :=
      inherit_weaklyOptimal hW hWV₁ (hV₁.2.1.trans Set.inter_subset_left)
    obtain ⟨R', hR'S, hR'⟩ := hS L hHL C V₁ hV₁mem W hW₁ R hR hRx
    exact ⟨R', Or.inr (Set.mem_biUnion (x := L) ⟨hL, hHL⟩ hR'S), hR'⟩

/-! ### Geometric inputs -/

section Bdd

variable {σ : Type*} {C : Type*} [Field C]

/-- A zero set of polynomials of degree `≤ D` is cut out in degree `≤ D`. -/
theorem cutOutDeg_zeroLocus_span {D : ℕ} (S : Set (MvPolynomial σ C))
    (hS : ∀ f ∈ S, f.totalDegree ≤ D) : FibreDim.CutOutDeg D (zeroLocus C (Ideal.span S)) := by
  unfold FibreDim.CutOutDeg
  apply le_antisymm
  · intro y hy
    rw [mem_zeroLocus_iff]
    intro f hf
    exact (mem_vanishingIdeal_iff.mp ((Ideal.span_le.mpr (Set.sep_subset _ _)) hf)) y hy
  · apply zeroLocus_anti_mono
    apply Ideal.span_mono
    intro f hf
    refine ⟨?_, hS f hf⟩
    rw [mem_vanishingIdeal_iff]
    intro y hy
    exact hy f (Ideal.subset_span hf)

theorem zeroLocus_span_inter (A B : Set (MvPolynomial σ C)) :
    zeroLocus C (Ideal.span A) ∩ zeroLocus C (Ideal.span B) = zeroLocus C (Ideal.span (A ∪ B)) := by
  simp only [zeroLocus_span]
  ext y
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun h f hf => hf.elim (h.1 f) (h.2 f), fun h => ⟨fun f hf => h f (Or.inl hf),
    fun f hf => h f (Or.inr hf)⟩⟩

theorem transl_zeroLocus_span (γ : σ → C) (T : Set (MvPolynomial σ C)) :
    transl γ (zeroLocus C (Ideal.span T)) = zeroLocus C (Ideal.span
      ((aeval fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) '' T)) := by
  have key : ∀ (y : σ → C) (f : MvPolynomial σ C), aeval y (aeval (fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) f) =
      aeval (y - γ) f := by
    intro y f
    rw [show aeval y (aeval (fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) f) =
      aeval (fun i => aeval y (MvPolynomial.X i - MvPolynomial.C (γ i) : MvPolynomial σ C)) f
      from aeval_bind₁ y _ f]
    exact congrArg (fun g => aeval g f) (funext fun i => by simp)
  simp only [zeroLocus_span]
  ext y
  simp only [transl, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩ f ⟨g, hg, rfl⟩
    rw [key, add_sub_cancel_left]
    exact hx g hg
  · intro h
    refine ⟨y - γ, fun f hf => ?_, by abel⟩
    rw [← key]
    exact h _ ⟨f, hf, rfl⟩

theorem totalDegree_transl_le (γ : σ → C) (f : MvPolynomial σ C) :
    (aeval (fun i => MvPolynomial.X i - MvPolynomial.C (γ i)) f).totalDegree ≤ f.totalDegree := by
  refine DenisAxSchanuel.Var.totalDegree_aeval_le_one (Ω := C) _ (fun i => ?_) f
  refine (totalDegree_sub _ _).trans ?_
  simp

end Bdd

/-- The members `fibre IU p` of the base family are cut out in bounded degree. -/
theorem bddFam_base {m : ℕ} (IP : Ideal (MvPolynomial (Fin m) Kb))
    (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb)) : BddFam G (baseFam.{u} G IP IU) := by
  obtain ⟨s, fs, hfs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Ideal.fg_of_isNoetherianRing IU)
  let D : ℕ := Finset.univ.sup fun j => (fs j).totalDegree
  refine ⟨D, fun C _ _ _ V hV => ?_⟩
  obtain ⟨p, -, rfl⟩ := hV
  have hIU : IU = Ideal.span (Set.range fs) := hfs.symm
  rw [hIU, FibreDim.fibre_eq_zeroLocus_spec]
  refine cutOutDeg_zeroLocus_span _ ?_
  rintro _ ⟨j, rfl⟩
  exact (FibreDim.totalDegree_spec_le p (fs j)).trans
    (Finset.le_sup (f := fun j => (fs j).totalDegree) (Finset.mem_univ j))

/-- Families of components of intersections with special cosets stay bounded (families of
components, minimal form of EGA IV 9.7.7: `FibreDim.component_cutOutDeg_fin`; `H_L` is defined
over `k̄` by `specialIdeal_baseChange`). -/
theorem bddFam_restrict (hBC : BaseChangeHyp.{u} G) (F : VFam.{u} G) (hF : BddFam G F)
    (L : G.RelSys) : BddFam G (restrictFam G F L) := by
  obtain ⟨δ, hδ⟩ := hF
  obtain ⟨s, gs, hgs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Ideal.fg_of_isNoetherianRing (L.specialIdeal Kb))
  let D : ℕ := max δ (Finset.univ.sup fun j => (gs j).totalDegree)
  refine ⟨max D 1 ^ G.n, fun C _ _ _ V₁ hV₁ => ?_⟩
  obtain ⟨V, hV, w, -, hcomp⟩ := hV₁
  have hVcut := hδ C V hV
  set SV : Set (MvPolynomial (Fin G.n) C) := {f ∈ vanishingIdeal C V | f.totalDegree ≤ δ}
  set T : Set (MvPolynomial (Fin G.n) C) :=
    (aeval fun i => MvPolynomial.X i - MvPolynomial.C (w i)) ''
      (MvPolynomial.map (algebraMap Kb C) '' Set.range gs)
  have hH : L.specialSet C = zeroLocus C (Ideal.span
      (MvPolynomial.map (algebraMap Kb C) '' Set.range gs)) := by
    unfold RelSys.specialSet
    rw [hBC C L, ← hgs, Ideal.map_span]
  have hY : V ∩ transl w (L.specialSet C) = zeroLocus C (Ideal.span (SV ∪ T)) := by
    rw [hH, transl_zeroLocus_span, ← zeroLocus_span_inter]
    have hV' : V = zeroLocus C (Ideal.span SV) := hVcut
    exact congrArg (fun Z => Z ∩ zeroLocus C (Ideal.span T)) hV'
  rw [hY] at hcomp
  refine FibreDim.component_cutOutDeg_fin (D := D) _ ?_ V₁ hcomp
  rintro f (hf | ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩)
  · exact hf.2.trans (le_max_left _ _)
  · refine (totalDegree_transl_le w _).trans ?_
    refine (show (MvPolynomial.map (algebraMap Kb C) (gs j)).totalDegree ≤ (gs j).totalDegree from
      Finset.sup_mono (support_map_subset _ _)).trans ?_
    exact (Finset.le_sup (f := fun j => (gs j).totalDegree) (Finset.mem_univ j)).trans
      (le_max_right _ _)

theorem bddFam_iterFam (hBC : BaseChangeHyp.{u} G) (F : VFam.{u} G) (hF : BddFam G F) :
    ∀ Ls : List G.RelSys, BddFam G (iterFam G F Ls)
  | [] => hF
  | L :: Ls => bddFam_restrict G hBC _ (bddFam_iterFam hBC F hF Ls) L

section UASStep

variable {G}

/-- The polynomial `ℓ_c(ν(X)) = ∑_{i ∈ I_λ} c_i β_i X_i^{m_i}` over `C`. -/
def formPoly (C : Type*) [Field C] [Algebra Kb C] (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    MvPolynomial (Fin G.n) C :=
  ∑ i : G.Idx lam, MvPolynomial.C (algebraMap Kb C ((c i : Kb) * G.β i.1)) * X i.1 ^ G.m i.1

theorem aeval_formPoly (C : Type*) [Field C] [Algebra Kb C] {A : Type*} [CommRing A] [Algebra C A]
    [Algebra Kb A] [IsScalarTower Kb C A] (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (x : Fin G.n → A) : aeval x (formPoly C lam c) = G.form A lam c (G.nu x) := by
  simp only [formPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X, ProdModule.form,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, ProdModule.nu, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← IsScalarTower.algebraMap_apply]
  ring

theorem totalDegree_formPoly_le (C : Type*) [Field C] [Algebra Kb C] (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) :
    (formPoly C lam c).totalDegree ≤ Finset.univ.sup G.m := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_pow _ _).trans ?_
  rw [totalDegree_X, mul_one]
  exact Finset.le_sup (f := G.m) (Finset.mem_univ _)

theorem sat_iff_formPoly (C : Type*) [Field C] [Algebra Kb C] {A : Type*} [CommRing A] [Algebra C A]
    [Algebra Kb A] [IsScalarTower Kb C A] (R : G.RelSys) (x : Fin G.n → A) :
    R.Sat x ↔ ∀ lam, ∀ c ∈ R.R lam, aeval x (formPoly C lam c) = 0 := by
  simp only [RelSys.Sat, RelSys.subspace, Submodule.mem_iInf, LinearMap.mem_ker,
    aeval_formPoly C]

/-- `S_L × V ⊆ 𝔸^n × 𝔸^n`. -/
def prodSet {C : Type*} [Field C] [Algebra Kb C] (R : G.RelSys) (V : Set (Fin G.n → C)) :
    Set (Fin G.n ⊕ Fin G.n → C) :=
  {z | R.Sat (fun i => z (Sum.inl i)) ∧ (fun i => z (Sum.inr i)) ∈ V}

section ProdDim

/-- Coordinates in `s` are algebraically independent on `Z`. -/
def IndepOn {σ C : Type*} [Field C] (Z : Set (σ → C)) (s : Finset σ) : Prop :=
  ∀ p : MvPolynomial s C, rename Subtype.val p ∈ vanishingIdeal C Z → p = 0

theorem indepOn_restrict {σ τ C : Type*} [Field C] {Z : Set (σ → C)} {Z' : Set (τ → C)}
    (f : τ → σ) (hZ : ∀ z ∈ Z, z ∘ f ∈ Z') {s : Finset σ} {t : Finset τ} (g : t → s)
    (hg : Function.Injective g) (hgf : ∀ i, (g i).1 = f i.1) (hs : IndepOn Z s) :
    IndepOn Z' t := by
  intro p hp
  apply rename_injective g hg
  rw [map_zero]
  apply hs
  rw [rename_rename, show Subtype.val ∘ g = f ∘ Subtype.val from funext hgf, ← rename_rename]
  rw [mem_vanishingIdeal_iff]
  intro z hz
  rw [aeval_rename]
  exact (mem_vanishingIdeal_iff.1 hp) (z ∘ f) (hZ z hz)

/-- Independent coordinates on an irreducible `Z` number at most `dim Z`. -/
theorem card_le_varDim_of_indepOn {σ C : Type*} [Finite σ] [Field C] [IsAlgClosed C]
    {Z : Set (σ → C)} (hZ : IsIrred Z) {s : Finset σ} (hs : IndepOn Z s) :
    (s.card : WithBot ℕ∞) ≤ varDim Z := by
  haveI := hZ.2
  let A := MvPolynomial σ C ⧸ vanishingIdeal C Z
  let K := FractionRing A
  let z : σ → K := fun i => algebraMap A K (Ideal.Quotient.mk _ (X i))
  have hev : ∀ f : MvPolynomial σ C, aeval z f = algebraMap A K (Ideal.Quotient.mk _ f) := by
    intro f
    have h : (aeval z : MvPolynomial σ C →ₐ[C] K) =
        (IsScalarTower.toAlgHom C A K).comp (Ideal.Quotient.mkₐ C _) := by
      ext i; simp [z]; rfl
    rw [h]; rfl
  have hz : ∀ f ∈ vanishingIdeal C Z, aeval z f = 0 := by
    intro f hf
    rw [hev, Ideal.Quotient.eq_zero_iff_mem.2 hf, map_zero]
  have hind : AlgebraicIndependent C (fun j : s => z j) := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hs
    have : aeval (fun j : s => z j) p = aeval z (rename Subtype.val p) := by
      rw [aeval_rename]; rfl
    rw [this, hev] at hp
    exact Ideal.Quotient.eq_zero_iff_mem.1
      ((IsFractionRing.injective A K).eq_iff.1 (hp.trans (map_zero _).symm))
  have := card_le_varDim_of_point (vanishingIdeal C Z) z hz s hind
  rwa [varDim_closure] at this

/-- If `k ≤ dim Z`, some `k` coordinates are independent on `Z` (finite index type). -/
theorem exists_indepOn {σ C : Type*} [Fintype σ] [Field C] [IsAlgClosed C] {Z : Set (σ → C)}
    {k : ℕ} (hk : (k : WithBot ℕ∞) ≤ varDim Z) : ∃ s : Finset σ, s.card = k ∧ IndepOn Z s := by
  classical
  let e := Fintype.equivFin σ
  set Z' : Set (Fin (Fintype.card σ) → C) := (fun x => x ∘ e.symm) '' Z
  have hk' : (k : WithBot ℕ∞) ≤ varDim Z' := by rw [varDim_reindex]; exact hk
  obtain ⟨T, hT⟩ := FibreDim.exists_indep_coords hk'
  let f : Fin k ↪ σ := T.trans e.symm.toEmbedding
  refine ⟨Finset.univ.map f, by simp, ?_⟩
  have hmem : ∀ j, f j ∈ Finset.univ.map f := fun j => Finset.mem_map_of_mem _ (Finset.mem_univ j)
  let φ : Fin k → Finset.univ.map f := fun j => ⟨f j, hmem j⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => f.injective (congrArg Subtype.val h), fun ⟨y, hy⟩ => ?_⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨a, rfl⟩
  let Φ := Equiv.ofBijective φ hφ
  intro p hp
  have hq : rename Φ.symm p = 0 := by
    apply hT
    rw [mem_vanishingIdeal_iff]
    rintro _ ⟨z, hz, rfl⟩
    rw [rename_rename, aeval_rename]
    have : ((z ∘ e.symm) ∘ (T ∘ Φ.symm)) = fun j => z j.1 := by
      funext j
      have h1 : Φ (Φ.symm j) = j := Φ.apply_symm_apply j
      have h2 : (Φ (Φ.symm j)).1 = e.symm (T (Φ.symm j)) := rfl
      simp only [Function.comp_apply]
      rw [← h2, h1]
    rw [this]
    have := (mem_vanishingIdeal_iff.1 hp) z hz
    rwa [aeval_rename] at this
  have : p = rename Φ (rename Φ.symm p) := by
    rw [rename_rename]; simp
  rw [this, hq, map_zero]

/-- **Product dimension.** `dim (S_L × V) ≤ dim L + dim V` (`lem:structure`(a) gives
`dim S_L = dim L`). -/
theorem varDim_prodSet_le (hLie : LieSetHyp.{u} G) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (R : G.RelSys) (V : Set (Fin G.n → C)) (hV : IsIrred V) :
    varDim (prodSet R V) ≤ (R.dim : WithBot ℕ∞) + varDim V := by
  classical
  obtain ⟨b, hb⟩ := varDim_irred_nat hV
  obtain ⟨⟨hSsub, hSprime⟩, hSdim⟩ := hLie C R
  have hSirr : IsIrred (R.lieSet C) := ⟨hSsub.closed, hSprime⟩
  rw [hb]
  by_contra hlt
  have hlt' : ((R.dim + b : ℕ) : WithBot ℕ∞) < varDim (prodSet R V) := by
    rw [not_le] at hlt; exact_mod_cast hlt
  have hk : ((R.dim + b + 1 : ℕ) : WithBot ℕ∞) ≤ varDim (prodSet R V) := by
    by_contra h
    rw [not_le, FibreDim.withBot_lt_succ_iff] at h
    exact absurd hlt' (not_lt.2 h)
  obtain ⟨s, hscard, hs⟩ := exists_indepOn hk
  have h1 : IndepOn (R.lieSet C) s.toLeft :=
    indepOn_restrict (Z := prodSet R V) Sum.inl (fun z hz => hz.1) (fun i => ⟨Sum.inl i.1, Finset.mem_toLeft.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inl_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have h2 : IndepOn V s.toRight :=
    indepOn_restrict (Z := prodSet R V) Sum.inr (fun z hz => hz.2) (fun i => ⟨Sum.inr i.1, Finset.mem_toRight.1 i.2⟩)
      (fun a b h => Subtype.ext (Sum.inr_injective (congrArg Subtype.val h))) (fun _ => rfl) hs
  have c1 := card_le_varDim_of_indepOn hSirr h1
  have c2 := card_le_varDim_of_indepOn hV h2
  rw [hSdim] at c1
  rw [hb] at c2
  have c1' : s.toLeft.card ≤ R.dim := by exact_mod_cast c1
  have c2' : s.toRight.card ≤ b := by exact_mod_cast c2
  have := Finset.card_toLeft_add_card_toRight (u := s)
  omega

end ProdDim

/-- **The formal point of `W` at a smooth point** (`FormalPoint.exists_formal_point`). For irreducible
`W ⊆ G_C` there are `w ∈ W` and a formal family `S = C⟦X⟧ ⧸ 𝔭` of dimension `≥ dim W` such that
`g ↦ g(w + e_G(x))` has kernel exactly `I(W)`. Manuscript (`cor:closure`, proof of
`lem:closuresfinite`): `w` a smooth point, `S = 𝒪̂_{W,w}` (a domain of dimension `dim W`, a
power series ring), `x = log_G` of the germ `y` of `W - w`, so `y = e_G(x)`, and the kernel is
`I(W)` because `𝒪_{W,w} → 𝒪̂_{W,w}` is injective (Krull intersection theorem). -/
theorem exists_formal_point (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    ∃ w ∈ W, ∃ 𝔭 : Ideal (MvPowerSeries (Fin G.n) C), 𝔭.IsPrime ∧
      varDim W ≤ ringKrullDim (SS C G.n 𝔭) ∧
      ∀ g : MvPolynomial (Fin G.n) C,
        aeval (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i) g = 0 ↔
          g ∈ vanishingIdeal C W :=
  FormalPoint.exists_formal_point G C W hW

/-- **The germ of `W` at a smooth point.** For irreducible `W ⊆ G_C` there are a point `w ∈ W`
and a formal family `S = C⟦X⟧ ⧸ 𝔭` of dimension `≥ dim W` such that `w + e_G(x)` satisfies the
equations of `W`, and `x` satisfies `L` iff `W ⊆ w + H_L` (from `exists_formal_point` and
`lem:formal`, as in the proof of `cor:closure`). -/
theorem exists_germ (hFC : FormalCritHyp.{u} G) (C : Type u) [Field C] [IsAlgClosed C]
    [Algebra Kb C] (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    ∃ w ∈ W, ∃ 𝔭 : Ideal (MvPowerSeries (Fin G.n) C), 𝔭.IsPrime ∧
      varDim W ≤ ringKrullDim (SS C G.n 𝔭) ∧
      (∀ g ∈ vanishingIdeal C W,
        aeval (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i) g = 0) ∧
      ∀ R : G.RelSys, R.Sat (G.xS C 𝔭) ↔ W ⊆ transl w (R.specialSet C) := by
  obtain ⟨w, hw, 𝔭, h𝔭, hdim, hcore⟩ := exists_formal_point C W hW
  refine ⟨w, hw, 𝔭, h𝔭, hdim, fun g hg => (hcore g).2 hg, fun R => ?_⟩
  haveI := h𝔭
  have hfc := hFC C R 𝔭 (fun i => MvPowerSeries.X i) (fun i => MvPowerSeries.constantCoeff_X i)
  have heS : (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (MvPowerSeries.X i))) = G.eS C 𝔭 :=
    funext fun i => (G.eS_eq_mk_expSubst C 𝔭 i).symm
  rw [heS] at hfc
  change _ ↔ R.Sat (G.xS C 𝔭) at hfc
  rw [← hfc]
  -- translation by `w`
  let τ : MvPolynomial (Fin G.n) C →ₐ[C] MvPolynomial (Fin G.n) C :=
    aeval fun i => X i - MvPolynomial.C (w i)
  have hτ : ∀ {A : Type u} [CommRing A] [Algebra C A] (y : Fin G.n → A) (f : MvPolynomial (Fin G.n) C),
      aeval y (τ f) = aeval (fun i => y i - algebraMap C A (w i)) f := by
    intro A _ _ y f
    rw [show aeval y (τ f) = aeval (fun i => aeval y (X i - MvPolynomial.C (w i) :
      MvPolynomial (Fin G.n) C)) f from aeval_bind₁ y _ f]
    exact congrArg (fun g => aeval g f) (funext fun i => by simp)
  have hτS : ∀ f, aeval (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i) (τ f) =
      MvPolynomial.eval₂ (algebraMap C (SS C G.n 𝔭)) (G.eS C 𝔭) f := by
    intro f
    rw [hτ]
    simp only [add_sub_cancel_left]
    rfl
  constructor
  · intro h y hy
    refine ⟨y - w, ?_, add_sub_cancel w y⟩
    rw [RelSys.specialSet, mem_zeroLocus_iff]
    intro f hf
    have hmem : τ f ∈ vanishingIdeal C W := (hcore (τ f)).1 (by rw [hτS]; exact h f hf)
    have := (mem_vanishingIdeal_iff.1 hmem) y hy
    rw [hτ] at this
    have e : (fun i => y i - algebraMap C C (w i)) = y - w := funext fun i => by simp
    rw [e] at this
    exact this
  · intro h f hf
    rw [← hτS]
    refine (hcore (τ f)).2 ?_
    rw [mem_vanishingIdeal_iff]
    intro y hy
    obtain ⟨v, hv, rfl⟩ := h hy
    rw [hτ]
    have : (fun i => (w + v) i - algebraMap C C (w i)) = v := by
      funext i; simp
    rw [this]
    exact hv f hf

end UASStep

/-- Uniform Ax-Schanuel for special closures in a bounded family: `thm:UAS` (`UAS.UAS_of`)
applied once to the universal family of varieties in `𝔸^n × 𝔸^n` cut out in degree `≤ δ'`
(as in `Proofs/UASGeneral.lean`), which contains every `S_L × V` (`S_L` is cut out by the
`ℓ_c(ν(X))`, of degree `≤ max m_i`), and to the germ of `W` at a smooth point `w`
(`exists_germ`) with `b = w`. -/
theorem uasClosure_of_bddFam (hU : UAS.UltraASConcl.{u} G) (hSub : SubsetIffHyp.{u} G)
    (hLie : LieSetHyp.{u} G) (hFC : FormalCritHyp.{u} G)
    (F : VFam.{u} G) (hF : BddFam G F)
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C, IsIrred V) :
    UASClosure G F := by
  classical
  obtain ⟨δ, hδ⟩ := hF
  set δ' := max δ (Finset.univ.sup G.m)
  obtain ⟨𝓛, h𝓛fin, -, h𝓛⟩ := UAS.UAS_of G hU (UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ')
  refine ⟨𝓛, h𝓛fin, ?_⟩
  intro C _ _ _ V hV W hW hWV R hR hRx
  obtain ⟨w, hw, 𝔭, h𝔭, hdimS, hvanW, hsat⟩ := exists_germ hFC C W hW
  obtain ⟨h, hh⟩ := varDim_irred_nat hW
  set SV : Set (MvPolynomial (Fin G.n) C) := {f ∈ vanishingIdeal C V | f.totalDegree ≤ δ}
  set gens : Set (MvPolynomial (Fin G.n ⊕ Fin G.n) C) :=
    (rename Sum.inl '' {p | ∃ lam, ∃ c ∈ R.R lam, p = formPoly C lam c}) ∪ (rename Sum.inr '' SV)
  have hgdeg : ∀ f ∈ gens, f.totalDegree ≤ δ' := by
    rintro f (⟨p, ⟨lam, c, -, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact (totalDegree_rename_le _ _).trans ((totalDegree_formPoly_le C lam c).trans
        (le_max_right _ _))
    · exact (totalDegree_rename_le _ _).trans (hp.2.trans (le_max_left _ _))
  let S : Submodule C (MvPolynomial (Fin G.n ⊕ Fin G.n) C) := Submodule.span C gens
  have hSdeg : ∀ f ∈ S, f.totalDegree ≤ δ' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact hgdeg f hf
    | zero => simp
    | add f g _ _ hf hg => exact (totalDegree_add _ _).trans (max_le hf hg)
    | smul r f _ hf => exact (totalDegree_smul_le r f).trans hf
  obtain ⟨κ, hκS, hSle⟩ := UAS.exists_spanning S hSdeg
  -- the fibre is `S_R × V`
  have hspan : Ideal.span (Set.range fun j => UAS.polyOf (κ j)) = Ideal.span gens := by
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 fun f hf => ?_)
    · rintro _ ⟨j, rfl⟩
      exact (Submodule.span_le.2 (fun g hg => Ideal.subset_span hg) :
        S ≤ (Ideal.span gens).restrictScalars C) (hκS j)
    · exact (Submodule.span_le.2 (fun g hg => Ideal.subset_span hg) :
        Submodule.span C (Set.range fun j => UAS.polyOf (κ j)) ≤
          (Ideal.span (Set.range fun j => UAS.polyOf (κ j))).restrictScalars C)
        (hSle (Submodule.subset_span hf))
  have hVcut : V = zeroLocus C (Ideal.span SV) := hδ C V hV
  have hfib : fibre (UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ') (UAS.parOf κ) = prodSet R V := by
    rw [UAS.fibre_univIdeal, hspan, zeroLocus_span]
    ext z
    simp only [Set.mem_ofPred_eq, prodSet, gens, Set.mem_union, Set.mem_image]
    rw [sat_iff_formPoly C]
    conv_rhs => rw [hVcut, zeroLocus_span]
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      refine ⟨fun lam c hc => ?_, fun g hg => ?_⟩
      · have := hz _ (Or.inl ⟨_, ⟨lam, c, hc, rfl⟩, rfl⟩)
        rwa [aeval_rename] at this
      · have := hz _ (Or.inr ⟨g, hg, rfl⟩)
        rwa [aeval_rename] at this
    · rintro ⟨h1, h2⟩ f (⟨p, ⟨lam, c, hc, rfl⟩, rfl⟩ | ⟨g, hg, rfl⟩)
      · rw [aeval_rename]; exact h1 lam c hc
      · rw [aeval_rename]; exact h2 g hg
  -- the formal point `(x, w + e_G(x))` lies on `S_R × V`
  have hRsat : R.Sat (G.xS C 𝔭) := (hsat R).2 (hRx w hw)
  have hvan : ∀ f ∈ UAS.univIdeal (σ := Fin G.n ⊕ Fin G.n) Kb δ',
      aeval (G.shiftedPt C 𝔭 0 w (UAS.parOf κ)) f = 0 := by
    have h1 := UAS.forall_mem_span_iff (aeval (R := Kb) (G.shiftedPt C 𝔭 0 w (UAS.parOf κ))).toRingHom
      (Set.range (UAS.univGen (σ := Fin G.n ⊕ Fin G.n) Kb δ'))
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Set.forall_mem_range] at h1
    rw [UAS.univIdeal, h1]
    intro j
    rw [ProdModule.shiftedPt, UAS.aeval_univ_gen]
    set y : Fin G.n ⊕ Fin G.n → SS C G.n 𝔭 := Sum.elim
      (fun i => algebraMap C (SS C G.n 𝔭) ((0 : Fin G.n → C) i) + G.xS C 𝔭 i)
      (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i)
    have hgen : ∀ f ∈ gens, aeval y f = 0 := by
      rintro f (⟨p, ⟨lam, c, hc, rfl⟩, rfl⟩ | ⟨g, hg, rfl⟩)
      · rw [aeval_rename]
        have : (y ∘ Sum.inl) = G.xS C 𝔭 := by
          funext i; simp [y]
        rw [this]
        exact (sat_iff_formPoly C R _).1 hRsat lam c hc
      · rw [aeval_rename]
        exact hvanW g (vanishingIdeal_anti_mono hWV hg.1)
    have hS : S ≤ (RingHom.ker (aeval (R := C) y).toRingHom).restrictScalars C :=
      Submodule.span_le.2 fun f hf => hgen f hf
    exact hS (hκS j)
  obtain ⟨L, hL, hLsat, hLdim⟩ := h𝓛 C (UAS.parOf κ) 0 w 𝔭 h𝔭 h (hh ▸ hdimS) hvan
  refine ⟨L, hL, ?_, ?_⟩
  · exact (hSub C R L).1 (hR.2 L ⟨w, hw, (hsat L).1 hLsat⟩)
  · rw [hfib] at hLdim
    rw [hh, add_comm]
    exact hLdim.trans (varDim_prodSet_le hLie C R V (hirr C V hV))

/-! ### `thm:optimal` -/

/-- **`thm:optimal`** (frozen `WeakZilberPink.optimal`), from `thm:ultraAS` (`UAS.UltraASConcl`)
and the Section 3 statements. -/
theorem optimal_of (hU : UAS.UltraASConcl.{u} G) (hSub : SubsetIffHyp.{u} G)
    (hCl : ClosureHyp.{u} G) (hBC : BaseChangeHyp.{u} G) (hLie : LieSetHyp.{u} G)
    (hFC : FormalCritHyp.{u} G) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP →
        ∀ W : Set (Fin G.n → C), G.IsWeaklyOptimal C W (fibre IU p) →
          ∃ R ∈ Sig, R.IsClosureOf C W := by
  set F := baseFam.{u} G IP IU
  have hFirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C], ∀ V ∈ F C, IsIrred V := by
    rintro C _ _ _ V ⟨p, hp, rfl⟩
    exact hirr C p hp
  obtain ⟨Sig, hSig, hSigW⟩ := main_induction G hSub hCl F
    (fun Ls => uasClosure_of_bddFam G hU hSub hLie hFC _
      (bddFam_iterFam G hBC F (bddFam_base G IP IU) Ls) (irred_of_mem_iterFam hFirr Ls))
    hFirr _ [] RelSys.lieAll le_rfl
    (fun C _ _ _ V _ R _ => by rw [subspace_lieAll]; exact le_top)
  refine ⟨Sig, hSig, fun C _ _ _ p hp W hW => ?_⟩
  obtain ⟨R, hR, hRx⟩ := hCl C W hW.1
  obtain ⟨R', hR'S, hR'⟩ := hSigW C (fibre IU p) ⟨p, hp, rfl⟩ W hW R hR hRx
  exact ⟨R', hR'S, isClosureOf_of_subspace_eq C hSub hR hR'⟩

/-- **`lem:closuresfinite`** for the family of the frozen statements. -/
theorem closuresfinite_base (hU : UAS.UltraASConcl.{u} G) (hSub : SubsetIffHyp.{u} G)
    (hCl : ClosureHyp.{u} G) (hLie : LieSetHyp.{u} G) (hFC : FormalCritHyp.{u} G) {m : ℕ}
    (IP : Ideal (MvPolynomial (Fin m) Kb)) (IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb))
    (hirr : ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
      p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) :
    ∃ Sig : Set G.RelSys, Sig.Finite ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP → ∃ R ∈ Sig, R.IsClosureOf C (fibre IU p) := by
  obtain ⟨Sig, hSig, h⟩ := closuresfinite_of G hSub hCl (baseFam.{u} G IP IU)
    (uasClosure_of_bddFam G hU hSub hLie hFC _ (bddFam_base G IP IU)
      (by rintro C _ _ _ V ⟨p, hp, rfl⟩; exact hirr C p hp))
    (by rintro C _ _ _ V ⟨p, hp, rfl⟩; exact hirr C p hp)
  exact ⟨Sig, hSig, fun C _ _ _ p hp => h C _ ⟨p, hp, rfl⟩⟩

end Optimal

end

end WeakZilberPink

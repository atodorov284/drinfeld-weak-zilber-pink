module

public import DrinfeldWeakZilberPink.Proofs.Intrinsic
public import DrinfeldWeakZilberPink.Proofs.GermRegular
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
set_option linter.unusedSectionVars false

/-!
# The formal point of an irreducible subvariety at a smooth point (shared leaf)

Let `W ⊆ C^n` be irreducible over an algebraically closed field `C`, of dimension `d`.

**Theorem** (`FormalPoint.exists_formal_point`). There are `w ∈ W` and a prime `𝔭` of `C⟦X⟧`
with `dim W ≤ dim C⟦X⟧ ⧸ 𝔭` such that the kernel of `g ↦ g(w + e_G(x))` is `I(W)`.

This generalizes `Proofs/GermRegular.lean` (connected algebraic subgroups) to irreducible `W`.

1. *A regular point of full local dimension* (`exists_regular_dim`). As in
   `GermRegular.exists_regular`, the smooth locus of `C[Z] ⧸ I(W)` contains a closed point `w`,
   at which the local ring is regular. Every maximal ideal of a finitely generated domain over a
   field has height the dimension (Tau Ceti `height_eq_ringKrullDim_of_isMaximal`), so the local
   ring at `w` has dimension `d`.
2. *Translation* (`translateEquiv'`). With `W' = W - w` (`translSet`), the substitution
   `f ↦ f(Z - w)` maps `I(W')` onto `I(W)` and identifies the local ring of `W'` at `0` with the
   local ring of `W` at `w`.
3. *The germ* (`germ_of_regular`). The argument of `GermRegular.germ_isPrime_and_le_dim` only
   uses that the local ring at `0` is regular of dimension `≥ d`, so `𝔭 = germIdeal W'` is prime
   with `dim C⟦X⟧ ⧸ 𝔭 ≥ d`.
4. *The kernel*. `g(w + e_G(x)) = g'(e_G(x))` with `g' = g(Z + w)`, `g ∈ I(W) ↔ g' ∈ I(W')`, and
   `g'(e_G(x)) = 0 ↔ g' ∈ I(W')` by `Intrinsic.mem_vanishingIdeal_of_eval_eS` (injectivity of the
   local ring into its completion, Krull intersection theorem).
-/

namespace WeakZilberPink

noncomputable section

namespace FormalPoint

open MvPolynomial IsLocalRing GermRegular

variable {n : ℕ} {C : Type*} [Field C] [IsAlgClosed C]

/-! ### Translation -/

/-- The translate `W - h = {x | x + h ∈ W}`. -/
def translSet (W : Set (Fin n → C)) (h : Fin n → C) : Set (Fin n → C) := {x | x + h ∈ W}

theorem mem_vanishingIdeal_translSet_iff (W : Set (Fin n → C)) (h : Fin n → C)
    (f : MvPolynomial (Fin n) C) :
    f ∈ vanishingIdeal C (translSet W h) ↔ shift h f ∈ vanishingIdeal C W := by
  rw [mem_vanishingIdeal_iff, mem_vanishingIdeal_iff]
  constructor
  · intro hf x hx
    rw [aeval_shift]
    exact hf _ (by simpa [translSet] using hx)
  · intro hf x hx
    have := hf (x + h) hx
    rwa [aeval_shift, add_sub_cancel_right] at this

theorem symm_mem_vanishingIdeal_translSet_iff (W : Set (Fin n → C)) (h : Fin n → C)
    (g : MvPolynomial (Fin n) C) :
    (shift h).symm g ∈ vanishingIdeal C (translSet W h) ↔ g ∈ vanishingIdeal C W := by
  rw [mem_vanishingIdeal_translSet_iff, AlgEquiv.apply_symm_apply]

theorem isPrime_vanishingIdeal_translSet (W : Set (Fin n → C)) (h : Fin n → C)
    (hW : (vanishingIdeal C W).IsPrime) : (vanishingIdeal C (translSet W h)).IsPrime := by
  have : vanishingIdeal C (translSet W h) =
      (vanishingIdeal C W).comap ((shift h : MvPolynomial (Fin n) C ≃ₐ[C] _) :
        MvPolynomial (Fin n) C →+* MvPolynomial (Fin n) C) := by
    ext f
    rw [Ideal.mem_comap, mem_vanishingIdeal_translSet_iff]
    rfl
  rw [this]
  exact Ideal.comap_isPrime _ _

theorem map_shift_vanishingIdeal_translSet (W : Set (Fin n → C)) (h : Fin n → C) :
    (vanishingIdeal C (translSet W h)).map ((shift h : MvPolynomial (Fin n) C ≃ₐ[C] _) :
      MvPolynomial (Fin n) C →+* MvPolynomial (Fin n) C) = vanishingIdeal C W := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    exact (mem_vanishingIdeal_translSet_iff W h f).1 hf
  · intro f hf
    have : (shift h).symm f ∈ vanishingIdeal C (translSet W h) :=
      (symm_mem_vanishingIdeal_translSet_iff W h f).2 hf
    have h2 := Ideal.mem_map_of_mem ((shift h : MvPolynomial (Fin n) C ≃ₐ[C] _) :
      MvPolynomial (Fin n) C →+* MvPolynomial (Fin n) C) this
    simpa using h2

/-- **Translation by `h`** identifies the local ring of `H'` at `0` with the local ring of `H` at
`h`, when `f ↦ f(Z - h)` maps `I(H')` onto `I(H)`. -/
def translateEquiv' (H' H : Set (Fin n → C)) (h : Fin n → C)
    (hmap : (vanishingIdeal C H').map ((shift h : MvPolynomial (Fin n) C ≃ₐ[C] _) :
      MvPolynomial (Fin n) C →+* MvPolynomial (Fin n) C) = vanishingIdeal C H) :
    LocQuot H' 0 ≃+* LocQuot H h :=
  let ρ : MvPolynomial (Fin n) C ≃+* MvPolynomial (Fin n) C := (shift h).toRingEquiv
  have hM : (ptIdeal (C := C) (0 : Fin n → C)).primeCompl.map ρ.toMonoidHom =
      (ptIdeal (C := C) h).primeCompl := by
    have h0 : ∀ g, g ∈ ptIdeal (C := C) (0 : Fin n → C) ↔ ρ g ∈ ptIdeal (C := C) h := by
      intro g
      rw [← comap_shift_ptIdeal h, Ideal.mem_comap]
    ext f
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact fun hf => hg ((h0 g).2 hf)
    · intro hf
      refine ⟨ρ.symm f, fun h1 => hf ?_, by simp⟩
      simpa using (h0 _).1 h1
  let E : LocRing (C := C) (0 : Fin n → C) ≃+* LocRing (C := C) h :=
    IsLocalization.ringEquivOfRingEquiv _ _ ρ hM
  Ideal.quotientEquiv _ _ E (by
    rw [Ideal.map_map]
    have : (E : LocRing (C := C) (0 : Fin n → C) →+* LocRing (C := C) h).comp
        (algebraMap (MvPolynomial (Fin n) C) (LocRing (C := C) (0 : Fin n → C))) =
        (algebraMap (MvPolynomial (Fin n) C) (LocRing (C := C) h)).comp ρ :=
      RingHom.ext fun x => IsLocalization.ringEquivOfRingEquiv_eq (S := LocRing (C := C) 0)
        (Q := LocRing (C := C) h) hM x
    rw [this, ← Ideal.map_map]
    congr 1
    exact hmap.symm)

/-! ### A regular point of full local dimension -/

theorem exists_regular_dim (H : Set (Fin n → C)) (hQ : (vanishingIdeal C H).IsPrime) (d : ℕ)
    (hd : varDim H = (d : WithBot ℕ∞)) :
    ∃ h ∈ H, IsRegularLocalRing (LocQuot H h) ∧ (d : WithBot ℕ∞) ≤ ringKrullDim (LocQuot H h) := by
  classical
  have : IsDomain (Coord H) := (Ideal.Quotient.isDomain_iff_prime _).2 hQ
  have : Algebra.FinitePresentation C (Coord H) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  -- the generic point is smooth
  have hgen : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Coord H)) ∈ Algebra.smoothLocus C (Coord H) := by
    show Algebra.FormallySmooth C (Localization.AtPrime (⊥ : Ideal (Coord H)))
    have : IsLocalization (⊥ : Ideal (Coord H)).primeCompl (FractionRing (Coord H)) := by
      rw [Ideal.primeCompl_bot]; infer_instance
    have : Algebra.EssFiniteType (Coord H) (FractionRing (Coord H)) :=
      .of_isLocalization _ (nonZeroDivisors (Coord H))
    have : Algebra.EssFiniteType C (FractionRing (Coord H)) := .comp C (Coord H) _
    have : Algebra.FormallySmooth C (FractionRing (Coord H)) := inferInstance
    exact Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv (⊥ : Ideal (Coord H)).primeCompl (FractionRing (Coord H))
        (Localization.AtPrime (⊥ : Ideal (Coord H)))).restrictScalars C)
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hga, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hgen Algebra.isOpen_smoothLocus
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hg : g ∉ vanishingIdeal C H := by
    intro hg
    apply hga
    show _ ∈ (⊥ : Ideal (Coord H))
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hg
  obtain ⟨h, hh, hgh⟩ : ∃ h ∈ H, aeval h g ≠ 0 := by
    by_contra! hcon
    exact hg (mem_vanishingIdeal_iff.2 hcon)
  set p := (ptIdeal (C := C) h).map (Ideal.Quotient.mk (vanishingIdeal C H))
  have hp : p.comap (Ideal.Quotient.mk (vanishingIdeal C H)) = ptIdeal (C := C) h :=
    comap_map_ptIdeal H h hh
  have hpmax : p.IsMaximal := by
    refine Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    intro f hf
    rw [mem_vanishingIdeal_singleton_iff]
    exact (mem_vanishingIdeal_iff.1 hf) h hh
  have hsm : (⟨p, hpmax.isPrime⟩ : PrimeSpectrum (Coord H)) ∈ Algebra.smoothLocus C (Coord H) := by
    apply hsub
    show Ideal.Quotient.mk _ g ∉ p
    rw [← Ideal.mem_comap, hp, mem_vanishingIdeal_singleton_iff]
    exact hgh
  have : Algebra.FormallySmooth C (Localization.AtPrime p) := hsm
  have : Algebra.EssFiniteType (Coord H) (Localization.AtPrime p) :=
    .of_isLocalization _ p.primeCompl
  have : Algebra.EssFiniteType C (Localization.AtPrime p) := .comp C (Coord H) _
  have : IsRegularLocalRing (Localization.AtPrime p) := TauCeti.IsRegularLocalRing.of_formallySmooth (R := C)
  refine ⟨h, hh, .of_ringEquiv (R := Localization.AtPrime p) (locQuotEquiv H h p hp).symm, ?_⟩
  have hdim : ringKrullDim (Coord H) = (d : WithBot ℕ∞) := hd
  rw [ringKrullDim_eq_of_ringEquiv (R := LocQuot H h) (locQuotEquiv H h p hp),
    IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
    TauCeti.height_eq_ringKrullDim_of_isMaximal C p, hdim]

/-! ### The germ at a regular point -/

theorem germ_of_regular (H : Set (Fin n → C)) (hreg : IsRegularLocalRing (LocQuot H 0))
    (e : Fin n → MvPowerSeries (Fin n) C)
    (he : ∀ i, (2 : ℕ∞) ≤ (e i - MvPowerSeries.X i).order) (d : ℕ)
    (hdim0 : (d : WithBot ℕ∞) ≤ ringKrullDim (LocQuot H 0)) :
    (Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin n) C)) e f) ''
      (vanishingIdeal C H : Set (MvPolynomial (Fin n) C)))).IsPrime ∧
    (d : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸
      Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin n) C)) e f) ''
        (vanishingIdeal C H : Set (MvPolynomial (Fin n) C)))) := by
  classical
  have he0 : ∀ i, MvPowerSeries.constantCoeff (e i) = 0 := by
    intro i
    have h1 : (1 : ℕ∞) ≤ (e i - MvPowerSeries.X i).order := le_trans (by norm_num) (he i)
    have h2 := MvPowerSeries.coeff_of_lt_order (f := e i - MvPowerSeries.X i) (d := 0)
      (by simpa using lt_of_lt_of_le (by norm_num) h1)
    simpa using h2
  set Q := vanishingIdeal C H with hQ
  set 𝔭 := Ideal.span ((fun f => MvPolynomial.eval₂ (algebraMap C (MvPowerSeries (Fin n) C)) e f)
    '' (Q : Set (MvPolynomial (Fin n) C))) with h𝔭
  set B := LocRing (C := C) (0 : Fin n → C)
  set I : Ideal B := Q.map (algebraMap _ B) with hIdef
  obtain ⟨s, c, g, hcs, hspan, hrank, hI⟩ := Ideal.exists_regularSystem_of_quotient (R := B) I
  -- `s ≤ n`
  have hsn : s ≤ n := by
    have h1 : ((s : ℕ∞) : WithBot ℕ∞) = ringKrullDim B := by
      rw [← hrank]; exact IsRegularLocalRing.spanFinrank_maximalIdeal
    have h2 : ringKrullDim B ≤ ringKrullDim (MvPolynomial (Fin n) C) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height (R := MvPolynomial (Fin n) C)
        (ptIdeal (C := C) 0) (LocRing (C := C) 0)]
      exact Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field]
      at h2
    have : (s : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
      rw [← h1] at h2; simpa using h2
    exact_mod_cast this
  set P := psi e he0
  have hPalg : P.comp (algebraMap _ B) =
      MvPolynomial.eval₂Hom (algebraMap C (MvPowerSeries (Fin n) C)) e := by
    exact RingHom.ext fun f => psi_algebraMap e he0 f
  have h𝔭I : 𝔭 = I.map P := by
    rw [hIdef, Ideal.map_map, hPalg]; rfl
  have hImax : I ≤ maximalIdeal B := by
    refine IsLocalRing.le_maximalIdeal (fun htop => ?_)
    have : Subsingleton (B ⧸ I) := Ideal.Quotient.subsingleton_iff.2 htop
    exact not_subsingleton _ this
  have hmaxPS : (maximalIdeal B).map P = maximalIdeal (MvPowerSeries (Fin n) C) :=
    map_psi_maximalIdeal e he he0
  have h𝔭max : 𝔭 ≤ maximalIdeal (MvPowerSeries (Fin n) C) := by
    rw [h𝔭I, ← hmaxPS]; exact Ideal.map_mono hImax
  have : Nontrivial (MvPowerSeries (Fin n) C ⧸ 𝔭) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top h𝔭max)
  have : IsLocalRing (MvPowerSeries (Fin n) C ⧸ 𝔭) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  -- the first `c` generators generate `𝔭`
  have h𝔭c : 𝔭 = Ideal.span (P '' (g '' {j | (j : ℕ) < c})) := by
    rw [h𝔭I, hI, Ideal.map_span]
  have hzeroS : ∀ j : Fin s, (j : ℕ) < c → ((Ideal.Quotient.mk 𝔭).comp P) (g j) = 0 := by
    intro j hj
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, h𝔭c]
    exact Ideal.subset_span ⟨g j, ⟨j, hj, rfl⟩, rfl⟩
  have hmapS : (maximalIdeal B).map ((Ideal.Quotient.mk 𝔭).comp P) =
      maximalIdeal (MvPowerSeries (Fin n) C ⧸ 𝔭) := by
    rw [← Ideal.map_map, hmaxPS]
    exact map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hembS := spanFinrank_le_of_map _ hmapS g hspan hzeroS
  -- the same count for `B ⧸ I`
  have hzeroBI : ∀ j : Fin s, (j : ℕ) < c → (Ideal.Quotient.mk I) (g j) = 0 := by
    intro j hj
    rw [Ideal.Quotient.eq_zero_iff_mem, hI]
    exact Ideal.subset_span ⟨j, hj, rfl⟩
  have hembBI := spanFinrank_le_of_map _
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective) g hspan hzeroBI
  have hdBI : (d : WithBot ℕ∞) ≤ ((s - c : ℕ) : WithBot ℕ∞) := by
    refine le_trans hdim0 (le_trans (ringKrullDim_le_spanFinrank_maximalIdeal (LocQuot H 0)) ?_)
    exact_mod_cast hembBI
  -- Krull: `n ≤ dim S + c`
  have hspan𝔭 : 𝔭.spanFinrank ≤ c := by
    rw [h𝔭c]
    refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite ((Set.toFinite _))) ?_
    refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
    refine le_trans (Set.ncard_image_le (Set.toFinite _)) ?_
    have : {j : Fin s | (j : ℕ) < c} = Set.range (Fin.castLE hcs) := by
      ext j; constructor
      · intro hj; exact ⟨⟨j, hj⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [this]
    exact le_trans (ncard_range_le' _) (by simp)
  have hkrull : (n : WithBot ℕ∞) ≤ ringKrullDim (MvPowerSeries (Fin n) C ⧸ 𝔭) + (c : WithBot ℕ∞) := by
    refine le_trans (le_ringKrullDim_mvPowerSeries n) (le_trans
      (ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank 𝔭 ?_) ?_)
    · rw [ringJacobson_eq_maximalIdeal]; exact h𝔭max
    · gcongr
  have hdimS := natSub_le hkrull
  have hscn : ((s - c : ℕ) : WithBot ℕ∞) ≤ ((n - c : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast (show s - c ≤ n - c by omega)
  have : IsRegularLocalRing (MvPowerSeries (Fin n) C ⧸ 𝔭) := by
    refine IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_
    refine le_trans ?_ (le_trans hscn hdimS)
    exact_mod_cast hembS
  refine ⟨(Ideal.Quotient.isDomain_iff_prime 𝔭).1 inferInstance, ?_⟩
  exact le_trans hdBI (le_trans hscn hdimS)

/-- `g(y + w) = ((shift w).symm g)(y)` for `y` in any `C`-algebra. -/
theorem aeval_add_const {A : Type*} [CommRing A] [Algebra C A] (w : Fin n → C) (y : Fin n → A)
    (g : MvPolynomial (Fin n) C) :
    aeval (fun i => algebraMap C A (w i) + y i) g = aeval y ((shift w).symm g) := by
  change _ = aeval y (aeval (fun i => X i + MvPolynomial.C (w i)) g)
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2
  funext i
  simp [add_comm]

end FormalPoint

/-! ### The formal point -/

namespace FormalPoint

open DenisAxSchanuel ProdModule MvPolynomial
open scoped RatFunc

universe u v

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb)

/-- **The formal point of `W` at a smooth point.** For irreducible `W ⊆ G_C` there are `w ∈ W`
and a prime `𝔭` of `C⟦X⟧` with `dim W ≤ dim C⟦X⟧ ⧸ 𝔭` such that `g ↦ g(w + e_G(x))` has kernel
exactly `I(W)`. Here `𝔭 = germIdeal (W - w)` for a smooth point `w`. -/
theorem exists_formal_point (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C]
    (W : Set (Fin G.n → C)) (hW : IsIrred W) :
    ∃ w ∈ W, ∃ 𝔭 : Ideal (MvPowerSeries (Fin G.n) C), 𝔭.IsPrime ∧
      varDim W ≤ ringKrullDim (SS C G.n 𝔭) ∧
      ∀ g : MvPolynomial (Fin G.n) C,
        aeval (fun i => algebraMap C (SS C G.n 𝔭) (w i) + G.eS C 𝔭 i) g = 0 ↔
          g ∈ vanishingIdeal C W := by
  classical
  obtain ⟨d, hd⟩ := GermRegular.exists_varDim_eq W hW.2
  obtain ⟨h, hh, hreg, hdim⟩ := exists_regular_dim W hW.2 d hd
  set W' := translSet W h with hW'
  have e0 := translateEquiv' W' W h (map_shift_vanishingIdeal_translSet W h)
  have hreg0 : IsRegularLocalRing (GermRegular.LocQuot W' 0) :=
    .of_ringEquiv (R := GermRegular.LocQuot W h) e0.symm
  have hdim0 : (d : WithBot ℕ∞) ≤ ringKrullDim (GermRegular.LocQuot W' 0) := by
    rwa [ringKrullDim_eq_of_ringEquiv (R := GermRegular.LocQuot W' 0)
      (S := GermRegular.LocQuot W h) e0]
  obtain ⟨hprime, hle⟩ := germ_of_regular W' hreg0 (G.expSeries C)
    (Intrinsic.two_le_order_expSeries_sub G) d hdim0
  have hW'prime : (vanishingIdeal C W').IsPrime := isPrime_vanishingIdeal_translSet W h hW.2
  have h0 : (0 : Fin G.n → C) ∈ W' := by
    show (0 : Fin G.n → C) + h ∈ W
    rwa [zero_add]
  refine ⟨h, hh, G.germIdeal C W', hprime, hd ▸ hle, fun g => ?_⟩
  rw [aeval_add_const, ← symm_mem_vanishingIdeal_translSet_iff W h g, aeval_def]
  constructor
  · intro hg
    exact Intrinsic.mem_vanishingIdeal_of_eval_eS G W' hW'prime h0 _ hg
  · intro hg
    exact Intrinsic.eval_eS_germ_of_mem G W' _ hg

end FormalPoint

end

end WeakZilberPink

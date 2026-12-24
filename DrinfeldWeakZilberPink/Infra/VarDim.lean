module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Unified.Varieties.Basic

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Basic facts on `varDim` (task I1)

Goal document `goals/weak-zilber-pink/STATEMENTS.md` §4, task I1. For the frozen definition
`WeakZilberPink.varDim X = ringKrullDim (C[Y] ⧸ I(X))`:

* `varDim_zeroLocus`: `dim V(I) = dim C[Y]/√I` (Nullstellensatz, `C` algebraically closed).
* `varDim_zeroLocus_baseChange`: for an ideal `I` over a field `F ⊆ C ⊆ C'` with `C, C'`
  algebraically closed, `dim V(I)(C) = dim V(I)(C')` (lab `DenisAxSchanuel.Var.dim_zeroLocus_eq`,
  transported from `Fin m` to an arbitrary finite index type).
* `varDim_image_polyMap`: the image of any set under a polynomial map whose pullback on
  coordinate rings is surjective has the same dimension (no hypothesis on `C`).
* `varDim_mono`, `varDim_closure`, `varDim_reindex` (general bookkeeping).
* `varDim_transl`: `dim (γ + X) = dim X`.
* `varDim_image_affine`: `dim (M X + b) = dim X` for a matrix `M` with a left inverse.
-/

namespace WeakZilberPink

open MvPolynomial

noncomputable section

section General

variable {σ τ : Type*} {C : Type*} [Field C]

/-- The point map `x ↦ (P_j(x))_j` of a family of polynomials. -/
def polyMap (P : τ → MvPolynomial σ C) (x : σ → C) : τ → C := fun j => eval x (P j)

theorem eval_aeval_polyMap (P : τ → MvPolynomial σ C) (x : σ → C) (g : MvPolynomial τ C) :
    eval x (aeval P g) = eval (polyMap P x) g := by
  rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
  exact aeval_bind₁ x P g

/-- The vanishing ideal of a polynomial image is the pullback of the vanishing ideal. -/
theorem vanishingIdeal_image_polyMap (P : τ → MvPolynomial σ C) (X : Set (σ → C)) :
    vanishingIdeal C (polyMap P '' X) = (vanishingIdeal C X).comap (aeval P) := by
  ext g
  simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, Ideal.mem_comap]
  refine forall₂_congr fun x _ => ?_
  rw [show aeval x (aeval P g) = aeval (polyMap P x) g from aeval_bind₁ x P g]

/-- The dimension of a polynomial image under a map with surjective pullback. -/
theorem varDim_image_polyMap (P : τ → MvPolynomial σ C)
    (hP : Function.Surjective (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C))
    (X : Set (σ → C)) : varDim (polyMap P '' X) = varDim X := by
  unfold varDim
  let f : MvPolynomial τ C →+* MvPolynomial σ C ⧸ vanishingIdeal C X :=
    (Ideal.Quotient.mk _).comp (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C).toRingHom
  have hf : Function.Surjective f :=
    (Ideal.Quotient.mk_surjective).comp hP
  have hker : RingHom.ker f = vanishingIdeal C (polyMap P '' X) := by
    rw [vanishingIdeal_image_polyMap]
    ext g
    simp [f, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  let e : (MvPolynomial τ C ⧸ vanishingIdeal C (polyMap P '' X)) ≃+*
      (MvPolynomial σ C ⧸ vanishingIdeal C X) :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hf)
  exact ringKrullDim_eq_of_ringEquiv e

/-- Translation is a polynomial map with surjective pullback. -/
theorem transl_eq_image_polyMap (γ : σ → C) (X : Set (σ → C)) :
    transl γ X = polyMap (fun i => MvPolynomial.X i + MvPolynomial.C (γ i)) '' X := by
  unfold transl
  congr 1
  funext x i
  simp [polyMap, add_comm]

/-- `dim (γ + X) = dim X`. -/
theorem varDim_transl (γ : σ → C) (X : Set (σ → C)) : varDim (transl γ X) = varDim X := by
  rw [transl_eq_image_polyMap]
  refine varDim_image_polyMap _ ?_ X
  have hX : ∀ i, MvPolynomial.X i ∈ Set.range
      (aeval (fun i => MvPolynomial.X i + MvPolynomial.C (γ i)) :
        MvPolynomial σ C →ₐ[C] MvPolynomial σ C) := fun i =>
    ⟨MvPolynomial.X i - MvPolynomial.C (γ i), by simp⟩
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨x, hx⟩ := hX j
    exact ⟨p' * x, by rw [map_mul, hx]⟩

/-- `X ⊆ Y` implies `dim X ≤ dim Y`. -/
theorem varDim_mono {X Y : Set (σ → C)} (h : X ⊆ Y) : varDim X ≤ varDim Y := by
  unfold varDim
  exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor (vanishingIdeal_anti_mono h))
    (Ideal.Quotient.factor_surjective (vanishingIdeal_anti_mono h))

/-- The dimension of `X` is that of its Zariski closure. -/
theorem varDim_closure (X : Set (σ → C)) :
    varDim (zeroLocus C (vanishingIdeal C X)) = varDim X := by
  unfold varDim
  rw [show vanishingIdeal C (zeroLocus C (vanishingIdeal C X)) = vanishingIdeal C X from
    le_antisymm (vanishingIdeal_anti_mono (zeroLocus_vanishingIdeal_le X))
    (le_vanishingIdeal_zeroLocus _)]

/-- Reindexing coordinates along `e : σ ≃ τ` does not change the dimension. -/
theorem varDim_reindex (e : σ ≃ τ) (X : Set (σ → C)) :
    varDim ((fun x => x ∘ e.symm) '' X) = varDim X := by
  have hmap : (fun x : σ → C => x ∘ e.symm) = polyMap (fun j => MvPolynomial.X (e.symm j)) := by
    funext x j
    simp [polyMap]
  rw [hmap]
  refine varDim_image_polyMap _ (fun g => ⟨rename e g, ?_⟩) X
  change aeval (fun j => MvPolynomial.X (e.symm j)) (rename e g) = g
  rw [aeval_rename]
  have : ((fun j => MvPolynomial.X (R := C) (e.symm j)) ∘ e) = MvPolynomial.X := by
    funext i
    simp
  rw [this, aeval_X_left_apply]

/-- The zero locus of a reindexed ideal is the reindexed zero locus. -/
theorem zeroLocus_comap_rename {F : Type*} [Field F] [Algebra F C] (e : σ ≃ τ)
    (I : Ideal (MvPolynomial σ F)) :
    zeroLocus C (I.comap (rename e.symm)) = (fun x => x ∘ e.symm) '' zeroLocus C I := by
  ext y
  simp only [mem_zeroLocus_iff, Ideal.mem_comap, Set.mem_image]
  constructor
  · intro hy
    refine ⟨y ∘ e, fun q hq => ?_, by funext j; simp⟩
    have h := hy (rename e q) (by rwa [rename_rename, show (e.symm ∘ e) = id from by
      funext i; simp, rename_id_apply])
    rwa [aeval_rename] at h
  · rintro ⟨x, hx, rfl⟩ p hp
    have h := hx _ hp
    rwa [aeval_rename] at h

end General

section Affine

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {C : Type*} [Field C]

omit [Fintype τ] in
/-- The affine-linear map `x ↦ M x + b`. -/
theorem affine_eq_polyMap (M : Matrix τ σ C) (b : τ → C) :
    (fun x => M.mulVec x + b) =
      polyMap (fun j => (∑ i, MvPolynomial.C (M j i) * MvPolynomial.X i) + MvPolynomial.C (b j)) := by
  funext x j
  simp [polyMap, Matrix.mulVec, dotProduct]

/-- `dim (M X + b) = dim X` when `M` has a left inverse (an injective affine-linear map). -/
theorem varDim_image_affine [DecidableEq σ] (M : Matrix τ σ C) (b : τ → C) (hM : ∃ N : Matrix σ τ C, N * M = 1)
    (X : Set (σ → C)) : varDim ((fun x => M.mulVec x + b) '' X) = varDim X := by
  obtain ⟨N, hN⟩ := hM
  rw [affine_eq_polyMap]
  refine varDim_image_polyMap _ ?_ X
  set P : τ → MvPolynomial σ C :=
    fun j => (∑ i, MvPolynomial.C (M j i) * MvPolynomial.X i) + MvPolynomial.C (b j) with hPdef
  have hX : ∀ i, MvPolynomial.X i ∈ Set.range
      (aeval P : MvPolynomial τ C →ₐ[C] MvPolynomial σ C) := by
    intro i
    refine ⟨∑ j, MvPolynomial.C (N i j) * (MvPolynomial.X j - MvPolynomial.C (b j)), ?_⟩
    simp only [map_sum, map_mul, map_sub, aeval_X, aeval_C, hPdef, algebraMap_eq,
      add_sub_cancel_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ j, MvPolynomial.C (N i j) *
        (MvPolynomial.C (M j k) * MvPolynomial.X k) =
        MvPolynomial.C ((N * M) i k) * MvPolynomial.X k := by
      intro k
      simp only [Matrix.mul_apply, map_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
    rw [Finset.sum_congr rfl fun k _ => this k, hN]
    simp [Matrix.one_apply]
  intro g
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | mul_X p j hp =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨x, hx⟩ := hX j
    exact ⟨p' * x, by rw [map_mul, hx]⟩

end Affine

section AlgClosed

variable {σ : Type*} [Finite σ] {C : Type*} [Field C] [IsAlgClosed C]

/-- `dim V(I) = dim C[Y] ⧸ √I` (Nullstellensatz). -/
theorem varDim_zeroLocus (I : Ideal (MvPolynomial σ C)) :
    varDim (zeroLocus C I) = ringKrullDim (MvPolynomial σ C ⧸ I.radical) := by
  unfold varDim
  rw [vanishingIdeal_zeroLocus_eq_radical]

/-- `dim V(I) = dim C[Y] ⧸ I` (the Krull dimension does not see nilpotents). -/
theorem varDim_zeroLocus_eq_ringKrullDim (I : Ideal (MvPolynomial σ C)) :
    varDim (zeroLocus C I) = ringKrullDim (MvPolynomial σ C ⧸ I) := by
  rw [varDim_zeroLocus, ringKrullDim_quotient, ringKrullDim_quotient,
    PrimeSpectrum.zeroLocus_radical]

/-- Invariance of the dimension of `V(I)` under extension of algebraically closed fields
`F ⊆ C ⊆ C'`, for an ideal `I` defined over `F` (for `F = C` this is the base change of a
subvariety of `C^σ` to `C'`). -/
theorem varDim_zeroLocus_baseChange {F : Type*} [Field F] [Algebra F C] (C' : Type*) [Field C']
    [IsAlgClosed C'] [Algebra F C'] [Algebra C C'] [IsScalarTower F C C']
    (I : Ideal (MvPolynomial σ F)) :
    varDim (zeroLocus C I) = varDim (zeroLocus C' I) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin σ
  have h := DenisAxSchanuel.Var.dim_zeroLocus_eq (F := F) (Ω := C) C' (I.comap (rename e.symm))
  simp only [DenisAxSchanuel.Var.dim] at h
  change varDim _ = varDim _ at h
  rwa [zeroLocus_comap_rename, zeroLocus_comap_rename, varDim_reindex, varDim_reindex] at h

end AlgClosed

end

end WeakZilberPink

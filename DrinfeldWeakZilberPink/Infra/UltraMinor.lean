module

public import DrinfeldWeakZilberPink.Infra.UltraHS
public import Mathlib.LinearAlgebra.Matrix.Rank
set_option warningAsError false

/-!
# Jacobian minors in ultraproducts of Hasse-Schmidt fields

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, proof of `lem:ultra`(a):
"A fixed `h × h` minor of `(δ_k x_{i,N})`, one of finitely many, is nonzero for `U`-almost all `N`
by Lemma `lem:HSformal`(i), hence nonzero in `K*`."

* `Ultraproduct.delta_hsStructure_mk`: `δ*_k [f_i] = [δ_{k,i} f_i]`.
* `Ultraproduct.jacMinor`: the minor of the Jacobian matrix `(δ_k x_j)` with rows `r` and
  columns `c`.
* `Ultraproduct.jacMinor_mk`: the minor in `K*` is the class of the minors in the `K_i`.
* `Ultraproduct.jacMinor_mk_ne_zero_iff`: Łoś for one minor.
* `Ultraproduct.le_jacRank_mk`: a minor of size `m` that is nonzero for `U`-almost all `i` gives
  Jacobian rank at least `m` in `K*`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WeakZilberPink

open MvPowerSeries

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K] [DecidableEq σ]

/-- The minor of the Jacobian matrix `(δ_k x_j)` with rows `r` and columns `c`. -/
def jacMinor (D : HSStructure k₀ K σ) {ι m : Type*} [Fintype m] [DecidableEq m] (x : ι → K)
    (r : m → ι) (c : m → σ) : K :=
  (Matrix.of fun (a b : m) => D.delta (c b) (x (r a))).det

/-- A nonzero minor of size `m` bounds the Jacobian rank from below. -/
theorem card_le_jacRank_of_jacMinor_ne_zero [Fintype σ] (D : HSStructure k₀ K σ) {ι m : Type*}
    [Fintype ι] [Fintype m] [DecidableEq m] (x : ι → K) (r : m → ι) (c : m → σ)
    (h : D.jacMinor x r c ≠ 0) : Fintype.card m ≤ D.jacRank x := by
  have h1 : (Matrix.of fun (i : ι) (k : σ) => D.delta k (x i)).submatrix r c =
      Matrix.of fun (a b : m) => D.delta (c b) (x (r a)) := rfl
  have hu : IsUnit (Matrix.of fun (a b : m) => D.delta (c b) (x (r a))) := by
    rw [Matrix.isUnit_iff_isUnit_det]; exact isUnit_iff_ne_zero.2 h
  have h2 := Matrix.rank_of_isUnit _ hu
  have h3 := Matrix.rank_submatrix_le (Matrix.of fun (i : ι) (k : σ) => D.delta k (x i)) r c
  rw [h1, h2] at h3
  exact h3

end HSStructure

namespace Ultraproduct

variable {ι : Type*} {U : Ultrafilter ι} {K : ι → Type*} [∀ i, Field (K i)]
variable {k₀ σ : Type*} [CommRing k₀] [∀ i, Algebra k₀ (K i)] [DecidableEq σ]
variable (D : ∀ i, HSStructure k₀ (K i) σ)

/-- `δ*_k [f_i] = [δ_{k,i} f_i]`. -/
theorem delta_hsStructure_mk (k : σ) (f : ∀ i, K i) :
    (hsStructure U D).delta k (mk U K f) = mk U K (fun i => (D i).delta k (f i)) :=
  coeff_hsStructure_mk D f _

/-- **`lem:ultra`(a), Jacobian half, exact form.** The Jacobian minor of `[x]` in `K*` is the class
of the Jacobian minors of the `x_i` in the `K_i`. -/
theorem jacMinor_mk {J m : Type*} [Fintype m] [DecidableEq m] (x : J → ∀ i, K i) (r : m → J)
    (c : m → σ) :
    (hsStructure U D).jacMinor (fun j => mk U K (x j)) r c =
      mk U K (fun i => (D i).jacMinor (fun j => x j i) r c) := by
  have hM : (Matrix.of fun (a b : m) => (hsStructure U D).delta (c b) (mk U K (x (r a)))) =
      (mk U K).mapMatrix (Matrix.of fun (a b : m) =>
        (fun i => (D i).delta (c b) (x (r a) i) : ∀ i, K i)) := by
    ext a b
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact delta_hsStructure_mk D (c b) (x (r a))
  have hdet : ∀ i, Pi.evalRingHom K i (Matrix.of fun (a b : m) =>
      (fun i => (D i).delta (c b) (x (r a) i) : ∀ i, K i)).det =
        (D i).jacMinor (fun j => x j i) r c := by
    intro i
    rw [RingHom.map_det]
    rfl
  unfold HSStructure.jacMinor
  rw [hM, ← RingHom.map_det]
  congr 1
  funext i
  exact hdet i

/-- **`lem:ultra`(a), Jacobian half (Łoś for one minor).** A fixed minor is nonzero in `K*` if and
only if it is nonzero for `U`-almost all `i`. -/
theorem jacMinor_mk_ne_zero_iff {J m : Type*} [Fintype m] [DecidableEq m] (x : J → ∀ i, K i)
    (r : m → J) (c : m → σ) :
    (hsStructure U D).jacMinor (fun j => mk U K (x j)) r c ≠ 0 ↔
      ∀ᶠ i in (U : Filter ι), (D i).jacMinor (fun j => x j i) r c ≠ 0 := by
  rw [jacMinor_mk, Ne, mk_eq_zero_iff, ← Ultrafilter.eventually_not]

/-- **`lem:ultra`(a), Jacobian half (rank form).** If a fixed minor of size `m` of the Jacobian
matrices is nonzero for `U`-almost all `i`, the Jacobian rank of `[x]` in `K*` is at least `m`. -/
theorem le_jacRank_mk [Fintype σ] {J m : Type*} [Fintype J] [Fintype m] [DecidableEq m]
    (x : J → ∀ i, K i) (r : m → J) (c : m → σ)
    (h : ∀ᶠ i in (U : Filter ι), (D i).jacMinor (fun j => x j i) r c ≠ 0) :
    Fintype.card m ≤ (hsStructure U D).jacRank (fun j => mk U K (x j)) :=
  HSStructure.card_le_jacRank_of_jacMinor_ne_zero _ _ r c ((jacMinor_mk_ne_zero_iff D x r c).2 h)

end Ultraproduct

end WeakZilberPink

end

module

public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.CharP.Lemmas
set_option warningAsError false

/-!
# Hasse-Schmidt structures and the exponential identity

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.3
("Hasse-Schmidt fields and the exponential").

* `HSStructure k₀ K σ`: a ring homomorphism `D : K → K⟦t_σ⟧` with `D(f) ≡ f mod (t)` and
  `D(c) = c` for `c` in the image of `k₀` (a *Hasse-Schmidt field of rank `|σ|` over `k₀`*).
  No iterativity is required.
* `HSStructure.delta`: the first order coefficients `δ_k = D^{(ε_k)}` are `k₀`-derivations.
* `HSStructure.constField`: the constant field `K^D = {f | D f = f}`, a subfield containing `k₀`.
* `HSStructure.jacRank`: the Jacobian rank of a tuple, the rank of `(δ_k x_i)`.
* `addSubst Q c w`: the additive series `∑_j c_j Z^{Q^j}` substituted into a power series `w`
  with zero constant term (defined coefficientwise, a finite sum for each coefficient).
* `HSStructure.map_eq_of_tail` (manuscript `lem:HSE`, abstract form): if `E - ∑_{j<N} c_j z^{Q^j}`
  is a `Q^N`-th power for every `N`, the `c_j` are constants and `Q` is a power of the
  characteristic, then `D(E) = E + e(D(z) - z)`.
* `HSStructure.IsExpPair` (manuscript (HSE)).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace WeakZilberPink

open MvPowerSeries

/-! ### Order estimates for power series without constant term -/

section Order

variable {σ R : Type*} [CommRing R]

/-- Coefficients of `w ^ n` of total degree `< n` vanish when `w` has no constant term. -/
theorem coeff_pow_eq_zero_of_degree_lt {w : MvPowerSeries σ R} (hw : constantCoeff w = 0) :
    ∀ (n : ℕ) (α : σ →₀ ℕ), α.degree < n → coeff α (w ^ n) = 0 := by
  classical
  intro n
  induction n with
  | zero => intro α h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro α hα
    rw [pow_succ', coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : ab.1 = 0
    · rw [ha, coeff_zero_eq_constantCoeff_apply, hw, zero_mul]
    · have h1 : 1 ≤ ab.1.degree := by
        rw [Nat.one_le_iff_ne_zero]
        exact fun h => ha ((Finsupp.degree_eq_zero_iff _).1 h)
      have h2 : ab.1.degree + ab.2.degree = α.degree := by
        rw [← map_add, hab]
      rw [ih ab.2 (by omega), mul_zero]

/-- Two power series agree modulo `(t)^N` (all coefficients of total degree `< N` agree). -/
def EqModDeg (N : ℕ) (f g : MvPowerSeries σ R) : Prop :=
  ∀ α : σ →₀ ℕ, α.degree < N → coeff α f = coeff α g

end Order

/-! ### Additive series substituted into power series -/

section AddSubst

variable {σ R : Type*} [CommRing R]

/-- The additive series `e(Z) = ∑_j c_j Z^{Q^j}` substituted into `w`. It is meant for `w` without
constant term and `Q ≥ 2`; then the coefficient of `t^α` only involves the `j ≤ |α|`, and this
finite sum is the definition. -/
noncomputable def addSubst (Q : ℕ) (c : ℕ → R) (w : MvPowerSeries σ R) : MvPowerSeries σ R :=
  fun α => ∑ j ∈ Finset.range (α.degree + 1), c j * coeff α (w ^ (Q ^ j))

theorem coeff_addSubst (Q : ℕ) (c : ℕ → R) (w : MvPowerSeries σ R) (α : σ →₀ ℕ) :
    coeff α (addSubst Q c w) =
      ∑ j ∈ Finset.range (α.degree + 1), c j * coeff α (w ^ (Q ^ j)) := rfl

/-- The truncation `e_{<N}(w)` agrees with `e(w)` in every coefficient of degree `< Q^N`... in the
simplest form used below: for `N ≥ |α| + 1` the two coefficient sums coincide. -/
theorem coeff_addSubst_eq_sum_range {Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → R) {w : MvPowerSeries σ R}
    (hw : constantCoeff w = 0) (α : σ →₀ ℕ) {N : ℕ} (hN : α.degree + 1 ≤ N) :
    coeff α (addSubst Q c w) = ∑ j ∈ Finset.range N, c j * coeff α (w ^ (Q ^ j)) := by
  rw [coeff_addSubst]
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun j hjN hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  have hlt : α.degree < Q ^ j := by
    calc α.degree < j := by omega
      _ < 2 ^ j := Nat.lt_two_pow_self
      _ ≤ Q ^ j := Nat.pow_le_pow_left hQ j
  rw [coeff_pow_eq_zero_of_degree_lt hw _ α hlt, mul_zero]

end AddSubst

/-! ### Hasse-Schmidt structures -/

/-- A Hasse-Schmidt structure of rank `σ` on the field `K` over `k₀` (manuscript Section 5.3):
a ring homomorphism `D : K → K⟦t⟧` that is the identity modulo `(t)` and fixes `k₀`. -/
structure HSStructure (k₀ K σ : Type*) [CommRing k₀] [Field K] [Algebra k₀ K] where
  /-- The underlying ring homomorphism `D : K → K⟦t⟧`. -/
  toRingHom : K →+* MvPowerSeries σ K
  /-- `D(f) ≡ f` modulo `(t)`. -/
  constantCoeff_apply' : ∀ f : K, constantCoeff (toRingHom f) = f
  /-- `D(c) = c` for `c ∈ k₀`. -/
  map_algebraMap' : ∀ c : k₀, toRingHom (algebraMap k₀ K c) = C (algebraMap k₀ K c)

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K] (D : HSStructure k₀ K σ)

instance : FunLike (HSStructure k₀ K σ) K (MvPowerSeries σ K) where
  coe D := D.toRingHom
  coe_injective D D' h := by
    cases D; cases D'; congr; exact DFunLike.coe_injective h

instance : RingHomClass (HSStructure k₀ K σ) K (MvPowerSeries σ K) where
  map_mul D := D.toRingHom.map_mul
  map_one D := D.toRingHom.map_one
  map_add D := D.toRingHom.map_add
  map_zero D := D.toRingHom.map_zero

@[simp] theorem coe_toRingHom : ⇑D.toRingHom = D := rfl

@[simp] theorem constantCoeff_apply (f : K) : constantCoeff (D f) = f := D.constantCoeff_apply' f

@[simp] theorem map_algebraMap (c : k₀) : D (algebraMap k₀ K c) = C (algebraMap k₀ K c) :=
  D.map_algebraMap' c

theorem coeff_zero_apply (f : K) : coeff 0 (D f) = f := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_apply]

/-- `D(f) - f` has no constant term. -/
theorem constantCoeff_sub_C (f : K) : constantCoeff (D f - C f) = 0 := by
  simp

/-! #### Constants -/

/-- The constant field `K^D = {f | D f = f}`. -/
def constField : Subfield K where
  carrier := {f | D f = C f}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb, map_mul]
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb, map_add]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *; rw [map_neg, ha, map_neg]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h0 : a = 0
    · simp [h0]
    · have h1 : D a⁻¹ * D a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      have h2 : C a⁻¹ * C a = (1 : MvPowerSeries σ K) := by
        rw [← map_mul, inv_mul_cancel₀ h0, map_one]
      rw [ha] at h1
      calc D a⁻¹ = D a⁻¹ * (C a * C a⁻¹) := by rw [mul_comm (C a), h2, mul_one]
        _ = (D a⁻¹ * C a) * C a⁻¹ := by ring
        _ = C a⁻¹ := by rw [h1, one_mul]

theorem mem_constField {f : K} : f ∈ D.constField ↔ D f = C f := Iff.rfl

theorem algebraMap_mem_constField (c : k₀) : algebraMap k₀ K c ∈ D.constField :=
  D.map_algebraMap c

/-! #### First order coefficients -/

variable [DecidableEq σ]

/-- `δ_k = D^{(ε_k)}`, the coefficient of `t_k`. -/
def deltaFun (k : σ) (f : K) : K := coeff (Finsupp.single k 1) (D f)

theorem coeff_single_one_mul (k : σ) (a b : MvPowerSeries σ K) :
    coeff (Finsupp.single k 1) (a * b) =
      coeff 0 a * coeff (Finsupp.single k 1) b + coeff (Finsupp.single k 1) a * coeff 0 b := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem deltaFun_mul (k : σ) (f g : K) :
    D.deltaFun k (f * g) = f * D.deltaFun k g + g * D.deltaFun k f := by
  simp only [deltaFun, map_mul, coeff_single_one_mul, coeff_zero_apply]
  ring

/-- `δ_k` is a `k₀`-derivation of `K`. -/
def delta (k : σ) : Derivation k₀ K K where
  toFun := D.deltaFun k
  map_add' f g := by simp [deltaFun, map_add]
  map_smul' c f := by
    simp only [deltaFun, RingHom.id_apply, Algebra.smul_def, map_mul, D.map_algebraMap,
      coeff_C_mul]
  map_one_eq_zero' := by
    simp only [deltaFun, LinearMap.coe_mk, AddHom.coe_mk, map_one, coeff_one]
    simp
  leibniz' f g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact D.deltaFun_mul k f g

theorem delta_apply (k : σ) (f : K) : D.delta k f = coeff (Finsupp.single k 1) (D f) := rfl

/-- The Jacobian rank of `x : ι → K`: the rank of the matrix `(δ_k x_i)`. -/
noncomputable def jacRank [Fintype σ] {ι : Type*} [Fintype ι] (x : ι → K) : ℕ :=
  (Matrix.of fun (i : ι) (k : σ) => D.delta k (x i)).rank

end HSStructure

/-! ### The exponential identity (manuscript `lem:HSE`) -/

namespace HSStructure

variable {k₀ K σ : Type*} [CommRing k₀] [Field K] [Algebra k₀ K] (D : HSStructure k₀ K σ)

/-- `(x, z)` is an *exponential pair* for the additive series with coefficients `c` and base `Q`
(manuscript (HSE)): `D(z) = z + e(D(x) - x)`. -/
def IsExpPair (Q : ℕ) (c : ℕ → K) (x z : K) : Prop :=
  D z = C z + addSubst Q c (D x - C x)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

instance charP_mvPowerSeries : CharP (MvPowerSeries σ K) p :=
  charP_of_injective_algebraMap (algebraMap K (MvPowerSeries σ K)).injective p

/-- **Manuscript `lem:HSE`, abstract form.** Let `Q = p^s ≥ 2`, let `c_j` be constants of `D`,
and let `z, E ∈ K` be such that for every `N` the difference `E - ∑_{j<N} c_j z^{Q^j}` is a
`Q^N`-th power in `K` (for `E = e(z)` with `z` in the maximal ideal of a complete local domain
and `c_j` in a perfect field, this is the statement that tails of additive series are high
`p`-th powers). Then `D(E) = E + e(D(z) - z)`, i.e. `(z, E)` is an exponential pair. -/
theorem isExpPair_of_tail {Q : ℕ} (hQp : ∃ s, Q = p ^ s) (hQ : 2 ≤ Q) (c : ℕ → K)
    (hc : ∀ j, c j ∈ D.constField) (z E : K)
    (htail : ∀ N : ℕ, ∃ g : K, E = ∑ j ∈ Finset.range N, c j * z ^ (Q ^ j) + g ^ (Q ^ N)) :
    D.IsExpPair Q c z E := by
  classical
  obtain ⟨s, rfl⟩ := hQp
  refine MvPowerSeries.ext fun α => ?_
  set N := α.degree + 1 with hNdef
  obtain ⟨g, hg⟩ := htail N
  set w := D z - C z with hw
  set w' := D g - C g with hw'
  have hw0 : constantCoeff w = 0 := D.constantCoeff_sub_C z
  have hw'0 : constantCoeff w' = 0 := D.constantCoeff_sub_C g
  -- Frobenius on `K⟦t⟧`
  have frob : ∀ (a b : MvPowerSeries σ K) (m : ℕ), (a + b) ^ ((p ^ s) ^ m) =
      a ^ ((p ^ s) ^ m) + b ^ ((p ^ s) ^ m) := fun a b m => by
    rw [← pow_mul]; exact add_pow_char_pow a b p (s * m)
  have hDz : D z = C z + w := by rw [hw]; ring
  have hDg : D g = C g + w' := by rw [hw']; ring
  -- expand `D(E)`
  have hDE : D E = C E + (∑ j ∈ Finset.range N, C (c j) * w ^ ((p ^ s) ^ j)) +
      w' ^ ((p ^ s) ^ N) := by
    conv_lhs => rw [hg]
    rw [map_add, map_sum, map_pow, hDg, frob]
    simp_rw [map_mul, map_pow, (D.mem_constField).1 (hc _), hDz, frob]
    rw [hg, map_add, map_sum, map_pow]
    simp_rw [map_mul, map_pow, mul_add, Finset.sum_add_distrib]
    ring
  have hlt : α.degree < (p ^ s) ^ N := by
    have hp2 : 2 ≤ p ^ s := hQ
    calc α.degree < N := by omega
      _ < 2 ^ N := Nat.lt_two_pow_self
      _ ≤ (p ^ s) ^ N := Nat.pow_le_pow_left hp2 N
  show coeff α (D E) = coeff α (C E + addSubst (p ^ s) c (D z - C z))
  rw [hDE, map_add, map_add, map_add,
    coeff_pow_eq_zero_of_degree_lt hw'0 _ α hlt, add_zero,
    coeff_addSubst_eq_sum_range hQ c hw0 α (le_refl N), map_sum]
  simp_rw [coeff_C_mul]

/-! ### Frobenius rescaling (manuscript Section 5.3, `D_{[e]}`) -/

/-- `D(g^{p^e}) = ∑_α (D^{(α)} g)^{p^e} t^{p^e α}`: the expansion form. -/
theorem map_pow_eq_map_expand (e : ℕ) (g : K) :
    D (g ^ (p ^ e)) = MvPowerSeries.map (iterateFrobenius K p e)
      (expand (p ^ e) (pow_ne_zero e (Fact.out : p.Prime).ne_zero) (D g)) := by
  rw [map_pow, map_iterateFrobenius_expand p (Fact.out : p.Prime).ne_zero]

/-- The coefficient of `t^{p^e α}` in `D(g^{p^e})` is `(D^{(α)} g)^{p^e}`; this is the rescaled
structure `D_{[e]}^{(α)}(g^{p^e}) = D^{(p^e α)}(g^{p^e})`. -/
theorem coeff_smul_map_pow (e : ℕ) (g : K) (α : σ →₀ ℕ) :
    coeff ((p ^ e) • α) (D (g ^ (p ^ e))) = (coeff α (D g)) ^ (p ^ e) := by
  rw [map_pow_eq_map_expand, coeff_map, coeff_expand_smul, iterateFrobenius_def]

/-- The coefficients of `D(g^{p^e})` at exponents not divisible by `p^e` vanish. -/
theorem coeff_map_pow_of_not_dvd (e : ℕ) (g : K) {α : σ →₀ ℕ} {i : σ} (h : ¬ p ^ e ∣ α i) :
    coeff α (D (g ^ (p ^ e))) = 0 := by
  rw [map_pow_eq_map_expand, coeff_map, coeff_expand_of_not_dvd _ _ _ h, map_zero]

end HSStructure

end WeakZilberPink

end

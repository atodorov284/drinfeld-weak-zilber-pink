module

public import Mathlib
public import DrinfeldWeakZilberPink.Unified.DefsC
public import DrinfeldWeakZilberPink.Foundations.InvariantCurvesAux
public import DrinfeldWeakZilberPink.Foundations.InvariantCurvesAux2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

set_option autoImplicit false

/-!
# Invariant curves in products of Drinfeld modules (`thm:invariant`)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Theorem `thm:invariant`
(Theorem D of the introduction). Goal document: `goals/weak-zilber-pink/INVARIANT.md`.

Let `K ⊇ k̄` be algebraically closed, `G = φ_1 × ⋯ × φ_n` a product of Drinfeld `𝔽_q[T]`-modules
with coefficients in `k̄` (generic characteristic), `a ∈ 𝔽_q[T] ∖ 𝔽_q`, and `V ⊆ G_K` an irreducible
curve with `Φ_a(V) ⊆ V`. Then `V = x_0 + B` with `Φ_a(x_0) = x_0`, `x_0 ∈ G(k̄)`, and `B` a
one-dimensional connected sub-`Φ`-module.

## Formal route (differs from the manuscript: no normalization, genus or Riemann-Hurwitz)

The manuscript finds a fixed point of `Φ_a` on `V` with Riemann-Hurwitz and then linearizes at the
fixed point. We linearize instead at the **generic point** of `V`, where no fixed point is needed.

Let `L = K(V)`, `y_i ∈ L` the coordinates and `σ = Φ_a^* : L → L`, the `K`-embedding with
`σ(y_i) = φ_{i,a}(y_i)`. Write `α = a(θ)`.

1. *Semi-invariants are constant.* `[L : σL] = q^{r deg a} ≥ 2`, so if `σ(w) = λ w` with
   `λ ∈ K^×` then `w ∈ K` (otherwise `[L : K(w)] = [σL : K(w)] < ∞` forces `σL = L`).
   (`semiinv_mem_range`)
2. *Taylor expansion at the generic point.* Choose a coordinate `t = y_j` with `L/K(t)` separable
   (`exists_separating_gen`, Mathlib's separably generated extensions over perfect fields). Hensel's
   lemma in `L⟦Z⟧` gives a `K`-algebra map `D : L → L⟦Z⟧` lifting the identity with
   `D(t) = t + e_{φ_j}(Z)` (`exists_taylor`), and such lifts are unique (`taylor_unique`).
3. *Comparison.* `g ↦ (σ D g)(αZ)` and `D ∘ σ` both lift `σ` and agree on `t`, since
   `φ_{j,a}(e_{φ_j}(Z)) = e_{φ_j}(αZ)` (`aeval_expSeries`). Hence they coincide, and
   `F_i = D(y_i) - y_i` satisfies the Schröder equation `(σF_i)(αZ) = φ_{i,a}(F_i(Z))`.
4. *Rigidity.* By 1 and since `α` is not a root of unity, the solution with linear coefficient
   `c_i` is unique, and `e_{φ_i}(c_i Z)` is one, with `c_i ∈ K` by 1 (`schroeder_rigidity`). So
   `D(y_i) = y_i + e_{φ_i}(c_i Z)` with constants `c_i`, `c_j = 1` (`exists_linear_branch`).
5. *Going down to points.* For `g ∈ I(V)` the coefficients of `g(Y + e_G(cZ))` lie in `I(V)`, so
   `x + Γ ⊆ V` for every `x ∈ V`, where `Γ = {e_G(cZ)}`. Let `B` be the zero locus of the prime
   `J = ker(h ↦ h(e_G(cZ)))`. Then `x + B ⊆ V`, both irreducible of dimension one, so `V = x + B`
   for every `x ∈ V`, whence `B` is a subgroup, stable under every `Φ_b` because
   `Φ_b(e_G(cZ)) = e_G(b(θ)cZ)`.
6. *Fixed point.* `Φ_a(x) - x ∈ B` and `Φ_{a-1}` is onto `B` (lying over for the integral map
   `Φ_{a-1}^*`), which gives `x_0 = x - b` with `Φ_a(x_0) = x_0`; `x_0` is a root of the nonzero
   additive polynomials `φ_{i,a-1}` with coefficients algebraic over `k`.

Steps 1 to 4 are the formal substitute for Steps 2 and 3 of the manuscript proof; step 5 replaces
Step 4 (going down) by an elementary argument at the generic point.

## Conventions

Modules over `A = 𝔽_q[T]` are `DrinfeldData` with `s = 1` (hypothesis `hs`). The polynomial
`φ_a` is the coefficient sequence `phiAG φ a` (generic field, built from `DenisAxSchanuel`'s
`addCompPowG` and `phiCoeffsG`) and acts on points through `DenisAxSchanuel.evalAdd`. A curve is the
zero locus of a prime ideal `I` of `K[Y_1, …, Y_n]` with `ringKrullDim (K[Y] ⧸ I) = 1`.
-/

namespace WeakZilberPink.Invariant

open DenisAxSchanuel Polynomial
open scoped IntermediateField

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {K : Type*} [Field K] [Algebra (RatFunc Fq) K]

/-! ## 1. Definitions -/

/-- `α = a(θ) ∈ K`, the multiplier of `Φ_a` at `0`. -/
def alpha (a : Polynomial Fq) : K :=
  algebraMap (RatFunc Fq) K (algebraMap (Polynomial Fq) (RatFunc Fq) a)

/-- Coefficient sequence of `φ_a = ∑_k a_k φ_T^{∘k}` (read as `∑_m c_m Z^{q^m}`), over any field
`K ⊇ k`. Generic-field version of `DenisAxSchanuel.DrinfeldData.phiA`. -/
def phiAG (φ : DrinfeldData Fq K) (a : Polynomial Fq) : ℕ → K := fun m =>
  ∑ k ∈ a.support, algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
    addCompPowG (Fintype.card Fq) φ.phiCoeffsG k m

/-- The action `Φ_a(x) = (φ_{i,a}(x_i))_i` of `a ∈ 𝔽_q[T]` on `G(K) = K^n`. -/
def PhiA {n : ℕ} (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq) (x : Fin n → K) :
    Fin n → K :=
  fun i => evalAdd (Fintype.card Fq) (phiAG (φ i) a) (x i)

/-- The additive polynomial `∑_{m < N} c_m X^{Q^m}`. -/
def addPoly (Q : ℕ) (c : ℕ → K) (N : ℕ) : K[X] :=
  ∑ m ∈ Finset.range N, C (c m) * X ^ (Q ^ m)

/-- `φ_a` as a polynomial (`phiAG φ a m = 0` for `m > deg a · r`, `phiAG_eq_zero_of_lt`). -/
def phiAPoly (φ : DrinfeldData Fq K) (a : Polynomial Fq) : K[X] :=
  addPoly (Fintype.card Fq) (phiAG φ a) (a.natDegree * φ.r + 1)

/-- `B ⊆ K^n` is a **one-dimensional connected sub-`Φ`-module**: an additive subgroup that is the
zero locus of a prime ideal of Krull dimension one (an irreducible curve) and is stable under
every `Φ_b`, `b ∈ 𝔽_q[T]`. -/
structure IsSubPhiModuleCurve {n : ℕ} (φ : Fin n → DrinfeldData Fq K)
    (B : AddSubgroup (Fin n → K)) : Prop where
  curve : ∃ J : Ideal (MvPolynomial (Fin n) K), J.IsPrime ∧
    ringKrullDim (MvPolynomial (Fin n) K ⧸ J) = 1 ∧
    (B : Set (Fin n → K)) = MvPolynomial.zeroLocus K J
  stable : ∀ b : Polynomial Fq, ∀ x ∈ B, PhiA φ b x ∈ B

/-! ## 2. The statements

`invariant_curve` (`thm:invariant`) and `invariant_curve_converse` are stated and proved in §8 at the
end of the file, after the leaves they use. -/

/-! ## 3. Additive polynomials (Step 1 of the manuscript: étaleness, separability, degree) -/

section Additive

variable (φ : DrinfeldData Fq K)

/-- `K` has characteristic `p = ringChar 𝔽_q`. -/
theorem charP_K : CharP K (ringChar Fq) := by
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  haveI : CharP (RatFunc Fq) (ringChar Fq) := inferInstance
  exact charP_of_injective_algebraMap (algebraMap (RatFunc Fq) K).injective (ringChar Fq)

/-- `q = |𝔽_q|` vanishes in `K`. -/
theorem card_eq_zero_K : ((Fintype.card Fq : ℕ) : K) = 0 := by
  rw [← map_natCast (algebraMap (RatFunc Fq) K), ← map_natCast (algebraMap Fq (RatFunc Fq)),
    FiniteField.cast_card_eq_zero, map_zero, map_zero]

theorem addCompPowG_zero (Q : ℕ) (D : ℕ → K) (k : ℕ) : addCompPowG Q D k 0 = D 0 ^ k := by
  induction k with
  | zero => simp [addCompPowG, addIdG]
  | succ k ih => simp [addCompPowG, addCompG, ih, pow_succ, mul_comm]

/-- Support bound for iterated composites: if `D m = 0` for `m > r`, then the `k`-fold composite
vanishes in degrees `m > k r`. -/
theorem addCompPowG_eq_zero_of_lt (Q : ℕ) (hQ : 0 < Q) (D : ℕ → K) (r : ℕ)
    (hD : ∀ m, r < m → D m = 0) :
    ∀ k m, k * r < m → addCompPowG Q D k m = 0 := by
  intro k
  induction k with
  | zero =>
      intro m hm
      simp only [addCompPowG, addIdG]
      rw [if_neg (by omega)]
  | succ k ih =>
      intro m hm
      simp only [addCompPowG, addCompG]
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases lt_or_ge r i with h | h
      · rw [hD i h, zero_mul]
      · have hm' : k * r < m - i := by rw [add_one_mul] at hm; omega
        rw [ih (m - i) hm', zero_pow (pow_ne_zero _ hQ.ne'), mul_zero]

theorem phiCoeffsG_eq_zero_of_lt {m : ℕ} (hm : φ.r < m) : φ.phiCoeffsG m = 0 := by
  have h0 : m ≠ 0 := by omega
  simp only [DrinfeldData.phiCoeffsG, if_neg h0]
  exact φ.κ_supp m (Or.inr hm)

/-- `φ_a` has `q`-degree at most `deg a · r`. -/
theorem phiAG_eq_zero_of_lt (a : Polynomial Fq) {m : ℕ} (hm : a.natDegree * φ.r < m) :
    phiAG φ a m = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ a.natDegree := le_natDegree_of_mem_supp k hk
  rw [addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ φ.r (fun m hm => phiCoeffsG_eq_zero_of_lt φ hm) k m
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk') hm), mul_zero]

/-- The linear coefficient of `φ_a` is `α = a(θ)`: `dΦ_a = a(θ) · Id` (étaleness). -/
theorem phiAG_zero (a : Polynomial Fq) : phiAG φ a 0 = alpha a := by
  simp only [phiAG, addCompPowG_zero, DrinfeldData.phiCoeffsG, if_pos rfl, alpha]
  conv_rhs => rw [a.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rfl

/-- `α ≠ 0` for `a ≠ 0`. -/
theorem alpha_ne_zero {a : Polynomial Fq} (ha : a ≠ 0) : (alpha a : K) ≠ 0 := by
  simp only [alpha, ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc Fq) K).injective]
  exact (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq))).mpr ha

/-- `α = a(θ)` is not a root of unity when `a ∉ 𝔽_q` (generic characteristic). -/
theorem alpha_pow_ne_one {a : Polynomial Fq} (ha : 0 < a.natDegree) {k : ℕ} (hk : 0 < k) :
    (alpha a : K) ^ k ≠ 1 := by
  intro h
  have h' : algebraMap (Polynomial Fq) (RatFunc Fq) (a ^ k) =
      algebraMap (Polynomial Fq) (RatFunc Fq) 1 := by
    apply (algebraMap (RatFunc Fq) K).injective
    simpa [alpha, map_pow] using h
  have h'' := IsFractionRing.injective (Polynomial Fq) (RatFunc Fq) h'
  have hd := congrArg Polynomial.natDegree h''
  rw [natDegree_pow, natDegree_one] at hd
  have : 0 < k * a.natDegree := Nat.mul_pos hk ha
  omega

theorem addPoly_eval (Q : ℕ) (c : ℕ → K) (N : ℕ) (x : K) :
    (addPoly Q c N).eval x = ∑ m ∈ Finset.range N, c m * x ^ (Q ^ m) := by
  simp [addPoly, eval_finsetSum]

/-- `evalAdd` of `φ_a` is evaluation of the polynomial `phiAPoly φ a`. -/
theorem evalAdd_phiAG (a : Polynomial Fq) (x : K) :
    evalAdd (Fintype.card Fq) (phiAG φ a) x = (phiAPoly φ a).eval x := by
  rw [phiAPoly, addPoly_eval, evalAdd]
  refine finsum_eq_sum_of_support_subset _ fun m hm => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hm
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [phiAG_eq_zero_of_lt φ a (by omega), zero_mul]

/-- The derivative of `φ_a` is the constant `α` (so `φ_a` is étale). -/
theorem derivative_phiAPoly (a : Polynomial Fq) :
    derivative (phiAPoly φ a) = C (alpha a) := by
  rw [phiAPoly, addPoly, derivative_sum, Finset.sum_range_succ']
  rw [Finset.sum_eq_zero fun m _ => ?_]
  · simp [phiAG_zero]
  · rw [derivative_C_mul_X_pow]
    have : ((Fintype.card Fq ^ (m + 1) : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, card_eq_zero_K (Fq := Fq), zero_pow (Nat.succ_ne_zero m)]
    simp [this]

/-- `φ_a` is separable for `a ≠ 0`. -/
theorem separable_phiAPoly {a : Polynomial Fq} (ha : a ≠ 0) : (phiAPoly φ a).Separable := by
  rw [Polynomial.separable_def, derivative_phiAPoly]
  simpa using (isCoprime_mul_unit_left_right (isUnit_C.mpr (Ne.isUnit (alpha_ne_zero ha)))
    (phiAPoly φ a) 1).mpr isCoprime_one_right

/-- The coefficients of `φ_a` at the monomials of degree `0` and `1`. -/
theorem phiAPoly_coeff_zero (a : Polynomial Fq) : (phiAPoly φ a).coeff 0 = 0 := by
  rw [phiAPoly, addPoly, finsetSum_coeff]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [coeff_C_mul_X_pow, if_neg]
  exact (pow_pos (Fintype.card_pos (α := Fq)) m).ne

theorem phiAPoly_coeff_one (a : Polynomial Fq) : (phiAPoly φ a).coeff 1 = alpha a := by
  rw [phiAPoly, addPoly, finsetSum_coeff, Finset.sum_eq_single 0]
  · simp [phiAG_zero]
  · intro m _ hm
    rw [coeff_C_mul_X_pow, if_neg]
    have h2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card (α := Fq)
    have : 2 ≤ Fintype.card Fq ^ m := le_trans h2 (Nat.le_self_pow hm _)
    omega
  · intro h; simp at h

/-- **Additivity** of `φ_a` on any commutative `K`-algebra of characteristic `p`. -/
theorem aeval_phiAPoly_add {R : Type*} [CommRing R] [Algebra K R] [CharP R (ringChar Fq)]
    (a : Polynomial Fq) (f g : R) :
    aeval (f + g) (phiAPoly φ a) = aeval f (phiAPoly φ a) + aeval g (phiAPoly φ a) := by
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  simp only [phiAPoly, addPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X,
    ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hq, ← pow_mul, add_pow_char_pow]

theorem aeval_phiAPoly_sub {R : Type*} [CommRing R] [Algebra K R] [CharP R (ringChar Fq)]
    (a : Polynomial Fq) (f g : R) :
    aeval (f - g) (phiAPoly φ a) = aeval f (phiAPoly φ a) - aeval g (phiAPoly φ a) := by
  have := aeval_phiAPoly_add φ a (f - g) g
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

/-- **Degree count**: `deg φ_a = q^{r deg a}` with nonzero leading coefficient.

Route: induction on `k` for the top coefficient of `addCompPowG q φ.phiCoeffsG k` (which is
`κ_r^{1 + q^r + ⋯ + q^{r(k-1)}}`, nonzero), then the top term of `phiAG` comes only from
`k = deg a` (cf. the private `phiA_coeff_top` in `DenisAxSchanuel/Drinfeld/Basic.lean`, which is the
normed-field version). Size S. -/
theorem addCompPowG_top (Q : ℕ) (hQ : 0 < Q) (D : ℕ → K) (r : ℕ)
    (hD : ∀ m, r < m → D m = 0) (hDr : D r ≠ 0) :
    ∀ k, addCompPowG Q D k (k * r) ≠ 0 := by
  intro k
  induction k with
  | zero => simp [addCompPowG, addIdG]
  | succ k ih =>
      simp only [addCompPowG, addCompG]
      rw [Finset.sum_eq_single r]
      · have : (k + 1) * r - r = k * r := by rw [add_one_mul]; omega
        rw [this]
        exact mul_ne_zero hDr (pow_ne_zero _ ih)
      · intro i _ hir
        rcases lt_or_gt_of_ne hir with h | h
        · rw [addCompPowG_eq_zero_of_lt Q hQ D r hD k _ (by rw [add_one_mul] at *; omega),
            zero_pow (pow_ne_zero _ hQ.ne'), mul_zero]
        · rw [hD i h, zero_mul]
      · intro h
        exact absurd (Finset.mem_range.mpr (by rw [add_one_mul]; omega)) h

theorem phiAG_top {a : Polynomial Fq} (ha : a ≠ 0) :
    phiAG φ a (a.natDegree * φ.r) ≠ 0 := by
  have hr : φ.phiCoeffsG φ.r ≠ 0 := by
    simp only [DrinfeldData.phiCoeffsG, if_neg φ.r_pos.ne']
    exact φ.κ_top
  unfold phiAG
  rw [Finset.sum_eq_single a.natDegree]
  · refine mul_ne_zero ?_ (addCompPowG_top _ Fintype.card_pos _ φ.r
      (fun m hm => phiCoeffsG_eq_zero_of_lt φ hm) hr _)
    rw [Polynomial.coeff_natDegree]
    intro h
    apply leadingCoeff_ne_zero.mpr ha
    have hinj : Function.Injective
        ((algebraMap (RatFunc Fq) K).comp (algebraMap Fq (RatFunc Fq))) :=
      (algebraMap (RatFunc Fq) K).injective.comp (algebraMap Fq (RatFunc Fq)).injective
    exact hinj (by simpa using h)
  · intro k hk hne
    have hk_lt : k < a.natDegree := lt_of_le_of_ne (le_natDegree_of_mem_supp k hk) hne
    rw [addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ φ.r
      (fun m hm => phiCoeffsG_eq_zero_of_lt φ hm) k _
      (Nat.mul_lt_mul_of_pos_right hk_lt φ.r_pos), mul_zero]
  · intro h
    exact absurd (natDegree_mem_support_of_ne_zero ha) h

theorem phiAPoly_natDegree' {a : Polynomial Fq} (ha : a ≠ 0) :
    (phiAPoly φ a).natDegree = Fintype.card Fq ^ (φ.r * a.natDegree) := by
  rw [mul_comm]
  set N := a.natDegree * φ.r
  have hq1 : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hle : (phiAPoly φ a).natDegree ≤ Fintype.card Fq ^ N := by
    unfold phiAPoly addPoly
    refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    exact pow_le_pow_right₀ hq1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  have hcoeff : (phiAPoly φ a).coeff (Fintype.card Fq ^ N) = phiAG φ a N := by
    unfold phiAPoly addPoly
    rw [finsetSum_coeff, Finset.sum_eq_single N]
    · simp [coeff_C_mul_X_pow]
    · intro n hn hnN
      have hlt : n < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)) hnN
      have hpowne : Fintype.card Fq ^ N ≠ Fintype.card Fq ^ n :=
        (pow_lt_pow_right₀ hq1 hlt).ne'
      simp [coeff_C_mul_X_pow, hpowne]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h
  apply natDegree_eq_of_le_of_coeff_ne_zero hle
  rw [hcoeff]
  exact phiAG_top φ ha

theorem phiAPoly_natDegree (hs : φ.s = 1) {a : Polynomial Fq} (ha : a ≠ 0) :
    (phiAPoly φ a).natDegree = Fintype.card Fq ^ (φ.r * a.natDegree) :=
  phiAPoly_natDegree' φ ha

/-- `deg φ_a > 1` for `a ∉ 𝔽_q`. -/
theorem one_lt_natDegree_phiAPoly {a : Polynomial Fq} (ha : 0 < a.natDegree) :
    1 < (phiAPoly φ a).natDegree := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  rw [phiAPoly_natDegree' φ ha0]
  exact Nat.one_lt_pow (Nat.mul_pos φ.r_pos ha).ne' Fintype.one_lt_card

end Additive

/-! ## 4. The function field of the curve and `σ = Φ_a^*` -/

section FunctionField

variable [IsAlgClosed K] {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]

/-- The coordinate ring `K[V] = K[Y] ⧸ I`. -/
abbrev Coord := MvPolynomial (Fin n) K ⧸ I

/-- The function field `L = K(V)`. -/
abbrev FunField := FractionRing (Coord I)

/-- The coordinate functions `y_i ∈ L`. -/
def gen (i : Fin n) : FunField I :=
  algebraMap (Coord I) (FunField I) (Ideal.Quotient.mk I (MvPolynomial.X i))

/-- The substitution `g(Y) ↦ g(Φ_a(Y))` on `K[Y]`. -/
def phiSubst (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i => aeval (MvPolynomial.X i) (phiAPoly (φ i) a)

theorem aeval_phiSubst (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq)
    (g : MvPolynomial (Fin n) K) (x : Fin n → K) :
    MvPolynomial.aeval x (phiSubst φ a g) = MvPolynomial.aeval (PhiA φ a x) g := by
  rw [phiSubst, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f g) (funext fun i => ?_)
  rw [PhiA, evalAdd_phiAG, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X,
    Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, map_id]

/-- `Φ_a(V) ⊆ V` gives `phiSubst φ a (I) ⊆ I` (Nullstellensatz). -/
theorem phiSubst_mem (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    {g : MvPolynomial (Fin n) K} (hg : g ∈ I) : phiSubst φ a g ∈ I := by
  rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I,
    MvPolynomial.mem_vanishingIdeal_iff]
  intro x hx
  rw [aeval_phiSubst]
  exact hinv hx g hg

/-- **Prime chains in a curve.** If `ringKrullDim (K[Y] ⧸ I) = 1` and `I ⊊ P` with `P` prime, then
`P` is maximal. Route: a chain `I ⊊ P ⊊ m` gives an `LTSeries` of length 2 in
`PrimeSpectrum (K[Y] ⧸ I)`. Size S. -/
theorem isMaximal_of_lt (hdim : ringKrullDim (Coord I) = 1)
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime] (hIP : I < P) : P.IsMaximal := by
  by_contra hP
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P (Ideal.IsPrime.ne_top inferInstance)
  have hPM' : P < M := lt_of_le_of_ne hPM (fun h => hP (h ▸ hM))
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  have hcomap : ∀ J : Ideal (MvPolynomial (Fin n) K), I ≤ J →
      (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
    intro J hJ
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, hker, sup_eq_left.mpr hJ]
  have hprime : ∀ J : Ideal (MvPolynomial (Fin n) K), [J.IsPrime] → I ≤ J →
      (J.map (Ideal.Quotient.mk I)).IsPrime := fun J _ hJ =>
    Ideal.map_isPrime_of_surjective hsurj (by rw [hker]; exact hJ)
  have hlt : ∀ J₁ J₂ : Ideal (MvPolynomial (Fin n) K), I ≤ J₁ → J₁ < J₂ →
      J₁.map (Ideal.Quotient.mk I) < J₂.map (Ideal.Quotient.mk I) := by
    intro J₁ J₂ h₁ h₁₂
    refine lt_of_le_of_ne (Ideal.map_mono h₁₂.le) fun h => h₁₂.ne ?_
    rw [← hcomap J₁ h₁, ← hcomap J₂ (h₁.trans h₁₂.le), h]
  haveI := hprime I le_rfl
  haveI := hprime P hIP.le
  haveI : M.IsPrime := hM.isPrime
  haveI := hprime M (hIP.le.trans hPM)
  let p : LTSeries (PrimeSpectrum (Coord I)) :=
    { length := 2
      toFun := ![⟨I.map (Ideal.Quotient.mk I), inferInstance⟩,
        ⟨P.map (Ideal.Quotient.mk I), inferInstance⟩, ⟨M.map (Ideal.Quotient.mk I), inferInstance⟩]
      step := by
        intro i
        fin_cases i
        · exact hlt I P le_rfl hIP
        · exact hlt P M hIP.le hPM' }
  have h2 := Order.LTSeries.length_le_krullDim p
  have h3 : ringKrullDim (Coord I) = Order.krullDim (PrimeSpectrum (Coord I)) := rfl
  rw [← h3, hdim] at h2
  change ((2 : ℕ) : WithBot ℕ∞) ≤ 1 at h2
  norm_num at h2

/-- `σ = Φ_a^*` on `K[V]`. -/
def sigmaCoord (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    Coord I →ₐ[K] Coord I :=
  Ideal.Quotient.liftₐ I ((Ideal.Quotient.mkₐ K I).comp (phiSubst φ a)) fun g hg => by
    simpa [Ideal.Quotient.eq_zero_iff_mem] using phiSubst_mem I φ a hinv hg

omit [I.IsPrime] in
/-- The coordinates generate `K[V]`. -/
theorem adjoin_range_mk_X :
    Algebra.adjoin K (Set.range fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)) = ⊤ := by
  have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ K I))
    (MvPolynomial.adjoin_range_X (R := K) (σ := Fin n))
  rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top _).mpr
    (Ideal.Quotient.mkₐ_surjective K I), ← Set.range_comp] at h
  exact h

/-- `σ` is injective on `K[V]` (`Φ_a(V)` is dense in `V`).
Route: the kernel is `P/I` with `P ⊇ I` prime; if `P ≠ I` then `P` is maximal
(`isMaximal_of_lt`), so `σ(K[V]) ≅ K[Y]/P = K` and every `σ(y_i) = φ_{i,a}(y_i)` is constant;
then each `y_i` is algebraic over `K`, hence constant (`K` algebraically closed), and
`K[V] = K` has dimension `0`, contradicting `hdim`. Size S-M. -/
theorem sigmaCoord_injective (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq)
    (ha : 0 < a.natDegree) (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    Function.Injective (sigmaCoord I φ a hinv) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hu0
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective u
  let J : Ideal (MvPolynomial (Fin n) K) :=
    RingHom.ker ((sigmaCoord I φ a hinv).toRingHom.comp (Ideal.Quotient.mk I))
  haveI : J.IsPrime := RingHom.ker_isPrime _
  have hIJ : I < J := by
    refine lt_of_le_of_ne (fun f hf => ?_) (fun h => ?_)
    · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    · apply hu0
      have hg : g ∈ J := hu
      rw [← h] at hg
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hg
  haveI hJmax := isMaximal_of_lt I hdim J hIJ
  obtain ⟨p, hp⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hJmax
  let f : MvPolynomial (Fin n) K →ₐ[K] FunField I :=
    (IsScalarTower.toAlgHom K (Coord I) (FunField I)).comp (Ideal.Quotient.mkₐ K I)
  have hrel : ∀ i, aeval (gen I i) (phiAPoly (φ i) a - C (p i)) = 0 := by
    intro i
    have hmem : MvPolynomial.X i - MvPolynomial.C (p i) ∈ J := by
      rw [hp, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
    have h0 : Ideal.Quotient.mk I (phiSubst φ a (MvPolynomial.X i - MvPolynomial.C (p i))) = 0 :=
      hmem
    rw [map_sub, phiSubst, MvPolynomial.aeval_X, MvPolynomial.aeval_C, map_sub, sub_eq_zero]
      at h0
    have h1 := congrArg (algebraMap (Coord I) (FunField I)) h0
    have h2 := Polynomial.aeval_algHom_apply f (MvPolynomial.X i) (phiAPoly (φ i) a)
    have hfX : f (MvPolynomial.X i) = gen I i := rfl
    rw [hfX] at h2
    have hc : Ideal.Quotient.mk I (MvPolynomial.C (p i)) = algebraMap K (Coord I) (p i) :=
      (Ideal.Quotient.mkₐ K I).commutes (p i)
    rw [map_sub, aeval_C, h2, sub_eq_zero]
    refine h1.trans ?_
    rw [MvPolynomial.algebraMap_eq, hc, ← IsScalarTower.algebraMap_apply]
  obtain ⟨i, hi⟩ := Aux.exists_transcendental_of_dim_one (K := K) (Coord I) hdim (FunField I)
    (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)) (adjoin_range_mk_X I)
  refine hi ⟨phiAPoly (φ i) a - C (p i), fun h0 => ?_, hrel i⟩
  have := congrArg natDegree h0
  rw [natDegree_sub_C, natDegree_zero] at this
  have := one_lt_natDegree_phiAPoly (φ i) ha
  omega

theorem sigmaField_injective (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq)
    (ha : 0 < a.natDegree) (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    Function.Injective
      ((IsScalarTower.toAlgHom K (Coord I) (FunField I)).comp (sigmaCoord I φ a hinv)) := by
  intro u v h
  exact sigmaCoord_injective I φ a ha hdim hinv (IsFractionRing.injective _ (FunField I) h)

/-- `σ = Φ_a^* : L → L`. -/
def sigma (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq) (ha : 0 < a.natDegree)
    (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    FunField I →ₐ[K] FunField I :=
  IsFractionRing.liftAlgHom (K := FunField I)
    (g := (IsScalarTower.toAlgHom K (Coord I) (FunField I)).comp (sigmaCoord I φ a hinv))
    (sigmaField_injective I φ a ha hdim hinv)

theorem sigma_gen (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq) (ha : 0 < a.natDegree)
    (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (i : Fin n) :
    sigma I φ a ha hdim hinv (gen I i) = aeval (gen I i) (phiAPoly (φ i) a) := by
  rw [sigma, IsFractionRing.liftAlgHom_apply, gen, IsFractionRing.lift_algebraMap]
  have h1 : sigmaCoord I φ a hinv (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (aeval (MvPolynomial.X i) (phiAPoly (φ i) a)) := by
    change (Ideal.Quotient.mkₐ K I) (phiSubst φ a (MvPolynomial.X i)) = _
    rw [phiSubst, MvPolynomial.aeval_X]
    rfl
  have h2 := Polynomial.aeval_algHom_apply
    ((IsScalarTower.toAlgHom K (Coord I) (FunField I)).comp (Ideal.Quotient.mkₐ K I))
    (MvPolynomial.X i : MvPolynomial (Fin n) K) (phiAPoly (φ i) a)
  simp only [AlgHom.coe_comp, Function.comp_apply, IsScalarTower.coe_toAlgHom',
    Ideal.Quotient.mkₐ_eq_mk] at h2
  rw [h2]
  show algebraMap (Coord I) (FunField I) (sigmaCoord I φ a hinv _) = _
  rw [h1]

/-- **Dimension one gives transcendence degree one**: every `w ∈ L ∖ K` has `[L : K(w)] < ∞`.
Route: Noether normalization (`Algebra.exists_integral_inj_algHom_of_quotient`) gives
`K[Z_1..Z_s] ↪ K[V]` integral; `s = 0` makes `K[V]` a field (dimension 0) and `s ≥ 2` gives a
chain of length 2 by lying over and going up (`Ideal.exists_ideal_over_prime_of_isIntegral`), so
`s = 1` and `trdeg_K L = 1`. Then `w ∉ K` is transcendental (`K` is algebraically closed), hence a
transcendence basis, and `L = K(y)` is finitely generated and algebraic over `K(w)`. Size M. -/
theorem finiteDimensional_adjoin (hdim : ringKrullDim (Coord I) = 1) (w : FunField I)
    (hw : w ∉ Set.range (algebraMap K (FunField I))) :
    FiniteDimensional K⟮w⟯ (FunField I) :=
  Aux.finiteDimensional_adjoin_of_dim_one (K := K) (Coord I) hdim (FunField I) w hw

/-- **A separating coordinate**: some `y_j` is transcendental over `K` with `L / K(y_j)`
separable. Route: `L = K(y_1, …, y_n)` is finitely generated over the perfect field `K`; Mathlib's
`exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow'` (Stacks 0H71) applied to the
generating family `y` produces a separating transcendence basis inside `{y_i}`, of cardinality
`trdeg = 1` (`finiteDimensional_adjoin`). Size M. -/
theorem exists_separating_gen (hdim : ringKrullDim (Coord I) = 1) :
    ∃ j : Fin n, gen I j ∉ Set.range (algebraMap K (FunField I)) ∧
      Algebra.IsSeparable K⟮gen I j⟯ (FunField I) := by
  exact Aux.exists_separating_of_dim_one (K := K) (Coord I) hdim (FunField I)
    (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)) (adjoin_range_mk_X I)

/-- **Degree count** `[K(t) : K(P(t))] = deg P` for `t` transcendental over `K`, stated as the
degree of the minimal polynomial of `t` over `K(P(t))`.
Route: transport `RatFunc.finrank_eq_max_natDegree` (Mathlib, `FieldTheory/RatFunc/IntermediateField`)
along `K⟮t⟯ ≃ₐ[K] RatFunc K`, or directly: `P(T) - P(t)` is irreducible over `K(P(t))` by Gauss's
lemma (it is linear in the transcendental `P(t)`). Size S. -/
theorem natDegree_minpoly_adjoin_aeval {L : Type*} [Field L] [Algebra K L] (t : L)
    (ht : Transcendental K t) (P : K[X]) (hP : 0 < P.natDegree) :
    (minpoly K⟮aeval t P⟯ t).natDegree = P.natDegree :=
  Aux.natDegree_minpoly_adjoin_aeval t ht P hP

/-- `σ` is not surjective: `[L : σL] = q^{r deg a} ≥ 2`.
Route: with `t = y_j` separating, `[L : K(t)] = d` (`finiteDimensional_adjoin`), `σ` maps the pair
`K(t) ⊆ L` isomorphically onto `K(φ_{j,a}(t)) ⊆ σL`, and `[K(t) : K(φ_{j,a}(t))] = deg φ_{j,a} ≥ 2`
(`natDegree_minpoly_adjoin_aeval`, `phiAPoly_natDegree`). If `σL = L` then `d = d · deg φ_{j,a}`. Size S-M. -/
theorem sigma_not_surjective (φ : Fin n → DrinfeldData Fq K) (hs : ∀ i, (φ i).s = 1)
    (a : Polynomial Fq) (ha : 0 < a.natDegree) (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    ¬ Function.Surjective (sigma I φ a ha hdim hinv) := by
  obtain ⟨j, hj, -⟩ := exists_separating_gen I hdim
  have ht := Aux.transcendental_of_not_mem_range hj
  have hP := one_lt_natDegree_phiAPoly (φ j) ha
  haveI := finiteDimensional_adjoin I hdim _
    (Aux.aeval_not_mem_range (P := phiAPoly (φ j) a) ht (by omega))
  exact Aux.not_surjective_of_map_eq_aeval _ (gen I j) _ (sigma_gen I φ a ha hdim hinv j) ht hP

/-- **Semi-invariants are constant** (step 1). If `σ(w) = λ w` with `λ ∈ K^×` then `w ∈ K`.
Route: otherwise `[L : K(w)] = d < ∞` (`finiteDimensional_adjoin`); `σ` maps `K(w)` onto
`K(λ w) = K(w)` and `L` onto `σL ⊇ K(w)`, so `[σL : K(w)] = d` and `σL = L`
(`IntermediateField.eq_of_le_of_finrank_eq`), contradicting `sigma_not_surjective`. Size S-M. -/
theorem semiinv_mem_range (φ : Fin n → DrinfeldData Fq K) (hs : ∀ i, (φ i).s = 1)
    (a : Polynomial Fq) (ha : 0 < a.natDegree) (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I))
    (w : FunField I) (c : K) (hc : c ≠ 0)
    (hw : sigma I φ a ha hdim hinv w = algebraMap K (FunField I) c * w) :
    w ∈ Set.range (algebraMap K (FunField I)) :=
  Aux.mem_range_of_semiinv _ (sigma_not_surjective I φ hs a ha hdim hinv)
    (fun w hw => finiteDimensional_adjoin I hdim w hw) w c hc hw

end FunctionField

/-! ## 5. Taylor expansion at the generic point (Hensel) -/

section Taylor

variable {L : Type*} [Field L] [Algebra K L]

/-- **Existence of the Taylor map.** For `t ∈ L` transcendental over `K` with `L / K(t)` finite
separable and `τ ∈ Z · L⟦Z⟧`, there is a `K`-algebra map `D : L → L⟦Z⟧` lifting the identity with
`D(t) = t + τ`.
Route: on `K(t)`, `g(t) ↦ g(t + τ)` (denominators have unit constant term); then extend along a
primitive element `L = K(t)(β)` (`Field.exists_primitive_element`) by a root of the transported
minimal polynomial lifting the simple root `β` (Hensel in the complete local ring `L⟦Z⟧`, via
`HenselianLocalRing` / Newton iteration), and `PowerBasis.lift`. Size M-L.

Statement fix (opus-wz-d2): `[IsAlgClosed K]` added. Without it the statement is false: for `t`
algebraic and separable over `K` with `t ∉ K` (e.g. `K = 𝔽_q(θ)`, `q` odd, `L = K(√θ)`,
`t = √θ`, `τ = Z`), `D(t)` would be a root of the minimal polynomial of `t` lifting the simple root
`t`, hence `D(t) = t`. The call site (`exists_linear_branch`) has `IsAlgClosed K` in scope.
Proof: `Aux2.exists_taylor_aux` (`InvariantCurvesAux2.lean`). -/
theorem exists_taylor [IsAlgClosed K] (t : L) (ht : t ∉ Set.range (algebraMap K L))
    [FiniteDimensional K⟮t⟯ L] [Algebra.IsSeparable K⟮t⟯ L] (τ : PowerSeries L)
    (hτ : PowerSeries.constantCoeff τ = 0) :
    ∃ D : L →ₐ[K] PowerSeries L, (∀ g, PowerSeries.constantCoeff (D g) = g) ∧
      D t = PowerSeries.C t + τ := by
  have htr : Transcendental K t := by
    intro halg
    apply ht
    exact minpoly.mem_range_of_degree_eq_one K t
      (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible halg.isIntegral))
  exact Aux2.exists_taylor_aux t htr τ hτ

/-- **Uniqueness of lifts.** Two ring maps `L → L⟦Z⟧` that agree on `K`, on `t` and modulo `Z`
coincide when `L / K(t)` is separable algebraic.
Route: they agree on `K(t)`. For `g ∈ L` with minimal polynomial `m` over `K(t)`, both images are
roots in `L⟦Z⟧` of the same transported polynomial and reduce to the same simple root `ρ(g)` of
`m^ρ` (`ρ = constantCoeff ∘ D₁`, a field embedding, preserves separability); simple roots lift
uniquely in `L⟦Z⟧` (`m(h₁) - m(h₂) = (h₁ - h₂) · u` with `u ≡ m'(ρ g) ≠ 0` a unit). Size M. -/
theorem taylor_unique (t : L) [Algebra.IsSeparable K⟮t⟯ L] (D₁ D₂ : L →+* PowerSeries L)
    (hK : ∀ k : K, D₁ (algebraMap K L k) = D₂ (algebraMap K L k)) (ht : D₁ t = D₂ t)
    (h0 : ∀ g, PowerSeries.constantCoeff (D₁ g) = PowerSeries.constantCoeff (D₂ g)) :
    D₁ = D₂ :=
  Aux2.taylor_unique_aux t D₁ D₂ hK ht h0

end Taylor

/-! ## 6. The exponential and Schröder rigidity -/

section Exp

open Classical in
/-- The exponential `e_φ(Z) = ∑_m c_m Z^{q^m}` as a power series over `K`. -/
def expSeries (φ : DrinfeldData Fq K) : PowerSeries K :=
  PowerSeries.mk fun m =>
    if h : ∃ k, m = Fintype.card Fq ^ k then φ.expCoeff (Nat.find h) else 0

/-! ### Additive power series (helpers for `aeval_expSeries`, opus-wz-d2) -/

open Classical in
/-- The additive power series `∑_m c_m Z^{Q^m}`. -/
def addSeries (Q : ℕ) (c : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun N => if h : ∃ k, N = Q ^ k then c (Nat.find h) else 0

theorem expSeries_eq_addSeries (φ : DrinfeldData Fq K) :
    expSeries φ = addSeries (Fintype.card Fq) φ.expCoeff := rfl

theorem coeff_addSeries_pow {Q : ℕ} (hQ : 2 ≤ Q) (c : ℕ → K) (n : ℕ) :
    PowerSeries.coeff (Q ^ n) (addSeries Q c) = c n := by
  classical
  have h : ∃ k, Q ^ n = Q ^ k := ⟨n, rfl⟩
  rw [addSeries, PowerSeries.coeff_mk, dif_pos h]
  congr 1
  exact (Nat.pow_right_injective hQ (Nat.find_spec h)).symm

theorem coeff_addSeries_of_ne {Q : ℕ} (c : ℕ → K) {N : ℕ} (hN : ∀ k, N ≠ Q ^ k) :
    PowerSeries.coeff N (addSeries Q c) = 0 := by
  classical
  rw [addSeries, PowerSeries.coeff_mk, dif_neg]
  rintro ⟨k, hk⟩
  exact hN k hk

/-- Two power series agree if they agree at all `Q`-powers and the second vanishes elsewhere,
the first as well. -/
theorem addSeries_ext {Q : ℕ} (f g : PowerSeries K)
    (hpow : ∀ n, PowerSeries.coeff (Q ^ n) f = PowerSeries.coeff (Q ^ n) g)
    (hf : ∀ N, (∀ k, N ≠ Q ^ k) → PowerSeries.coeff N f = 0)
    (hg : ∀ N, (∀ k, N ≠ Q ^ k) → PowerSeries.coeff N g = 0) : f = g := by
  ext N
  by_cases h : ∃ k, N = Q ^ k
  · obtain ⟨k, rfl⟩ := h
    exact hpow k
  · push_neg at h
    rw [hf N h, hg N h]

theorem rescale_addSeries {Q : ℕ} (hQ : 2 ≤ Q) (α : K) (c : ℕ → K) :
    PowerSeries.rescale α (addSeries Q c) = addSeries Q fun n => α ^ (Q ^ n) * c n := by
  refine addSeries_ext (Q := Q) _ _ (fun n => ?_) (fun N hN => ?_) (fun N hN => ?_)
  · rw [PowerSeries.coeff_rescale, coeff_addSeries_pow hQ, coeff_addSeries_pow hQ]
  · rw [PowerSeries.coeff_rescale, coeff_addSeries_of_ne _ hN, mul_zero]
  · rw [coeff_addSeries_of_ne _ hN]

/-- Frobenius on additive series: `(∑ c_n Z^{q^n})^{q^m} = ∑_{n ≥ m} c_{n-m}^{q^m} Z^{q^n}`. -/
theorem addSeries_pow (c : ℕ → K) (m : ℕ) :
    addSeries (Fintype.card Fq) c ^ (Fintype.card Fq ^ m) =
      addSeries (Fintype.card Fq) fun n =>
        if m ≤ n then c (n - m) ^ (Fintype.card Fq ^ m) else 0 := by
  set q := Fintype.card Fq with hqdef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  haveI : CharP K (ringChar Fq) := charP_K
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  set p := ringChar Fq
  have hqm : q ^ m = p ^ ((e : ℕ) * m) := by rw [hqdef, hq, ← pow_mul]
  have key := PowerSeries.map_iterateFrobenius_expand p hp.ne_zero
    (addSeries q c) ((e : ℕ) * m)
  have hcoef : ∀ N, PowerSeries.coeff N (PowerSeries.map (iterateFrobenius K p ((e : ℕ) * m))
      (PowerSeries.expand (p ^ ((e : ℕ) * m)) (pow_ne_zero _ hp.ne_zero) (addSeries q c))) =
      (if q ^ m ∣ N then PowerSeries.coeff (N / q ^ m) (addSeries q c) else 0) ^ (q ^ m) := by
    intro N
    rw [PowerSeries.coeff_map, PowerSeries.coeff_expand, iterateFrobenius_def, hqm]
  have key' : addSeries q c ^ (q ^ m) = PowerSeries.map (iterateFrobenius K p ((e : ℕ) * m))
      (PowerSeries.expand (p ^ ((e : ℕ) * m)) (pow_ne_zero _ hp.ne_zero) (addSeries q c)) := by
    rw [hqm]; exact key.symm
  rw [key']
  have hqm0 : q ^ m ≠ 0 := pow_ne_zero _ (by omega)
  refine addSeries_ext (Q := q) _ _ (fun n => ?_) (fun N hN => ?_) (fun N hN => ?_)
  · rw [hcoef, coeff_addSeries_pow hq2]
    by_cases hmn : m ≤ n
    · rw [if_pos (pow_dvd_pow q hmn), if_pos hmn, Nat.pow_div hmn (by omega),
        coeff_addSeries_pow hq2]
    · rw [if_neg, if_neg hmn, zero_pow hqm0]
      rw [Nat.pow_dvd_pow_iff_le_right (by omega)]
      exact hmn
  · rw [hcoef]
    split_ifs with hd
    · obtain ⟨M, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ (by omega), coeff_addSeries_of_ne, zero_pow hqm0]
      intro k hk
      exact hN (m + k) (by rw [hk, pow_add])
    · exact zero_pow hqm0
  · exact coeff_addSeries_of_ne _ hN

/-- Evaluation of an additive polynomial at an additive series is composition of coefficient
sequences. -/
theorem aeval_addPoly_addSeries (d c : ℕ → K) (M : ℕ) (hd : ∀ m, M ≤ m → d m = 0) :
    aeval (addSeries (Fintype.card Fq) c) (addPoly (Fintype.card Fq) d M) =
      addSeries (Fintype.card Fq) (addCompG (Fintype.card Fq) d c) := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  simp only [addPoly, map_sum, map_mul, aeval_C, map_pow, aeval_X, addSeries_pow]
  set q := Fintype.card Fq with hqdef
  refine addSeries_ext (Q := q) _ _ (fun n => ?_) (fun N hN => ?_) (fun N hN => ?_)
  · rw [map_sum, coeff_addSeries_pow hq2, addCompG]
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_C_mul,
      coeff_addSeries_pow hq2]
    have h1 : ∑ i ∈ Finset.range M, d i * (if i ≤ n then c (n - i) ^ q ^ i else 0) =
        ∑ i ∈ Finset.range (M + n + 1), d i * (if i ≤ n then c (n - i) ^ q ^ i else 0) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_
      rw [Finset.mem_range, not_lt] at hi
      rw [hd i hi, zero_mul]
    have h2 : ∑ i ∈ Finset.range (n + 1), d i * c (n - i) ^ q ^ i =
        ∑ i ∈ Finset.range (M + n + 1), d i * (if i ≤ n then c (n - i) ^ q ^ i else 0) := by
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n + 1 ≤ M + n + 1))]
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
      · intro i _ hi
        rw [Finset.mem_range, not_lt] at hi
        rw [if_neg (by omega), mul_zero]
    rw [h1, h2]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_C_mul,
      coeff_addSeries_of_ne _ hN, mul_zero]
  · exact coeff_addSeries_of_ne _ hN

/-- An additive polynomial is its additive series. -/
theorem coe_addPoly (d : ℕ → K) (M : ℕ) (hd : ∀ m, M ≤ m → d m = 0) :
    ((addPoly (Fintype.card Fq) d M : K[X]) : PowerSeries K) = addSeries (Fintype.card Fq) d := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  refine addSeries_ext (Q := Fintype.card Fq) _ _ (fun n => ?_) (fun N hN => ?_) (fun N hN => ?_)
  · rw [Polynomial.coeff_coe, coeff_addSeries_pow hq2, addPoly, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hn : n < M
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (Nat.pow_right_injective hq2 h).symm
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [hd n (not_lt.mp hn)]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [if_neg]
      intro h
      have := Nat.pow_right_injective hq2 h
      rw [Finset.mem_range] at hb
      omega
  · rw [Polynomial.coeff_coe, addPoly, finsetSum_coeff]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [coeff_C_mul_X_pow, if_neg (hN b)]
  · exact coeff_addSeries_of_ne _ hN

theorem theta_pow_sub_theta_ne_zero {N : ℕ} (hN : 2 ≤ N) :
    theta Fq K ^ N - theta Fq K ≠ 0 := by
  rw [theta, ← map_pow, ← map_sub, ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc Fq) K).injective,
    ← RatFunc.algebraMap_X, ← map_pow, ← map_sub,
    map_eq_zero_iff _ (IsFractionRing.injective (Polynomial Fq) (RatFunc Fq)), sub_eq_zero]
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_X_pow, natDegree_X] at this
  omega

/-- Coefficientwise functional equation `φ_T(e_φ(Z)) = e_φ(θ Z)`. -/
theorem addCompG_phiCoeffsG_expCoeff (φ : DrinfeldData Fq K) (hs : φ.s = 1) (n : ℕ) :
    addCompG (Fintype.card Fq) φ.phiCoeffsG φ.expCoeff n =
      theta Fq K ^ (Fintype.card Fq ^ n) * φ.expCoeff n := by
  have hQ : φ.Q0 = Fintype.card Fq := by rw [DrinfeldData.Q0, hs, pow_one]
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  cases n with
  | zero =>
    simp [addCompG, DrinfeldData.phiCoeffsG, DrinfeldData.expCoeff]
  | succ n =>
    have hrec : (theta Fq K ^ (Fintype.card Fq ^ (n + 1)) - theta Fq K) * φ.expCoeff (n + 1) =
        ∑ j ∈ Finset.range (min (n + 1) φ.r),
          φ.κ (j + 1) * φ.expCoeff (n - j) ^ (Fintype.card Fq ^ (j + 1)) := by
      have hne := theta_pow_sub_theta_ne_zero (Fq := Fq) (K := K)
        (N := Fintype.card Fq ^ (n + 1)) (le_trans hq2 (Nat.le_self_pow (by omega) _))
      conv_lhs => rw [DrinfeldData.expCoeff]
      rw [hQ] at *
      rw [mul_inv_cancel_left₀ hne]
    rw [addCompG, Finset.sum_range_succ']
    simp only [DrinfeldData.phiCoeffsG, Nat.succ_ne_zero, if_false, Nat.sub_zero,
      pow_zero, pow_one, if_true]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        φ.κ (i + 1) * φ.expCoeff (n + 1 - (i + 1)) ^ (Fintype.card Fq ^ (i + 1)) =
        ∑ j ∈ Finset.range (min (n + 1) φ.r),
          φ.κ (j + 1) * φ.expCoeff (n - j) ^ (Fintype.card Fq ^ (j + 1)) := by
      symm
      refine Finset.sum_subset (Finset.range_subset_range.mpr (min_le_left _ _)) ?_ |>.trans ?_
      · intro j hj hj'
        rw [Finset.mem_range] at hj hj'
        rw [φ.κ_supp (j + 1) (Or.inr (by omega)), zero_mul]
      · refine Finset.sum_congr rfl fun j _ => ?_
        congr 3
        omega
    rw [hsum, ← hrec]
    ring

theorem aeval_expSeries_T (φ : DrinfeldData Fq K) (hs : φ.s = 1) :
    aeval (expSeries φ) (addPoly (Fintype.card Fq) φ.phiCoeffsG (φ.r + 1)) =
      PowerSeries.rescale (theta Fq K) (expSeries φ) := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  rw [expSeries_eq_addSeries, aeval_addPoly_addSeries _ _ _
    (fun m hm => phiCoeffsG_eq_zero_of_lt φ (by omega)), rescale_addSeries hq2]
  congr 1
  funext n
  exact addCompG_phiCoeffsG_expCoeff φ hs n

/-- Composition of additive polynomials is composition of coefficient sequences. -/
theorem addPoly_addCompG (d A : ℕ → K) (M N N' : ℕ) (hd : ∀ m, M ≤ m → d m = 0)
    (hA : ∀ m, N ≤ m → A m = 0)
    (hdA : ∀ m, N' ≤ m → addCompG (Fintype.card Fq) d A m = 0) :
    addPoly (Fintype.card Fq) (addCompG (Fintype.card Fq) d A) N' =
      (addPoly (Fintype.card Fq) d M).comp (addPoly (Fintype.card Fq) A N) := by
  apply Polynomial.coe_injective
  rw [coe_addPoly _ _ hdA, comp_eq_aeval, ← aeval_addPoly_addSeries d A M hd, ← coe_addPoly A N hA]
  have := Polynomial.aeval_algHom_apply (Polynomial.coeToPowerSeries.algHom K)
    (addPoly (Fintype.card Fq) A N) (addPoly (Fintype.card Fq) d M)
  simpa using this

theorem aeval_rescale_D2 (P : K[X]) (c : K) (e : PowerSeries K) :
    aeval (PowerSeries.rescale c e) P = PowerSeries.rescale c (aeval e P) :=
  Polynomial.aeval_algHom_apply
    ({ PowerSeries.rescale c with
      commutes' := fun r => by
        ext m
        simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
        split_ifs with h <;> simp [h] } : PowerSeries K →ₐ[K] PowerSeries K) e P

/-- `φ_{T^k}(e_φ(Z)) = e_φ(θ^k Z)`. -/
theorem aeval_expSeries_iter (φ : DrinfeldData Fq K) (hs : φ.s = 1) (k : ℕ) :
    aeval (expSeries φ) (addPoly (Fintype.card Fq) (addCompPowG (Fintype.card Fq) φ.phiCoeffsG k)
      (k * φ.r + 1)) = PowerSeries.rescale (theta Fq K ^ k) (expSeries φ) := by
  have hD : ∀ m, φ.r < m → φ.phiCoeffsG m = 0 := fun m hm => phiCoeffsG_eq_zero_of_lt φ hm
  have hvan : ∀ j m, j * φ.r + 1 ≤ m → addCompPowG (Fintype.card Fq) φ.phiCoeffsG j m = 0 :=
    fun j m hm => addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ φ.r hD j m (by omega)
  induction k with
  | zero =>
    simp [addPoly, addCompPowG, addIdG, PowerSeries.rescale_one]
  | succ k ih =>
    rw [show addCompPowG (Fintype.card Fq) φ.phiCoeffsG (k + 1) =
        addCompG (Fintype.card Fq) φ.phiCoeffsG (addCompPowG (Fintype.card Fq) φ.phiCoeffsG k)
        from rfl]
    rw [addPoly_addCompG _ _ (φ.r + 1) (k * φ.r + 1) _ (fun m hm => hD m (by omega))
      (hvan k) (hvan (k + 1)), Polynomial.aeval_comp, ih, aeval_rescale_D2,
      aeval_expSeries_T φ hs, PowerSeries.rescale_rescale, pow_succ, mul_comm]

theorem addPoly_mono (d : ℕ → K) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (hd : ∀ m, N₁ ≤ m → d m = 0) :
    addPoly (Fintype.card Fq) d N₂ = addPoly (Fintype.card Fq) d N₁ := by
  rw [addPoly, addPoly]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr h) fun m _ hm => ?_
  rw [Finset.mem_range, not_lt] at hm
  rw [hd m hm, C_0, zero_mul]

/-- **Functional equation** `φ_a(e_φ(Z)) = e_φ(a(θ) Z)` of formal power series over `K`.
Route: the coefficient recursion `(θ^{q^n} - θ) c_n = ∑ κ_j c_{n-j}^{q^j}` gives
`φ_T ∘ e = e ∘ θ` as additive series (the private `phiCoeffs_expCoeff_functional` of
`DenisAxSchanuel/Drinfeld/Basic.lean` is the same computation), iterate over `T^k` and sum over
the coefficients of `a`; additive series compose like power series in characteristic `p`. Size M. -/
theorem aeval_expSeries (φ : DrinfeldData Fq K) (hs : φ.s = 1) (a : Polynomial Fq) :
    aeval (expSeries φ) (phiAPoly φ a) = PowerSeries.rescale (alpha a) (expSeries φ) := by
  classical
  set b : ℕ → K := fun k => algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k))
    with hb
  have hD : ∀ m, φ.r < m → φ.phiCoeffsG m = 0 := fun m hm => phiCoeffsG_eq_zero_of_lt φ hm
  have hvan : ∀ j m, j * φ.r + 1 ≤ m → addCompPowG (Fintype.card Fq) φ.phiCoeffsG j m = 0 :=
    fun j m hm => addCompPowG_eq_zero_of_lt _ Fintype.card_pos _ φ.r hD j m (by omega)
  -- `φ_a = ∑ b_k φ_T^{∘k}`
  have hpoly : phiAPoly φ a = ∑ k ∈ a.support,
      C (b k) * addPoly (Fintype.card Fq) (addCompPowG (Fintype.card Fq) φ.phiCoeffsG k) (k * φ.r + 1) := by
    rw [phiAPoly, addPoly]
    simp only [phiAG, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ a.natDegree := le_natDegree_of_mem_supp k hk
    rw [← addPoly_mono _ (by nlinarith : k * φ.r + 1 ≤ a.natDegree * φ.r + 1) (hvan k), addPoly,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, mul_assoc]
  have hα : (alpha a : K) = ∑ k ∈ a.support, b k * theta Fq K ^ k := by
    rw [← phiAG_zero φ a, phiAG]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [addCompPowG_zero]
    rfl
  rw [hpoly, map_sum]
  simp only [map_mul, aeval_C, aeval_expSeries_iter φ hs]
  haveI : CharP K (ringChar Fq) := charP_K
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  obtain ⟨e, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  haveI : Fact (Nat.Prime (ringChar Fq)) := ⟨hp⟩
  refine addSeries_ext (Q := Fintype.card Fq) _ _ (fun n => ?_) (fun N hN => ?_) (fun N hN => ?_)
  · rw [map_sum, PowerSeries.coeff_rescale, hα]
    simp only [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale]
    rw [show Fintype.card Fq ^ n = ringChar Fq ^ ((e : ℕ) * n) by rw [hq, pow_mul], sum_pow_char_pow,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, mul_assoc]
    congr 1
    rw [hb]
    simp only
    rw [← map_pow, ← map_pow, show ringChar Fq ^ ((e : ℕ) * n) = Fintype.card Fq ^ n by
      rw [hq, pow_mul], FiniteField.pow_card_pow]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      expSeries_eq_addSeries, coeff_addSeries_of_ne _ hN, mul_zero, mul_zero]
  · rw [PowerSeries.coeff_rescale, expSeries_eq_addSeries, coeff_addSeries_of_ne _ hN, mul_zero]


theorem constantCoeff_expSeries (φ : DrinfeldData Fq K) :
    PowerSeries.constantCoeff (expSeries φ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expSeries, PowerSeries.coeff_mk,
    dif_neg]
  rintro ⟨k, hk⟩
  exact (pow_pos Fintype.card_pos k).ne' hk.symm

theorem coeff_one_expSeries (φ : DrinfeldData Fq K) :
    PowerSeries.coeff 1 (expSeries φ) = 1 := by
  have h : ∃ k, 1 = Fintype.card Fq ^ k := ⟨0, by simp⟩
  rw [expSeries, PowerSeries.coeff_mk, dif_pos h]
  have : Nat.find h = 0 := by
    rw [Nat.find_eq_zero]; simp
  rw [this]
  simp [DrinfeldData.expCoeff]

/-! ### Power-series helpers -/

section PSHelpers

variable {L : Type*} [Field L] [Algebra K L]

theorem constantCoeff_rescale' (a : L) (f : PowerSeries L) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem rescale_C' (a x : L) : PowerSeries.rescale a (PowerSeries.C x) = PowerSeries.C x := by
  ext m
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h <;> simp [h]

/-- `PowerSeries.map (algebraMap K L)` as a `K`-algebra map. -/
def mapAlg : PowerSeries K →ₐ[K] PowerSeries L :=
  { PowerSeries.map (algebraMap K L) with
    commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }

theorem aeval_map_algebraMap (P : K[X]) (e : PowerSeries K) :
    aeval (PowerSeries.map (algebraMap K L) e) P = PowerSeries.map (algebraMap K L) (aeval e P) :=
  Polynomial.aeval_algHom_apply (mapAlg (K := K) (L := L)) e P

/-- `PowerSeries.rescale c` as a `K`-algebra map. -/
def rescaleAlg (c : K) : PowerSeries K →ₐ[K] PowerSeries K :=
  { PowerSeries.rescale c with
    commutes' := fun r => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply]
      exact rescale_C' c r }

theorem aeval_rescale (P : K[X]) (c : K) (e : PowerSeries K) :
    aeval (PowerSeries.rescale c e) P = PowerSeries.rescale c (aeval e P) :=
  Polynomial.aeval_algHom_apply (rescaleAlg c) e P

theorem map_sigma_map_algebraMap (σ : L →ₐ[K] L) (e : PowerSeries K) :
    PowerSeries.map σ.toRingHom (PowerSeries.map (algebraMap K L) e) =
      PowerSeries.map (algebraMap K L) e := by
  ext m
  simp [PowerSeries.coeff_map]

theorem rescale_map_algebraMap (α : K) (e : PowerSeries K) :
    PowerSeries.rescale (algebraMap K L α) (PowerSeries.map (algebraMap K L) e) =
      PowerSeries.map (algebraMap K L) (PowerSeries.rescale α e) := by
  ext m
  simp [PowerSeries.coeff_map, PowerSeries.coeff_rescale]

/-- If `X^k ∣ H` with `k ≥ 1` and `P(0) = 0`, the `Z^k`-coefficient of `P(H)` is `P'(0) h_k`. -/
theorem coeff_aeval_of_dvd (P : K[X]) (hP0 : P.coeff 0 = 0) (H : PowerSeries L) (k : ℕ)
    (hk : 1 ≤ k) (hdvd : (PowerSeries.X : PowerSeries L) ^ k ∣ H) :
    PowerSeries.coeff k (aeval H P) = P.coeff 1 • PowerSeries.coeff k H := by
  obtain ⟨H', hH'⟩ := hdvd
  rw [aeval_eq_sum_range' (n := P.natDegree + 2) (by omega), map_sum,
    Finset.sum_eq_single 1]
  · rw [pow_one, PowerSeries.coeff_smul]
  · intro i _ hi
    rcases Nat.lt_or_ge i 1 with hi0 | hi2
    · have : i = 0 := by omega
      subst this
      simp [hP0]
    · have hi2 : 2 ≤ i := by omega
      rw [PowerSeries.coeff_smul, hH', mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul',
        if_neg (by nlinarith), smul_zero]
  · intro h; simp at h

/-- `PowerSeries.map f` as a `K`-algebra map, for a `K`-algebra map `f`. -/
def psMap {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) : PowerSeries A →ₐ[K] PowerSeries B :=
  { PowerSeries.map f.toRingHom with
    commutes' := fun r => by simp [PowerSeries.algebraMap_apply] }

theorem psMap_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (u : PowerSeries A) : psMap f u = PowerSeries.map f.toRingHom u := rfl

end PSHelpers

/-- **Schröder rigidity** (step 4). Let `σ` be a `K`-embedding of `L` whose semi-invariants are
constant, `α ∈ K` not a root of unity, and `P = αX + (higher terms)` additive on `L⟦Z⟧`. Two
solutions `F, G ∈ Z L⟦Z⟧` of `(σF)(αZ) = P(F(Z))` with the same linear coefficient coincide.
Proof: if `H = F - G ∈ Z^k L⟦Z⟧`, `k ≥ 2`, the coefficient of `Z^k` gives
`α^k σ(h_k) = α h_k`, so `h_k ∈ K` and `(α^{k-1} - 1) h_k = 0`. -/
theorem schroeder_rigidity {L : Type*} [Field L] [Algebra K L] (σ : L →ₐ[K] L)
    (hsemi : ∀ (w : L) (c : K), c ≠ 0 → σ w = algebraMap K L c * w →
      w ∈ Set.range (algebraMap K L))
    (α : K) (hα0 : α ≠ 0) (hα : ∀ k : ℕ, 0 < k → α ^ k ≠ 1)
    (P : K[X]) (hP0 : P.coeff 0 = 0) (hP1 : P.coeff 1 = α)
    (hsub : ∀ f g : PowerSeries L, aeval (f - g) P = aeval f P - aeval g P)
    (F G : PowerSeries L) (hF0 : PowerSeries.constantCoeff F = 0)
    (hG0 : PowerSeries.constantCoeff G = 0) (h1 : PowerSeries.coeff 1 F = PowerSeries.coeff 1 G)
    (hF : PowerSeries.rescale (algebraMap K L α) (PowerSeries.map σ.toRingHom F) = aeval F P)
    (hG : PowerSeries.rescale (algebraMap K L α) (PowerSeries.map σ.toRingHom G) = aeval G P) :
    F = G := by
  set H := F - G with hH
  have hEq : PowerSeries.rescale (algebraMap K L α) (PowerSeries.map σ.toRingHom H) =
      aeval H P := by
    rw [hH, map_sub, map_sub, hF, hG, hsub]
  suffices h : ∀ k, ∀ m < k, PowerSeries.coeff m H = 0 by
    rw [← sub_eq_zero]
    ext m
    have := h (m + 1) m (Nat.lt_succ_self m)
    rw [hH, map_sub] at this
    simpa using this
  intro k
  induction k with
  | zero => intro m hm; omega
  | succ k ih =>
    intro m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
    · exact ih m hm
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · interval_cases m
      · rw [hH, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, hG0, sub_zero]
      · simp [hH, h1]
    -- `X^m ∣ H`
    obtain ⟨H', hH'⟩ : (PowerSeries.X : PowerSeries L) ^ m ∣ H :=
      PowerSeries.X_pow_dvd_iff.mpr ih
    have hcoef := congrArg (PowerSeries.coeff m) hEq
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, aeval_eq_sum_range,
      map_sum] at hcoef
    have hsum : ∑ i ∈ Finset.range (P.natDegree + 1), PowerSeries.coeff m (P.coeff i • H ^ i) =
        α • PowerSeries.coeff m H := by
      have hdeg : 1 < P.natDegree + 1 := by
        have : P.natDegree ≠ 0 := by
          intro h0
          have := Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (n := 1) (by omega)
          rw [hP1] at this
          exact hα0 this
        omega
      rw [Finset.sum_eq_single 1]
      · simp [hP1]
      · intro i _ hi
        rcases Nat.lt_or_ge i 1 with hi0 | hi2
        · have : i = 0 := by omega
          subst this
          simp [hP0]
        · have hi2 : 2 ≤ i := by omega
          rw [PowerSeries.coeff_smul, hH', mul_pow, ← pow_mul, PowerSeries.coeff_X_pow_mul',
            if_neg (by nlinarith), smul_zero]
      · intro h; simp at h; omega
    rw [hsum] at hcoef
    -- `α^m σ(h_m) = α h_m`
    set h := PowerSeries.coeff m H
    have hσ : σ h = algebraMap K L ((α ^ (m - 1))⁻¹) * h := by
      have hαm : (algebraMap K L α) ^ m = algebraMap K L α * algebraMap K L (α ^ (m - 1)) := by
        rw [← map_pow, ← map_mul, ← pow_succ']
        congr 2
        omega
      have hαne : algebraMap K L (α ^ (m - 1)) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (pow_ne_zero _ hα0)
      have hα1 : algebraMap K L α ≠ 0 := (_root_.map_ne_zero _).mpr hα0
      rw [hαm, Algebra.smul_def] at hcoef
      rw [map_inv₀]
      field_simp
      have := hcoef
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      apply mul_left_cancel₀ hα1
      linear_combination this
    obtain ⟨c, hc⟩ := hsemi h _ (inv_ne_zero (pow_ne_zero _ hα0)) hσ
    rw [← hc, AlgHom.commutes, ← map_mul] at hσ
    have hc' := (algebraMap K L).injective hσ
    have hne : (α ^ (m - 1))⁻¹ ≠ 1 := by
      rw [Ne, inv_eq_one]
      exact hα (m - 1) (by omega)
    have : c = 0 := by
      by_contra hc0
      exact hne (mul_right_cancel₀ hc0 (hc'.symm.trans (one_mul c).symm))
    rw [← hc, this, map_zero]

end Exp

/-! ## 7. The linear branch at the generic point and going down -/

section Branch

variable [IsAlgClosed K] {n : ℕ}

/-- The formal curve `Z ↦ e_G(cZ) = (e_{φ_i}(c_i Z))_i` over `K`. -/
def branch (φ : Fin n → DrinfeldData Fq K) (c : Fin n → K) : Fin n → PowerSeries K :=
  fun i => PowerSeries.rescale (c i) (expSeries (φ i))

/-- The ideal `J = {h : h(e_G(cZ)) = 0}` of the Zariski closure `B` of the formal curve. -/
def branchIdeal (φ : Fin n → DrinfeldData Fq K) (c : Fin n → K) :
    Ideal (MvPolynomial (Fin n) K) :=
  RingHom.ker (MvPolynomial.aeval (branch φ c)).toRingHom

instance branchIdeal_isPrime (φ : Fin n → DrinfeldData Fq K) (c : Fin n → K) :
    (branchIdeal φ c).IsPrime :=
  RingHom.ker_isPrime _

set_option synthInstance.maxHeartbeats 200000 in
/-- **The linear branch** (steps 2-4). There are constants `c_i ∈ K`, `c_j = 1`, and a Taylor map
`D : L → L⟦Z⟧` lifting the identity with `D(y_i) = y_i + e_{φ_i}(c_i Z)` for every `i`.
Route: `exists_separating_gen` gives `j`; `exists_taylor` with `τ = e_{φ_j}(Z)` gives `D`;
`taylor_unique` applied to `g ↦ (σ D g)(αZ)` and `D ∘ σ` (they agree on `y_j` by
`aeval_expSeries`, `aeval_phiAPoly_add`, `sigma_gen`) yields the Schröder equation for
`F_i = D(y_i) - y_i`; its linear coefficient `c_i` is `σ`-fixed, hence in `K`
(`semiinv_mem_range`), and `schroeder_rigidity` with `G_i = e_{φ_i}(c_i Z)` (a solution by
`aeval_expSeries`) gives `F_i = G_i`. Size M (wiring only). -/
theorem exists_linear_branch (φ : Fin n → DrinfeldData Fq K) (hs : ∀ i, (φ i).s = 1)
    (a : Polynomial Fq) (ha : 0 < a.natDegree)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (hdim : ringKrullDim (Coord I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    ∃ c : Fin n → K, (∃ j, c j = 1) ∧ ∃ D : FunField I →ₐ[K] PowerSeries (FunField I),
      (∀ g, PowerSeries.constantCoeff (D g) = g) ∧
      ∀ i, D (gen I i) = PowerSeries.C (gen I i) +
        PowerSeries.map (algebraMap K (FunField I)) (branch φ c i) := by
  classical
  haveI : CharP K (ringChar Fq) := charP_K
  haveI : CharP (FunField I) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap K (FunField I)).injective _
  haveI : CharP (PowerSeries (FunField I)) (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap (FunField I) (PowerSeries (FunField I))).injective _
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨j, hjK, hjsep⟩ := exists_separating_gen I hdim
  haveI : FiniteDimensional K⟮gen I j⟯ (FunField I) := finiteDimensional_adjoin I hdim (gen I j) hjK
  set σ := sigma I φ a ha hdim hinv with hσdef
  set α : K := alpha a with hαdef
  set R := PowerSeries.rescale (algebraMap K (FunField I) α) with hR
  set Mσ := PowerSeries.map σ.toRingHom with hMσ
  set τ : PowerSeries (FunField I) :=
    PowerSeries.map (algebraMap K (FunField I)) (expSeries (φ j)) with hτdef
  have hτ : PowerSeries.constantCoeff τ = 0 := by
    rw [hτdef]
    show algebraMap K (FunField I) (PowerSeries.constantCoeff (expSeries (φ j))) = 0
    rw [constantCoeff_expSeries, map_zero]
  obtain ⟨D, hD0, hDt⟩ := exists_taylor (gen I j) hjK τ hτ
  -- the two lifts of `σ`
  set H₁ : FunField I →+* PowerSeries (FunField I) := (R.comp Mσ).comp D.toRingHom with hH₁def
  set H₂ : FunField I →+* PowerSeries (FunField I) := D.toRingHom.comp σ.toRingHom with hH₂def
  have hσgen : ∀ i, σ (gen I i) = aeval (gen I i) (phiAPoly (φ i) a) :=
    sigma_gen I φ a ha hdim hinv
  have hH₂ : ∀ i, H₂ (gen I i) = aeval (D (gen I i)) (phiAPoly (φ i) a) := by
    intro i
    show D (σ (gen I i)) = _
    rw [hσgen, Polynomial.aeval_algHom_apply]
  have hCaeval : ∀ (x : FunField I) (P : K[X]),
      aeval (PowerSeries.C x) P = PowerSeries.C (aeval x P) := by
    intro x P
    simpa using Polynomial.aeval_algebraMap_apply (A := FunField I)
      (B := PowerSeries (FunField I)) x P
  have hH₁C : ∀ x : FunField I, R (Mσ (PowerSeries.C x)) = PowerSeries.C (σ x) := by
    intro x
    rw [hMσ, PowerSeries.map_C, hR, rescale_C']
    rfl
  have hHeq : H₁ = H₂ := by
    refine taylor_unique (K := K) (gen I j) H₁ H₂ ?_ ?_ ?_
    · intro k
      show R (Mσ (D (algebraMap K (FunField I) k))) = D (σ (algebraMap K (FunField I) k))
      have hDK : D (algebraMap K (FunField I) k) = PowerSeries.C (algebraMap K (FunField I) k) := by
        rw [AlgHom.commutes, PowerSeries.algebraMap_apply]
      rw [AlgHom.commutes σ, hDK, hH₁C, AlgHom.commutes σ]
    · show R (Mσ (D (gen I j))) = H₂ (gen I j)
      rw [hH₂, hDt, map_add Mσ, map_add R, hH₁C, aeval_phiAPoly_add, hCaeval, ← hσgen, hτdef,
        hMσ, map_sigma_map_algebraMap, hR, rescale_map_algebraMap, aeval_map_algebraMap,
        aeval_expSeries (φ j) (hs j)]
    · intro g
      show PowerSeries.constantCoeff (R (Mσ (D g))) = PowerSeries.constantCoeff (D (σ g))
      rw [hR, constantCoeff_rescale', hD0]
      show σ (PowerSeries.constantCoeff (D g)) = σ g
      rw [hD0]
  -- the Schröder equation for `F_i = D(y_i) - y_i`
  set F : Fin n → PowerSeries (FunField I) :=
    fun i => D (gen I i) - PowerSeries.C (gen I i) with hFdef
  have hF0 : ∀ i, PowerSeries.constantCoeff (F i) = 0 := by
    intro i
    simp [hFdef, hD0]
  have hDF : ∀ i, D (gen I i) = PowerSeries.C (gen I i) + F i := by
    intro i
    simp [hFdef]
  have hFeq : ∀ i, R (Mσ (F i)) = aeval (F i) (phiAPoly (φ i) a) := by
    intro i
    have h : H₁ (gen I i) = H₂ (gen I i) := by rw [hHeq]
    change R (Mσ (D (gen I i))) = H₂ (gen I i) at h
    rw [hH₂, hDF, map_add Mσ, map_add R, hH₁C, aeval_phiAPoly_add, hCaeval, ← hσgen] at h
    exact add_left_cancel h
  -- the linear coefficients are constants
  have hsemi := semiinv_mem_range I φ hs a ha hdim hinv
  have hdvd : ∀ i, (PowerSeries.X : PowerSeries (FunField I)) ^ 1 ∣ F i := fun i =>
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
      interval_cases m
      simpa using hF0 i
  have hlin : ∀ i, ∃ c : K, algebraMap K (FunField I) c = PowerSeries.coeff 1 (F i) := by
    intro i
    have h := congrArg (PowerSeries.coeff 1) (hFeq i)
    rw [coeff_aeval_of_dvd _ (phiAPoly_coeff_zero _ _) _ 1 le_rfl (hdvd i), phiAPoly_coeff_one,
      hR, PowerSeries.coeff_rescale, hMσ, PowerSeries.coeff_map, pow_one,
      Algebra.smul_def] at h
    have h' : σ (PowerSeries.coeff 1 (F i)) =
        algebraMap K (FunField I) 1 * PowerSeries.coeff 1 (F i) := by
      rw [map_one, one_mul]
      exact mul_left_cancel₀ ((_root_.map_ne_zero _).mpr (alpha_ne_zero ha0)) h
    exact hsemi _ 1 one_ne_zero h'
  choose c hc using hlin
  refine ⟨c, ⟨j, ?_⟩, D, hD0, fun i => ?_⟩
  · apply (algebraMap K (FunField I)).injective
    rw [hc j, map_one, hFdef]
    simp only [map_sub, PowerSeries.coeff_C, one_ne_zero, if_false, sub_zero, hDt, map_add,
      add_zero, zero_add, hτdef, PowerSeries.coeff_map, coeff_one_expSeries, map_one]
  · set G : PowerSeries (FunField I) :=
      PowerSeries.map (algebraMap K (FunField I)) (branch φ c i) with hGdef
    have hG0 : PowerSeries.constantCoeff G = 0 := by
      rw [hGdef]
      show algebraMap K (FunField I) (PowerSeries.constantCoeff (branch φ c i)) = 0
      rw [branch, constantCoeff_rescale', constantCoeff_expSeries, map_zero]
    have hG1 : PowerSeries.coeff 1 (F i) = PowerSeries.coeff 1 G := by
      rw [← hc i, hGdef, PowerSeries.coeff_map, branch, PowerSeries.coeff_rescale,
        coeff_one_expSeries, pow_one, mul_one]
    have hGeq : R (Mσ G) = aeval G (phiAPoly (φ i) a) := by
      rw [hGdef, hMσ, map_sigma_map_algebraMap, hR, rescale_map_algebraMap,
        aeval_map_algebraMap, branch, aeval_rescale, aeval_expSeries (φ i) (hs i),
        PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, mul_comm]
    have hFG := schroeder_rigidity σ hsemi α (alpha_ne_zero ha0)
      (fun k hk => alpha_pow_ne_one ha hk) (phiAPoly (φ i) a) (phiAPoly_coeff_zero _ _)
      (phiAPoly_coeff_one _ _) (fun f g => aeval_phiAPoly_sub _ _ f g) (F i) G (hF0 i) hG0 hG1
      (hFeq i) hGeq
    rw [hDF, hFG]

/-- **Going down to `K[Y]`** (step 5, first half). If such a `D` exists, then for `g ∈ I` and
every point `x ∈ V`, `g(x + e_G(cZ)) = 0` in `K⟦Z⟧`.
Route: `D(g(y)) = g(y + e_G(cZ)) = 0` in `L⟦Z⟧`; the `Z^k`-coefficient of `g(Y + e_G(cZ))` is a
polynomial `g_k ∈ K[Y]` with `g_k(y) = 0`, i.e. `g_k ∈ I` (`K[V] ↪ L`), so `g_k(x) = 0`. Size S-M. -/
theorem translate_mem (φ : Fin n → DrinfeldData Fq K) (I : Ideal (MvPolynomial (Fin n) K))
    [I.IsPrime] (c : Fin n → K) (D : FunField I →ₐ[K] PowerSeries (FunField I))
    (hD : ∀ i, D (gen I i) = PowerSeries.C (gen I i) +
      PowerSeries.map (algebraMap K (FunField I)) (branch φ c i))
    {g : MvPolynomial (Fin n) K} (hg : g ∈ I) {x : Fin n → K}
    (hx : x ∈ MvPolynomial.zeroLocus K I) :
    MvPolynomial.aeval (fun i => PowerSeries.C (x i) + branch φ c i) g = 0 := by
  classical
  let toL : MvPolynomial (Fin n) K →ₐ[K] FunField I :=
    (IsScalarTower.toAlgHom K (Coord I) (FunField I)).comp (Ideal.Quotient.mkₐ K I)
  let Ψ : MvPolynomial (Fin n) K →ₐ[K] PowerSeries (MvPolynomial (Fin n) K) :=
    MvPolynomial.aeval fun i => PowerSeries.C (MvPolynomial.X i) +
      PowerSeries.map (algebraMap K (MvPolynomial (Fin n) K)) (branch φ c i)
  -- (a) the coefficients of `Ψ g` lie in `I`
  have hgenL : gen I = fun i => toL (MvPolynomial.X i) := rfl
  have hgL : MvPolynomial.aeval (gen I) g = 0 := by
    rw [hgenL, show (fun i => toL (MvPolynomial.X i)) = toL ∘ MvPolynomial.X from rfl,
      ← MvPolynomial.aeval_unique]
    show algebraMap (Coord I) (FunField I) (Ideal.Quotient.mk I g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero]
  have hA : psMap toL (Ψ g) = 0 := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hfun : (fun i => psMap toL (PowerSeries.C (MvPolynomial.X i) +
        PowerSeries.map (algebraMap K (MvPolynomial (Fin n) K)) (branch φ c i))) =
        fun i => D (gen I i) := by
      funext i
      rw [hD, map_add, psMap_apply, psMap_apply, PowerSeries.map_C]
      congr 1
    rw [hfun, show (MvPolynomial.aeval fun i => D (gen I i)) =
      D.comp (MvPolynomial.aeval (gen I)) from (MvPolynomial.comp_aeval _ _).symm,
      AlgHom.comp_apply, hgL, map_zero]
  have hcoef : ∀ m, PowerSeries.coeff m (Ψ g) ∈ I := by
    intro m
    have h := congrArg (PowerSeries.coeff m) hA
    rw [psMap_apply, PowerSeries.coeff_map, map_zero] at h
    have h' : algebraMap (Coord I) (FunField I)
        (Ideal.Quotient.mk I (PowerSeries.coeff m (Ψ g))) = 0 := h
    rw [← map_zero (algebraMap (Coord I) (FunField I))] at h'
    exact Ideal.Quotient.eq_zero_iff_mem.mp (IsFractionRing.injective _ (FunField I) h')
  -- (b) evaluate at `x`
  have hB : psMap (MvPolynomial.aeval x) (Ψ g) =
      MvPolynomial.aeval (fun i => PowerSeries.C (x i) + branch φ c i) g := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun f => MvPolynomial.aeval f g) (funext fun i => ?_)
    rw [map_add, psMap_apply, psMap_apply, PowerSeries.map_C]
    congr 1
    · simp
    · ext m
      simp [PowerSeries.coeff_map]
  rw [← hB]
  ext m
  rw [psMap_apply, PowerSeries.coeff_map, map_zero]
  exact hx _ (hcoef m)

/-- The translation `g(Y) ↦ g(Y + x)` of `K[Y]`. -/
def translHom (x : Fin n → K) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C (x i)

theorem aeval_translHom {A : Type*} [CommRing A] [Algebra K A] (x : Fin n → K) (y : Fin n → A)
    (g : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval y (translHom x g) =
      MvPolynomial.aeval (fun i => y i + algebraMap K A (x i)) g := by
  rw [translHom, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => MvPolynomial.aeval f g) (funext fun i => ?_)
  simp

theorem translHom_translHom (x : Fin n → K) (g : MvPolynomial (Fin n) K) :
    translHom x (translHom (-x) g) = g := by
  have : (translHom x).comp (translHom (-x)) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translHom]
  exact congrArg (fun f : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K => f g) this

theorem translHom_surjective (x : Fin n → K) : Function.Surjective (translHom x) :=
  fun g => ⟨translHom (-x) g, translHom_translHom x g⟩

/-- `Z(comap T_x J) = x + Z(J)`. -/
theorem zeroLocus_comap_translHom (x : Fin n → K) (J : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.zeroLocus K (J.comap (translHom x)) =
      (fun b => x + b) '' MvPolynomial.zeroLocus K J := by
  ext y
  constructor
  · intro hy
    refine ⟨y - x, fun h hh => ?_, by simp⟩
    have hg : translHom (-x) h ∈ J.comap (translHom x) := by
      rw [Ideal.mem_comap, translHom_translHom]; exact hh
    have := hy _ hg
    rw [aeval_translHom, show (fun i => y i + algebraMap K K ((-x) i)) = y - x from
      funext fun i => by simp [sub_eq_add_neg]] at this
    exact this
  · rintro ⟨b, hb, rfl⟩ g hg
    have := hb _ (Ideal.mem_comap.mp hg)
    rw [aeval_translHom, show (fun i => b i + algebraMap K K (x i)) = x + b from
      funext fun i => by simp [add_comm]] at this
    exact this

/-- **`V = x + B` for every `x ∈ V`** (step 5, second half). Route: `translate_mem` gives
`Y ↦ g(x + Y)` in `J` for `g ∈ I`, so `x + B ⊆ V`, i.e. `I ⊆ J_x` (translate of `J`, prime).
`J_x` is not maximal: `y_j - x_j` is not constant modulo `J_x` because `e_{φ_j}(Z)` is not
constant (`coeff_one_expSeries`, `c_j = 1`). If `I ≠ J_x` then `J_x` is maximal by
`isMaximal_of_lt`, a contradiction. Hence `I = J_x` and the zero loci agree. Size M. -/
theorem zeroLocus_eq_image_add (φ : Fin n → DrinfeldData Fq K)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (hdim : ringKrullDim (Coord I) = 1)
    (c : Fin n → K) (hc : ∃ j, c j = 1)
    (htr : ∀ g ∈ I, ∀ x ∈ MvPolynomial.zeroLocus K I,
      MvPolynomial.aeval (fun i => PowerSeries.C (x i) + branch φ c i) g = 0)
    {x : Fin n → K} (hx : x ∈ MvPolynomial.zeroLocus K I) :
    MvPolynomial.zeroLocus K I =
      (fun b => x + b) '' MvPolynomial.zeroLocus K (branchIdeal φ c) := by
  set J := branchIdeal φ c
  set J' := J.comap (translHom x) with hJ'
  have hIJ : I ≤ J' := by
    intro g hg
    rw [hJ', Ideal.mem_comap]
    show MvPolynomial.aeval (branch φ c) (translHom x g) = 0
    rw [aeval_translHom, show (fun i => branch φ c i + algebraMap K (PowerSeries K) (x i)) =
      fun i => PowerSeries.C (x i) + branch φ c i from funext fun i => by
        rw [add_comm, PowerSeries.algebraMap_apply]; rfl]
    exact htr g hg x hx
  rw [← zeroLocus_comap_translHom]
  rcases eq_or_lt_of_le hIJ with h | h
  · rw [h]
  exfalso
  haveI : J'.IsPrime := Ideal.comap_isPrime _ _
  have hmax : J'.IsMaximal := isMaximal_of_lt I hdim J' h
  have hJmax : J.IsMaximal := by
    have hJ : J = J'.comap (translHom (-x)) := by
      ext g
      rw [hJ', Ideal.mem_comap, Ideal.mem_comap, translHom_translHom]
    rw [hJ]
    exact Ideal.comap_isMaximal_of_surjective _ (translHom_surjective (-x))
  obtain ⟨z, hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hJmax
  obtain ⟨j, hj⟩ := hc
  have hmem : MvPolynomial.X j - MvPolynomial.C (z j) ∈ J := by
    rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have h0 : MvPolynomial.aeval (branch φ c) (MvPolynomial.X j - MvPolynomial.C (z j)) = 0 := hmem
  have h1 := congrArg (PowerSeries.coeff 1) h0
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, PowerSeries.algebraMap_apply,
    map_sub, branch, PowerSeries.coeff_rescale, coeff_one_expSeries, PowerSeries.coeff_C, hj] at h1
  simp at h1

/-- `B = Z(J)` has Krull dimension one when it is a translate of `V`. Route: the translation
`Y ↦ Y + x` is a `K`-algebra automorphism of `K[Y]` carrying `J` onto `I` (`zeroLocus_eq_image_add`
and the Nullstellensatz for primes), so the quotients are isomorphic
(`ringKrullDim_eq_of_ringEquiv`). Size S. -/
theorem branchIdeal_dim (φ : Fin n → DrinfeldData Fq K)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] (c : Fin n → K) {x : Fin n → K}
    (hV : MvPolynomial.zeroLocus K I =
      (fun b => x + b) '' MvPolynomial.zeroLocus K (branchIdeal φ c)) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ branchIdeal φ c) =
      ringKrullDim (MvPolynomial (Fin n) K ⧸ I) := by
  set J := branchIdeal φ c
  haveI : (J.comap (translHom x)).IsPrime := Ideal.comap_isPrime _ _
  have hI : I = J.comap (translHom x) := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I, hV,
      ← zeroLocus_comap_translHom, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K)]
  have hinj : Function.Injective (translHom x) := fun g h hgh => by
    have h1 := translHom_translHom (-x) g
    have h2 := translHom_translHom (-x) h
    rw [neg_neg] at h1 h2
    rw [← h1, ← h2, hgh]
  let e : MvPolynomial (Fin n) K ≃+* MvPolynomial (Fin n) K :=
    RingEquiv.ofBijective (translHom x) ⟨hinj, translHom_surjective x⟩
  have hJ : J = I.map (e : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K) := by
    rw [hI]
    exact (Ideal.map_comap_of_surjective _ (translHom_surjective x) J).symm
  exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv I J e hJ)).symm

/-- `B` is stable under every `Φ_b`: `Φ_b(e_G(cZ)) = e_G(b(θ) c Z)` (`aeval_expSeries` and
`PowerSeries.rescale_mul`), so `h ∈ J ⇒ h ∘ Φ_b ∈ J` (apply `rescale (b(θ))` to `h(e_G(cZ)) = 0`).
Size S. -/
theorem phiA_mem_branchLocus (φ : Fin n → DrinfeldData Fq K) (hs : ∀ i, (φ i).s = 1)
    (c : Fin n → K) (b : Polynomial Fq) {x : Fin n → K}
    (hx : x ∈ MvPolynomial.zeroLocus K (branchIdeal φ c)) :
    PhiA φ b x ∈ MvPolynomial.zeroLocus K (branchIdeal φ c) := by
  intro h hh
  rw [← aeval_phiSubst]
  apply hx
  show MvPolynomial.aeval (branch φ c) (phiSubst φ b h) = 0
  have hh' : MvPolynomial.aeval (branch φ c) h = 0 := hh
  rw [phiSubst, MvPolynomial.comp_aeval_apply]
  have hfun : (fun i => MvPolynomial.aeval (branch φ c)
      (aeval (MvPolynomial.X i : MvPolynomial (Fin n) K) (phiAPoly (φ i) b))) =
      fun i => rescaleAlg (alpha b) (branch φ c i) := by
    funext i
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, branch, aeval_rescale,
      aeval_expSeries (φ i) (hs i)]
    show _ = PowerSeries.rescale (alpha b) (PowerSeries.rescale (c i) _)
    rw [PowerSeries.rescale_rescale, PowerSeries.rescale_rescale, mul_comm]
  rw [hfun, show (MvPolynomial.aeval fun i => rescaleAlg (alpha b) (branch φ c i)) =
    (rescaleAlg (alpha b)).comp (MvPolynomial.aeval (branch φ c)) from
    (MvPolynomial.comp_aeval _ _).symm, AlgHom.comp_apply, hh', map_zero]

/-- `0 ∈ B`: every `h ∈ J` has `h(0) = constantCoeff (h(e_G(cZ))) = 0`. -/
theorem zero_mem_branchLocus (φ : Fin n → DrinfeldData Fq K) (c : Fin n → K) :
    (0 : Fin n → K) ∈ MvPolynomial.zeroLocus K (branchIdeal φ c) := by
  intro h hh
  have h1 : MvPolynomial.aeval (branch φ c) h = 0 := hh
  let cc : PowerSeries K →ₐ[K] K :=
    { (PowerSeries.constantCoeff : PowerSeries K →+* K) with commutes' := fun r => by simp }
  have h2 := congrArg cc h1
  rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h2
  refine (congrArg (fun f => MvPolynomial.aeval f h) ?_).trans h2
  funext i
  have : cc (branch φ c i) = PowerSeries.constantCoeff (branch φ c i) := rfl
  rw [this, branch, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
    pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expSeries]
  rfl

/-- If `V = x + B` for every `x ∈ V` and `0 ∈ B`, then `B` is an additive subgroup. -/
def branchSubgroup (B V : Set (Fin n → K)) (h0 : (0 : Fin n → K) ∈ B)
    (hV : ∀ x ∈ V, V = (fun b => x + b) '' B) (hne : V.Nonempty) : AddSubgroup (Fin n → K) where
  carrier := B
  zero_mem' := h0
  add_mem' := by
    intro u v hu hv
    obtain ⟨x, hx⟩ := hne
    have hxu : x + u ∈ V := by rw [hV x hx]; exact ⟨u, hu, rfl⟩
    have : x + u + v ∈ V := by rw [hV _ hxu]; exact ⟨v, hv, rfl⟩
    rw [hV x hx] at this
    obtain ⟨w, hw, hw'⟩ := this
    have : w = u + v := by
      have := congrArg (fun z => z - x) hw'
      simp only [add_sub_cancel_left] at this
      rw [this]; abel
    rw [← this]; exact hw
  neg_mem' := by
    intro u hu
    obtain ⟨x, hx⟩ := hne
    have hxu : x + u ∈ V := by rw [hV x hx]; exact ⟨u, hu, rfl⟩
    have : x ∈ V := hx
    rw [hV _ hxu] at this
    obtain ⟨w, hw, hw'⟩ := this
    have : w = -u := by
      have := congrArg (fun z => z - (x + u)) hw'
      simp only [add_sub_cancel_left] at this
      rw [this]; abel
    rw [← this]; exact hw

theorem phiAPoly_coeff_one_ne_zero (φ : DrinfeldData Fq K) {c : Polynomial Fq} (hc : c ≠ 0) :
    (phiAPoly φ c).coeff 1 ≠ 0 := by
  rw [phiAPoly_coeff_one]; exact alpha_ne_zero hc

theorem phiSubst_X_sub_C (φ : Fin n → DrinfeldData Fq K) (c : Polynomial Fq) (i : Fin n) (w : K) :
    phiSubst φ c (MvPolynomial.X i - MvPolynomial.C w) =
      aeval (MvPolynomial.X i) (phiAPoly (φ i) c) - MvPolynomial.C w := by
  rw [map_sub, phiSubst, MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]

/-- `Φ_c(B)` is dense in `B`: `comap Φ_c^* J = J` for a prime `J` of dimension one. -/
theorem comap_phiSubst_eq (φ : Fin n → DrinfeldData Fq K)
    (J : Ideal (MvPolynomial (Fin n) K)) [J.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ J) = 1)
    (c : Polynomial Fq) (hc : c ≠ 0)
    (hJ : ∀ x ∈ MvPolynomial.zeroLocus K J, PhiA φ c x ∈ MvPolynomial.zeroLocus K J) :
    J.comap (phiSubst φ c) = J := by
  have hle : J ≤ J.comap (phiSubst φ c) := fun g hg => phiSubst_mem J φ c hJ hg
  by_contra hne
  have hlt : J < J.comap (phiSubst φ c) := lt_of_le_of_ne hle (Ne.symm hne)
  haveI : (J.comap (phiSubst φ c)).IsPrime := Ideal.comap_isPrime _ _
  have hmax := isMaximal_of_lt J hdim _ hlt
  obtain ⟨w, hw⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp hmax
  have hint : ∀ i, IsIntegral K (Ideal.Quotient.mkₐ K J (MvPolynomial.X i)) := by
    intro i
    have hmem : MvPolynomial.X i - MvPolynomial.C (w i) ∈ J.comap (phiSubst φ c) := by
      rw [hw, MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
    rw [Ideal.mem_comap, phiSubst_X_sub_C] at hmem
    refine IsAlgebraic.isIntegral ⟨phiAPoly (φ i) c - C (w i), ?_, ?_⟩
    · intro h0
      have := congrArg (fun p : K[X] => p.coeff 1) h0
      simp only [coeff_sub, coeff_C, one_ne_zero, if_false, sub_zero, coeff_zero] at this
      exact phiAPoly_coeff_one_ne_zero (φ i) hc this
    · rw [map_sub, aeval_C, Polynomial.aeval_algHom_apply,
        ← AlgHom.commutes (Ideal.Quotient.mkₐ K J), ← map_sub,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, MvPolynomial.algebraMap_eq]
      exact hmem
  haveI : Algebra.IsIntegral K (MvPolynomial (Fin n) K ⧸ J) := by
    constructor
    intro s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, ← Ideal.Quotient.mkₐ_eq_mk K, AlgHom.commutes]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hint i)
  have hfield := isField_of_isIntegral_of_isField' (R := K) (S := MvPolynomial (Fin n) K ⧸ J)
    (Field.toIsField K)
  rw [ringKrullDim_eq_zero_of_isField hfield] at hdim
  exact zero_ne_one hdim

/-- **`Φ_c` is onto `B`** for `c ≠ 0`. Route: the `K`-algebra map
`τ : K[B] → K[B]`, `y ↦ Φ_c(y)`, is injective (as in `sigmaCoord_injective`) and `K[B]` is integral
over its image (`y_i` is a root of `φ_{i,c}(T) - τ(y_i)`, leading coefficient a unit). A point
`z ∈ B` gives a maximal ideal of `τ(K[B]) ≅ K[B]`; lying over
(`Ideal.exists_ideal_over_maximal_of_isIntegral`) and the Nullstellensatz
(`MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton`) give `b ∈ B` with `Φ_c(b) = z`.
Size M. -/
theorem exists_preimage_phiA (φ : Fin n → DrinfeldData Fq K) (hs : ∀ i, (φ i).s = 1)
    (J : Ideal (MvPolynomial (Fin n) K)) [J.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ J) = 1)
    (c : Polynomial Fq) (hc : c ≠ 0)
    (hJ : ∀ x ∈ MvPolynomial.zeroLocus K J, PhiA φ c x ∈ MvPolynomial.zeroLocus K J)
    {z : Fin n → K} (hz : z ∈ MvPolynomial.zeroLocus K J) :
    ∃ b ∈ MvPolynomial.zeroLocus K J, PhiA φ c b = z := by
  classical
  let R := MvPolynomial (Fin n) K
  let S := MvPolynomial (Fin n) K ⧸ J
  let f : R →+* S := (Ideal.Quotient.mk J).comp (phiSubst φ c).toRingHom
  letI : Algebra R S := f.toAlgebra
  have hfK : ∀ k : K, f (MvPolynomial.C k) = Ideal.Quotient.mk J (MvPolynomial.C k) := by
    intro k
    show Ideal.Quotient.mk J (phiSubst φ c (MvPolynomial.C k)) = _
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  have hyint : ∀ i, IsIntegral R (Ideal.Quotient.mk J (MvPolynomial.X i)) := by
    intro i
    set P := phiAPoly (φ i) c with hPdef
    have hP1 : P.coeff 1 ≠ 0 := phiAPoly_coeff_one_ne_zero (φ i) hc
    have hP0 : P ≠ 0 := fun h => hP1 (by rw [h, coeff_zero])
    have hdeg : 0 < P.degree := by
      have := le_natDegree_of_ne_zero hP1
      exact natDegree_pos_iff_degree_pos.mp (by omega)
    set u := P.leadingCoeff
    have hu : u ≠ 0 := leadingCoeff_ne_zero.mpr hP0
    have hmon : (C u⁻¹ * P).Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hu)
    refine ⟨(C u⁻¹ * P).map (algebraMap K R) -
      C (MvPolynomial.C u⁻¹ * MvPolynomial.X i), ?_, ?_⟩
    · refine (hmon.map _).sub_of_left ?_
      rw [hmon.degree_map, degree_C_mul (inv_ne_zero hu)]
      exact lt_of_le_of_lt degree_C_le hdeg
    · have hcomp : (algebraMap R S).comp (algebraMap K R) = algebraMap K S := by
        refine RingHom.ext fun k => ?_
        show f (MvPolynomial.C k) = _
        rw [hfK]; rfl
      rw [eval₂_sub, eval₂_map, hcomp, eval₂_C, ← aeval_def, map_mul, aeval_C]
      show _ - f (MvPolynomial.C u⁻¹ * MvPolynomial.X i) = 0
      rw [map_mul, hfK]
      show _ - _ * Ideal.Quotient.mk J (phiSubst φ c (MvPolynomial.X i)) = 0
      rw [phiSubst, MvPolynomial.aeval_X]
      have e1 : Ideal.Quotient.mk J (aeval (MvPolynomial.X i : R) P) =
          aeval (Ideal.Quotient.mk J (MvPolynomial.X i)) P :=
        (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K J) _ P).symm
      have e2 : Ideal.Quotient.mk J (MvPolynomial.C u⁻¹) = algebraMap K S u⁻¹ := by
        rw [← MvPolynomial.algebraMap_eq]; exact (Ideal.Quotient.mkₐ K J).commutes _
      rw [e1, e2]
      exact sub_self _
  haveI : Algebra.IsIntegral R S := by
    constructor
    intro s
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [← hfK]
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hyint i)
  have hcomap := comap_phiSubst_eq φ J hdim c hc hJ
  have hker : RingHom.ker (algebraMap R S) ≤ MvPolynomial.vanishingIdeal K {z} := by
    intro g hg
    rw [RingHom.mem_ker] at hg
    have hg' : g ∈ J.comap (phiSubst φ c) := by
      rw [Ideal.mem_comap]; exact Ideal.Quotient.eq_zero_iff_mem.mp hg
    rw [hcomap] at hg'
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hz g hg'
  haveI : (MvPolynomial.vanishingIdeal K {z} : Ideal R).IsMaximal :=
    MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨z, rfl⟩
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral _ hker
  haveI : (Q.comap (Ideal.Quotient.mk J)).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨b, hb⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp this
  refine ⟨b, fun g hg => ?_, funext fun i => ?_⟩
  · have hgQ : g ∈ Q.comap (Ideal.Quotient.mk J) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hg]; exact Q.zero_mem
    rw [hb, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hgQ
    exact hgQ
  · have hmem : (MvPolynomial.X i - MvPolynomial.C (z i) : R) ∈
        MvPolynomial.vanishingIdeal K {z} := by
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]; simp
    rw [← hQ] at hmem
    have h2 : phiSubst φ c (MvPolynomial.X i - MvPolynomial.C (z i)) ∈
        Q.comap (Ideal.Quotient.mk J) := hmem
    rw [hb, MvPolynomial.mem_vanishingIdeal_singleton_iff, aeval_phiSubst] at h2
    simpa [sub_eq_zero] using h2

/-- `Φ` is additive in the point and `Φ_a(x) - x = Φ_{a-1}(x)`. Route: `aeval_phiAPoly_add` and
linearity of `phiAG` in `a` (`addCompPowG` with `k = 0` is the identity). Size S. -/
theorem PhiA_add (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq) (x y : Fin n → K) :
    PhiA φ a (x + y) = PhiA φ a x + PhiA φ a y := by
  haveI : CharP K (ringChar Fq) := charP_K
  funext i
  simp only [PhiA, Pi.add_apply, evalAdd_phiAG]
  simpa [Polynomial.coe_aeval_eq_eval] using aeval_phiAPoly_add (φ i) a (x i) (y i)

theorem phiAG_eq_sum_range (φ : DrinfeldData Fq K) (a : Polynomial Fq) {N : ℕ}
    (hN : a.natDegree < N) (m : ℕ) :
    phiAG φ a m = ∑ k ∈ Finset.range N,
      algebraMap (RatFunc Fq) K (algebraMap Fq (RatFunc Fq) (a.coeff k)) *
        addCompPowG (Fintype.card Fq) φ.phiCoeffsG k m := by
  rw [phiAG]
  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
    (lt_of_le_of_lt (le_natDegree_of_mem_supp k hk) hN)) fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.mp hk, map_zero, map_zero, zero_mul]

theorem phiAG_sub_one (φ : DrinfeldData Fq K) (a : Polynomial Fq) (m : ℕ) :
    phiAG φ (a - 1) m = phiAG φ a m - addIdG m := by
  have hN : a.natDegree < a.natDegree + 1 := Nat.lt_succ_self _
  have hN1 : (a - 1).natDegree < a.natDegree + 1 := by
    have := natDegree_sub_le a 1
    rw [natDegree_one] at this
    omega
  rw [phiAG_eq_sum_range φ _ hN1, phiAG_eq_sum_range φ _ hN]
  simp only [coeff_sub, map_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [addCompPowG]
  · intro k _ hk
    simp [coeff_one, hk]
  · intro h; simp at h

theorem eval_phiAPoly_eq_sum (φ : DrinfeldData Fq K) (a : Polynomial Fq) {N : ℕ}
    (hN : a.natDegree * φ.r < N) (y : K) :
    (phiAPoly φ a).eval y = ∑ m ∈ Finset.range N, phiAG φ a m * y ^ (Fintype.card Fq ^ m) := by
  rw [phiAPoly, ← addPoly_mono _ (by omega : a.natDegree * φ.r + 1 ≤ N)
    (fun m hm => phiAG_eq_zero_of_lt φ a (by omega)), addPoly_eval]

theorem PhiA_sub_self (φ : Fin n → DrinfeldData Fq K) (a : Polynomial Fq) (x : Fin n → K) :
    PhiA φ a x - x = PhiA φ (a - 1) x := by
  funext i
  simp only [Pi.sub_apply, PhiA, evalAdd_phiAG]
  have h1 : (a - 1).natDegree ≤ a.natDegree := by
    have := natDegree_sub_le a 1
    rw [natDegree_one] at this
    omega
  set N := a.natDegree * (φ i).r + 1
  rw [eval_phiAPoly_eq_sum (φ i) a (N := N) (by omega),
    eval_phiAPoly_eq_sum (φ i) (a - 1) (N := N) (lt_of_le_of_lt (Nat.mul_le_mul_right _ h1)
      (by omega))]
  simp only [phiAG_sub_one, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [addIdG]
  · intro k _ hk
    simp [addIdG, hk]
  · intro h; simp at h


/-- A fixed point of `Φ_a` has coordinates algebraic over `k`: they are roots of the nonzero
polynomials `φ_{i,a}(T) - T` (degree `q^{r_i deg a} ≥ 2`, `phiAPoly_natDegree`) whose coefficients
(polynomials in `θ` and the `κ_j`) are algebraic over `k` (`DrinfeldData.κ_alg`). Size S. -/
theorem isAlgebraic_of_fixed (φ : Fin n → DrinfeldData Fq K) (hs : ∀ i, (φ i).s = 1)
    (a : Polynomial Fq) (ha : 0 < a.natDegree) {x : Fin n → K} (hx : PhiA φ a x = x) (i : Fin n) :
    IsAlgebraic (RatFunc Fq) (x i) := by
  classical
  set E := algebraicClosure (RatFunc Fq) K
  -- the coefficients of `φ_{i,a}` lie in `E`
  have hD : ∀ j, (φ i).phiCoeffsG j ∈ E := by
    intro j
    simp only [DrinfeldData.phiCoeffsG]
    split_ifs
    · exact E.algebraMap_mem _
    · exact mem_algebraicClosure_iff.mpr ((φ i).κ_alg j)
  have hpow : ∀ k m, addCompPowG (Fintype.card Fq) (φ i).phiCoeffsG k m ∈ E := by
    intro k
    induction k with
    | zero =>
        intro m
        simp only [addCompPowG, addIdG]
        split_ifs
        · exact E.one_mem
        · exact E.zero_mem
    | succ k ih =>
        intro m
        simp only [addCompPowG, addCompG]
        exact sum_mem fun j _ => mul_mem (hD j) (pow_mem (ih _) _)
  have hc : ∀ m, phiAG (φ i) a m ∈ E := by
    intro m
    exact sum_mem fun k _ => mul_mem (E.algebraMap_mem _) (hpow k m)
  -- the polynomial `φ_{i,a}(T) - T` over `E`
  let c : ℕ → E := fun m => ⟨phiAG (φ i) a m, hc m⟩
  let PE : E[X] := addPoly (Fintype.card Fq) c (a.natDegree * (φ i).r + 1) - X
  have hmap : PE.map (algebraMap E K) = phiAPoly (φ i) a - X := by
    simp only [PE, addPoly, phiAPoly, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    rfl
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hdeg : 1 < (phiAPoly (φ i) a).natDegree := by
    rw [phiAPoly_natDegree (φ i) (hs i) ha0]
    exact Nat.one_lt_pow (Nat.mul_pos (φ i).r_pos ha).ne' Fintype.one_lt_card
  have hne : phiAPoly (φ i) a - X ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, natDegree_X] at hdeg
    exact lt_irrefl _ hdeg
  have hroot : aeval (x i) PE = 0 := by
    rw [← Polynomial.aeval_map_algebraMap K, hmap, map_sub, aeval_X, coe_aeval_eq_eval,
      ← evalAdd_phiAG]
    have := congrFun hx i
    simp only [PhiA] at this
    rw [this, sub_self]
  have hPE : PE ≠ 0 := by
    intro h
    rw [h, Polynomial.map_zero] at hmap
    exact hne hmap.symm
  exact IsAlgebraic.restrictScalars (RatFunc Fq) ⟨PE, hPE, hroot⟩

end Branch

/-! ## 8. The theorem -/

section Main

/-- **`thm:invariant`** (Theorem D). Let `K ⊇ k̄` be algebraically closed, `a ∈ 𝔽_q[T] ∖ 𝔽_q`,
and `V = Z(I) ⊆ G_K` an irreducible curve with `Φ_a(V) ⊆ V`. Then `V = x_0 + B` where
`Φ_a(x_0) = x_0`, `x_0 ∈ G(k̄)`, and `B` is a one-dimensional connected sub-`Φ`-module.

Proof (assembly, §8): `exists_linear_branch` (steps 1-4 of the module docstring),
`zeroLocus_eq_image_add`, `branchSubgroup`, `exists_fixed_point`. -/
theorem invariant_curve [IsAlgClosed K] {n : ℕ} (φ : Fin n → DrinfeldData Fq K)
    (hs : ∀ i, (φ i).s = 1) (a : Polynomial Fq) (ha : 0 < a.natDegree)
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (hdim : ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = 1)
    (hinv : Set.MapsTo (PhiA φ a) (MvPolynomial.zeroLocus K I) (MvPolynomial.zeroLocus K I)) :
    ∃ x₀ : Fin n → K, PhiA φ a x₀ = x₀ ∧ (∀ i, IsAlgebraic (RatFunc Fq) (x₀ i)) ∧
      ∃ B : AddSubgroup (Fin n → K), IsSubPhiModuleCurve φ B ∧
        MvPolynomial.zeroLocus K I = (fun b => x₀ + b) '' (B : Set (Fin n → K)) := by
  classical
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have ha1 : a - 1 ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, natDegree_one] at ha
    exact lt_irrefl 0 ha
  obtain ⟨c, hc, D, -, hD⟩ := exists_linear_branch φ hs a ha I hdim hinv
  have htr : ∀ g ∈ I, ∀ x ∈ MvPolynomial.zeroLocus K I,
      MvPolynomial.aeval (fun i => PowerSeries.C (x i) + branch φ c i) g = 0 :=
    fun g hg x hx => translate_mem φ I c D hD hg hx
  set V := MvPolynomial.zeroLocus K I with hVdef
  set B₀ := MvPolynomial.zeroLocus K (branchIdeal φ c) with hB₀def
  have hne : V.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    have := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) I
    rw [← hVdef, h, MvPolynomial.vanishingIdeal_empty] at this
    exact Ideal.IsPrime.ne_top inferInstance this.symm
  have hall : ∀ y ∈ V, V = (fun b => y + b) '' B₀ := fun y hy =>
    zeroLocus_eq_image_add φ I hdim c hc htr hy
  obtain ⟨x, hx⟩ := hne
  let B := branchSubgroup B₀ V (zero_mem_branchLocus φ c) hall ⟨x, hx⟩
  have hBset : (B : Set (Fin n → K)) = B₀ := rfl
  have hBmod : IsSubPhiModuleCurve φ B :=
    ⟨⟨branchIdeal φ c, inferInstance, (branchIdeal_dim φ I c (hall x hx)).trans hdim, rfl⟩,
      fun b y hy => phiA_mem_branchLocus φ hs c b hy⟩
  -- `z = Φ_a(x) - x ∈ B`
  have hz : PhiA φ a x - x ∈ B₀ := by
    have h1 : PhiA φ a x ∈ V := hinv hx
    rw [hall x hx] at h1
    obtain ⟨b, hb, hb'⟩ := h1
    simp only at hb'
    have : PhiA φ a x - x = b := by rw [← hb']; abel
    rw [this]; exact hb
  obtain ⟨b, hb, hbz⟩ := exists_preimage_phiA φ hs (branchIdeal φ c)
    ((branchIdeal_dim φ I c (hall x hx)).trans hdim) (a - 1) ha1
    (fun y hy => phiA_mem_branchLocus φ hs c (a - 1) hy) hz
  have hPsub : ∀ u v : Fin n → K, PhiA φ a (u - v) = PhiA φ a u - PhiA φ a v := by
    intro u v
    have := PhiA_add φ a (u - v) v
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have hbz' : PhiA φ a b - b = PhiA φ a x - x := by rw [PhiA_sub_self]; exact hbz
  have hfix : PhiA φ a (x - b) = x - b := by
    rw [hPsub]
    linear_combination -hbz'
  refine ⟨x - b, hfix, fun i => isAlgebraic_of_fixed φ hs a ha hfix i, B, hBmod, ?_⟩
  · have hx0 : x - b ∈ V := by
      rw [hall x hx]
      exact ⟨-b, B.neg_mem hb, by abel⟩
    rw [hBset]
    exact hall _ hx0


/-- Converse part of `thm:invariant`: if `B` is a one-dimensional sub-`Φ`-module and
`Φ_a(x_0) - x_0 ∈ B`, then `Φ_a(x_0 + B) = x_0 + B`.

Route: `Φ_a(x_0 + b) = Φ_a(x_0) + Φ_a(b)` (`PhiA_add`), so `⊆` is clear; `⊇` uses that `Φ_a` is
onto `B` (`exists_preimage_phiA`) for `a ≠ 0`. Size S. -/
theorem invariant_curve_converse [IsAlgClosed K] {n : ℕ} (φ : Fin n → DrinfeldData Fq K)
    (hs : ∀ i, (φ i).s = 1) (a : Polynomial Fq) (ha : a ≠ 0)
    (B : AddSubgroup (Fin n → K)) (hB : IsSubPhiModuleCurve φ B) (x₀ : Fin n → K)
    (hx₀ : PhiA φ a x₀ - x₀ ∈ B) :
    PhiA φ a '' ((fun b => x₀ + b) '' (B : Set (Fin n → K))) =
      (fun b => x₀ + b) '' (B : Set (Fin n → K)) := by
  obtain ⟨J, hJp, hJdim, hBJ⟩ := hB.curve
  haveI := hJp
  ext y
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨PhiA φ a x₀ - x₀ + PhiA φ a b, B.add_mem hx₀ (hB.stable a b hb), ?_⟩
    simp only [PhiA_add]
    abel
  · rintro ⟨b, hb, rfl⟩
    have hZ : b - (PhiA φ a x₀ - x₀) ∈ MvPolynomial.zeroLocus K J := by
      rw [← hBJ]; exact B.sub_mem hb hx₀
    have hstab : ∀ x ∈ MvPolynomial.zeroLocus K J, PhiA φ a x ∈ MvPolynomial.zeroLocus K J := by
      intro x hx
      rw [← hBJ] at hx ⊢
      exact hB.stable a x hx
    obtain ⟨b', hb', hb'eq⟩ := exists_preimage_phiA φ hs J hJdim a ha hstab hZ
    refine ⟨x₀ + b', ⟨b', by rw [hBJ]; exact hb', rfl⟩, ?_⟩
    simp only [PhiA_add, hb'eq]
    abel

end Main


end

end WeakZilberPink.Invariant

module

public import DrinfeldWeakZilberPink.Foundations.FormalASProof
public import DrinfeldWeakZilberPink.Proofs.FormalCriterion
public import DrinfeldWeakZilberPink.Infra.VarDim
public import DrinfeldWeakZilberPink.Proofs.GermRegular

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false
set_option linter.unusedSectionVars false

/-!
# `prop:intrinsic` (task C5)

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Proposition
`prop:intrinsic`. Frozen statement: `WeakZilberPink.intrinsic` (`Statement.lean`).

Let `H ⊆ G_C` be a connected algebraic subgroup of dimension `d`, `𝔭 = germIdeal H` and
`S = C⟦X⟧ ⧸ 𝔭` with `x = X mod 𝔭`, `z = e_G(x)`.

* **Injectivity of `𝒪_{H,0} → 𝒪̂_{H,0}`** (`mem_vanishingIdeal_of_eval_eS`, proved): a polynomial
  `f` with `f(z) = 0` in `S` lies in `I(H)`. Proof: the substitution `Z ↦ e_G(X)` is triangular for
  the order filtration (`e_G(X)_i ≡ X_i` to order `2`), so `f ∈ I(H) + (Z)^k` for every `k`, and
  Krull's intersection theorem in the Noetherian domain `C[Z] ⧸ I(H)` gives `f ∈ I(H)`.
* Hence `H ⊆ H_{L_x}` (by the formal criterion), so `d ≤ dim L_x`, and `thm:formalAS` gives
  `trdeg ≥ d + dim L_x ≥ 2d`. Equality forces `dim L_x = d`, so `H = H_{L_x}`.
* Conversely, for `H = H_L` the point `x` satisfies `L` (formal criterion) and `z` lies on `H`, so
  `trdeg ≤ dim S_L + dim H_L = 2d`.

Inputs from other leaves, passed as explicit hypotheses (no import of `Statement.lean`):
`lieSet_isConnAlgSubgroup` (S1, dimension part) and `special_isConnAlgSubgroup` (S3).
The helpers `germIdeal_isPrime` and `le_ringKrullDim_germ` (the completed local ring of `H` at
`0` is a domain of dimension `≥ d`) are proved in `Proofs/GermRegular.lean`.
-/

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

universe u v

namespace Intrinsic

/-! ### Triangularity of the substitution `Z ↦ e(X)` -/

section Generic

open MvPowerSeries

variable {σ : Type*} [Fintype σ] {C : Type*} [Field C]

/-- `a ≡ b` to order `s`: both have order `≥ s` and `a - b` has order `≥ s + 1`. -/
def Close (s : ℕ) (a b : MvPowerSeries σ C) : Prop :=
  (s : ℕ∞) ≤ a.order ∧ (s : ℕ∞) ≤ b.order ∧ ((s + 1 : ℕ) : ℕ∞) ≤ (a - b).order

theorem le_order_sub {a b : MvPowerSeries σ C} {n : ℕ∞} (ha : n ≤ a.order) (hb : n ≤ b.order) :
    n ≤ (a - b).order := by
  rw [sub_eq_add_neg]
  exact le_trans (le_min ha (by rwa [order_neg])) min_order_le_add

theorem le_order_mul' {a b : MvPowerSeries σ C} {s t : ℕ} (ha : (s : ℕ∞) ≤ a.order)
    (hb : (t : ℕ∞) ≤ b.order) : ((s + t : ℕ) : ℕ∞) ≤ (a * b).order := by
  refine le_trans ?_ le_order_mul
  push_cast
  exact add_le_add ha hb

theorem Close.mul {s t : ℕ} {a a' b b' : MvPowerSeries σ C} (ha : Close s a a')
    (hb : Close t b b') : Close (s + t) (a * b) (a' * b') := by
  refine ⟨le_order_mul' ha.1 hb.1, le_order_mul' ha.2.1 hb.2.1, ?_⟩
  have : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [this]
  refine le_trans (le_min ?_ ?_) min_order_le_add
  · have := le_order_mul' ha.1 hb.2.2
    rwa [show s + (t + 1) = s + t + 1 by omega] at this
  · have := le_order_mul' ha.2.2 hb.2.1
    rwa [show s + 1 + t = s + t + 1 by omega] at this

theorem Close.one : Close 0 (1 : MvPowerSeries σ C) 1 := by
  refine ⟨by simp, by simp, by simp⟩

theorem Close.pow {s : ℕ} {a b : MvPowerSeries σ C} (h : Close s a b) (k : ℕ) :
    Close (s * k) (a ^ k) (b ^ k) := by
  induction k with
  | zero => simpa using (Close.one (σ := σ) (C := C))
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact ih.mul h

theorem Close.prod {ι : Type*} (s : Finset ι) (w : ι → ℕ) (a b : ι → MvPowerSeries σ C)
    (h : ∀ i ∈ s, Close (w i) (a i) (b i)) :
    Close (∑ i ∈ s, w i) (∏ i ∈ s, a i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Close.one (σ := σ) (C := C))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem le_order_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ C) (n : ℕ∞)
    (h : ∀ i ∈ s, n ≤ (f i).order) : n ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact le_trans (le_min (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) min_order_le_add

variable (e : σ → MvPowerSeries σ C) (he : ∀ i, (2 : ℕ∞) ≤ (e i - X i).order)
include he

theorem close_e (i : σ) : Close 1 (e i) (X i) := by
  have hX : (1 : ℕ∞) ≤ (X i : MvPowerSeries σ C).order := by
    rw [one_le_order_iff_constCoeff_eq_zero]; simp
  refine ⟨?_, by exact_mod_cast hX, by exact_mod_cast he i⟩
  have : e i = X i + (e i - X i) := by ring
  rw [this]
  exact le_trans (le_min (by exact_mod_cast hX) (le_trans (by norm_num) (he i))) min_order_le_add

theorem close_aeval_monomial (β : σ →₀ ℕ) :
    Close (Finsupp.degree β) (MvPolynomial.aeval e (MvPolynomial.monomial β (1 : C)))
      ((MvPolynomial.monomial β (1 : C) : MvPolynomial σ C) : MvPowerSeries σ C) := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.coe_monomial,
    MvPowerSeries.monomial_one_eq, Finsupp.prod, Finsupp.prod, Finsupp.degree]
  exact Close.prod _ _ _ _ fun i _ => by
    simpa using (close_e e he i).pow (β i)

theorem order_aeval_sub (g : MvPolynomial σ C) (k : ℕ)
    (hk : (k : ℕ∞) ≤ (g : MvPowerSeries σ C).order) :
    ((k + 1 : ℕ) : ℕ∞) ≤ (MvPolynomial.aeval e g - (g : MvPowerSeries σ C)).order := by
  classical
  apply MvPowerSeries.nat_le_order
  intro d hd
  have hsum : MvPolynomial.aeval e g - (g : MvPowerSeries σ C) =
      ∑ β ∈ g.support, g.coeff β • (MvPolynomial.aeval e (MvPolynomial.monomial β (1 : C)) -
        ((MvPolynomial.monomial β (1 : C) : MvPolynomial σ C) : MvPowerSeries σ C)) := by
    conv_lhs => rw [g.as_sum]
    rw [map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    have h1 : (MvPolynomial.monomial β (g.coeff β) : MvPolynomial σ C) =
        g.coeff β • MvPolynomial.monomial β 1 := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, h1, map_smul, smul_sub]
    congr 1
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [map_smul]
  have hβk : (k : ℕ∞) ≤ ((Finsupp.degree β : ℕ) : ℕ∞) := by
    refine le_trans hk (MvPowerSeries.order_le ?_)
    rw [MvPolynomial.coeff_coe]
    exact MvPolynomial.mem_support_iff.1 hβ
  have hc := (close_aeval_monomial e he β).2.2
  rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
  refine lt_of_lt_of_le ?_ hc
  have : (k : ℕ) ≤ Finsupp.degree β := by exact_mod_cast hβk
  exact_mod_cast (show Finsupp.degree d < Finsupp.degree β + 1 by omega)

/-- **Step T.** The substitution `Z ↦ e(X)` does not raise the order. -/
theorem le_order_coe_of_le_order_aeval (g : MvPolynomial σ C) (k : ℕ)
    (hk : (k : ℕ∞) ≤ (MvPolynomial.aeval e g).order) :
    (k : ℕ∞) ≤ (g : MvPowerSeries σ C).order := by
  by_contra hlt
  push Not at hlt
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (g : MvPowerSeries σ C).order = j :=
    ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt) |>.imp fun _ h => h.symm
  have hD := order_aeval_sub e he g j hj.ge
  have hsplit : MvPolynomial.aeval e g =
      (g : MvPowerSeries σ C) + (MvPolynomial.aeval e g - (g : MvPowerSeries σ C)) := by ring
  have hne : (g : MvPowerSeries σ C).order ≠
      (MvPolynomial.aeval e g - (g : MvPowerSeries σ C)).order := by
    intro h
    rw [← h, hj] at hD
    exact absurd hD (by norm_cast; omega)
  have h1 := MvPowerSeries.order_add_of_order_ne hne
  rw [← hsplit, hj, min_eq_left (le_trans (by norm_cast; omega) hD)] at h1
  rw [h1, ← hj] at hk
  exact absurd hk (not_le.2 hlt)

/-- **Step S.** Every power series is congruent to the substitution of a polynomial to any order. -/
theorem exists_aeval_close (F : MvPowerSeries σ C) (k : ℕ) :
    ∃ c : MvPolynomial σ C, (k : ℕ∞) ≤ (F - MvPolynomial.aeval e c).order := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    set D := F - MvPolynomial.aeval e c with hDdef
    let p : MvPolynomial σ C := MvPowerSeries.truncTotal (k + 1) D
    have hp : (k : ℕ∞) ≤ (p : MvPowerSeries σ C).order := by
      apply MvPowerSeries.nat_le_order
      intro d hd
      rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ (by omega)]
      exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) hc)
    have hDp : ((k + 1 : ℕ) : ℕ∞) ≤ (D - (p : MvPowerSeries σ C)).order := by
      apply MvPowerSeries.nat_le_order
      intro d hd
      rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hd, sub_self]
    refine ⟨c + p, ?_⟩
    have : F - MvPolynomial.aeval e (c + p) =
        (D - (p : MvPowerSeries σ C)) - (MvPolynomial.aeval e p - (p : MvPowerSeries σ C)) := by
      rw [hDdef, map_add]; ring
    rw [this]
    exact le_order_sub hDp (order_aeval_sub e he p k hp)

/-- **Injectivity of `𝒪_{V,0} → 𝒪̂_{V,0}`** for an irreducible `V ∋ 0`, in logarithmic
coordinates: if `f(e(X))` lies in the ideal generated by the `g(e(X))`, `g ∈ I`, then `f ∈ I`. -/
theorem mem_of_aeval_mem_span (I : Ideal (MvPolynomial σ C)) [hI : I.IsPrime]
    (hI0 : I ≤ MvPolynomial.idealOfVars σ C) (f : MvPolynomial σ C)
    (hf : MvPolynomial.aeval e f ∈
      Ideal.span ((MvPolynomial.aeval e : MvPolynomial σ C →ₐ[C] MvPowerSeries σ C) '' I)) :
    f ∈ I := by
  classical
  -- Step A: `f ∈ I ⊔ (Z)^k` for every `k`.
  have hA : ∀ k : ℕ, f ∈ I ⊔ MvPolynomial.idealOfVars σ C ^ k := by
    intro k
    obtain ⟨m, a, g, hsum⟩ := (Submodule.mem_span_set' (R := MvPowerSeries σ C)).1 hf
    have hg : ∀ i, ∃ h ∈ I, MvPolynomial.aeval e h = (g i : MvPowerSeries σ C) := fun i => by
      obtain ⟨h, hh, he'⟩ := (g i).2; exact ⟨h, hh, he'⟩
    choose h hhI hhe using hg
    have hc : ∀ i, ∃ c : MvPolynomial σ C, (k : ℕ∞) ≤ (a i - MvPolynomial.aeval e c).order :=
      fun i => exists_aeval_close e he (a i) k
    choose c hcc using hc
    let r : MvPolynomial σ C := f - ∑ i, c i * h i
    have hr : MvPolynomial.aeval e r =
        ∑ i, (a i - MvPolynomial.aeval e (c i)) * MvPolynomial.aeval e (h i) := by
      simp only [r, map_sub, map_sum, map_mul, ← hsum, hhe, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib]
    have hrk : (k : ℕ∞) ≤ (MvPolynomial.aeval e r).order := by
      rw [hr]
      refine le_order_sum _ _ _ fun i _ => ?_
      have := le_order_mul' (s := k) (t := 0) (hcc i) (b := MvPolynomial.aeval e (h i)) (by simp)
      simpa using this
    have hrmem : r ∈ MvPolynomial.idealOfVars σ C ^ k := by
      rw [MvPolynomial.mem_pow_idealOfVars_iff']
      intro d hd
      have := le_order_coe_of_le_order_aeval e he r k hrk
      rw [← MvPolynomial.coeff_coe]
      exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hd) this)
    have : f = (∑ i, c i * h i) + r := by simp [r]
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_left _ _ (hhI i))) (Ideal.mem_sup_right hrmem)
  -- Krull's intersection theorem in `C[Z] ⧸ I`.
  let M : Ideal (MvPolynomial σ C ⧸ I) := (MvPolynomial.idealOfVars σ C).map (Ideal.Quotient.mk I)
  have hM : M ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial σ C) ∈ MvPolynomial.idealOfVars σ C := by
      have : Ideal.comap (Ideal.Quotient.mk I) M = MvPolynomial.idealOfVars σ C := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hI0]
      rw [← this, htop, Ideal.comap_top]; trivial
    have := (MvPolynomial.isPrime_idealOfVars (σ := σ) (R := C)).ne_top
    exact this ((Ideal.eq_top_iff_one _).2 h1)
  have hK := Ideal.iInf_pow_eq_bot_of_isDomain M hM
  have hmem : Ideal.Quotient.mk I f ∈ ⨅ i : ℕ, M ^ i := by
    refine Submodule.mem_iInf _ |>.2 fun k => ?_
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (hA k)
    rw [Ideal.map_sup, Ideal.map_pow, Ideal.map_quotient_self, bot_sup_eq] at this
    exact this
  rw [hK, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

end Generic


/-! ### Generic dimension facts -/

section Dim

variable {C : Type*} [Field C] [IsAlgClosed C]

/-- A closed set is the zero locus of its vanishing ideal. -/
theorem zeroLocus_vanishingIdeal_of_closed {σ : Type*} [Finite σ] {X : Set (σ → C)}
    (hX : IsZarClosed X) : MvPolynomial.zeroLocus C (MvPolynomial.vanishingIdeal C X) = X := by
  obtain ⟨I, rfl⟩ := hX
  rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical]
  apply Set.Subset.antisymm
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    exact fun f hf => hx f (Ideal.le_radical hf)
  · intro x hx
    rw [MvPolynomial.mem_zeroLocus_iff] at hx ⊢
    intro f hf
    obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hf
    have := hx _ hk
    rw [map_pow] at this
    exact eq_zero_of_pow_eq_zero this

/-- Two irreducible closed sets `X ⊆ Y` of the same finite dimension coincide. -/
theorem eq_of_subset_of_varDim {σ : Type*} [Finite σ] {X Y : Set (σ → C)} (hX : IsIrred X)
    (hY : IsIrred Y) (hXY : X ⊆ Y) (d : ℕ) (hdX : varDim X = d) (hdY : varDim Y = d) :
    X = Y := by
  classical
  have hle : MvPolynomial.vanishingIdeal C Y ≤ MvPolynomial.vanishingIdeal C X :=
    MvPolynomial.vanishingIdeal_anti_mono hXY
  by_cases heq : MvPolynomial.vanishingIdeal C Y = MvPolynomial.vanishingIdeal C X
  · rw [← zeroLocus_vanishingIdeal_of_closed hX.1, ← zeroLocus_vanishingIdeal_of_closed hY.1, heq]
  · exfalso
    obtain ⟨r, hrX, hrY⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle heq)
    have := hY.2
    have := hX.2
    let r' : MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C Y := Ideal.Quotient.mk _ r
    have hr' : r' ≠ 0 := by
      intro h; exact hrY (Ideal.Quotient.eq_zero_iff_mem.1 h)
    have hnzd : r' ∈ nonZeroDivisors (MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C Y) := mem_nonZeroDivisors_of_ne_zero hr'
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnzd
    let f : MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C Y →+* MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C X := Ideal.Quotient.factor hle
    let g : (MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C Y) ⧸ Ideal.span {r'} →+* MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C X :=
      Ideal.Quotient.lift _ f (by
        intro a ha
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
        rw [map_mul]
        have : f r' = 0 := by
          simp only [f, r']
          exact Ideal.Quotient.eq_zero_iff_mem.2 hrX
        rw [this, mul_zero])
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ (Ideal.Quotient.mk _ y), rfl⟩
    have h2 : ringKrullDim (MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C X) ≤
        ringKrullDim ((MvPolynomial σ C ⧸ MvPolynomial.vanishingIdeal C Y) ⧸ Ideal.span {r'}) :=
      _root_.ringKrullDim_le_of_surjective g hg
    have h3 : varDim X + 1 ≤ varDim Y := le_trans (add_le_add_left h2 1) h1
    rw [hdX, hdY] at h3
    exact absurd h3 (by norm_cast; omega)

/-- **Transcendence degree of a point lying on `V(J)`** is at most `dim V(J)`. -/
theorem trdeg_adjoin_le_of_zeroLocus {σ : Type*} [Finite σ] {S : Type*} [CommRing S] [IsDomain S]
    [Algebra C S] (a : σ → S) (J : Ideal (MvPolynomial σ C))
    (hJ : ∀ f ∈ J, MvPolynomial.aeval a f = 0) (d : ℕ)
    (hd : varDim (MvPolynomial.zeroLocus C J) ≤ d) :
    Algebra.trdeg C (Algebra.adjoin C (Set.range a)) ≤ d := by
  classical
  let φ : MvPolynomial σ C →ₐ[C] S := MvPolynomial.aeval a
  let K : Ideal (MvPolynomial σ C) := RingHom.ker φ.toRingHom
  have hJK : J ≤ K := fun f hf => RingHom.mem_ker.2 (hJ f hf)
  have h1 : ringKrullDim (MvPolynomial σ C ⧸ K) ≤ ringKrullDim (MvPolynomial σ C ⧸ J) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hJK) (Ideal.Quotient.factor_surjective hJK)
  rw [varDim_zeroLocus_eq_ringKrullDim] at hd
  have hrange : φ.range = Algebra.adjoin C (Set.range a) := by
    simpa [φ] using (MvPolynomial.aeval_range (R := C) a)
  have hdimA : ringKrullDim (Algebra.adjoin C (Set.range a)) = ringKrullDim (MvPolynomial σ C ⧸ K) := by
    have h := ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange φ).toRingEquiv
    rw [hrange] at h
    exact h.symm
  set A := Algebra.adjoin C (Set.range a)
  have hle : ringKrullDim A ≤ (d : WithBot ℕ∞) := by rw [hdimA]; exact h1.trans hd
  have hnn : 0 ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
  have hbot : ringKrullDim A ≠ ⊥ := (lt_of_lt_of_le (WithBot.bot_lt_coe 0) hnn).ne'
  obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1 hbot
  have hxtop : x ≠ ⊤ := by
    rintro rfl
    rw [← hx] at hle
    exact (not_le.2 (by exact_mod_cast ENat.natCast_lt_top d)) hle
  obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.1 hxtop
  have he : ringKrullDim A = (e : WithBot ℕ∞) := hx.symm
  have := (DenisAxSchanuel.Var.ringKrullDim_eq_trdeg_of_fg (F := C) (A := A) e).1 he
  rw [this]
  rw [he] at hle
  exact_mod_cast (show e ≤ d by exact_mod_cast hle)

/-- A subalgebra generated by part of the generators: elements of `adjoin C (range x)` (`x` a
transcendence basis of `A₁ ≤ A`) map into `adjoin C u` whenever `u ⊇ range x`, and algebraicity over
`adjoin C (range x)` transfers to algebraicity over `adjoin C u`. -/
theorem isAlgebraic_inclusion {S : Type*} [CommRing S] [IsDomain S] [Algebra C S]
    {A₁ A : Subalgebra C S} (h : A₁ ≤ A) {ι : Type*} (x : ι → A₁) (u : Set A)
    (hu : Set.range (Subalgebra.inclusion h ∘ x) ⊆ u)
    (halg : Algebra.IsAlgebraic (Algebra.adjoin C (Set.range x)) A₁) (z : A₁) :
    IsAlgebraic (Algebra.adjoin C u) (Subalgebra.inclusion h z) := by
  classical
  let i := Subalgebra.inclusion h
  have hmem : ∀ t : Algebra.adjoin C (Set.range x), i t ∈ Algebra.adjoin C u := by
    intro t
    have h1 : i t ∈ (Algebra.adjoin C (Set.range x)).map i := Subalgebra.mem_map.2 ⟨_, t.2, rfl⟩
    rw [AlgHom.map_adjoin] at h1
    refine Algebra.adjoin_mono ?_ h1
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact hu ⟨k, rfl⟩
  let φ : Algebra.adjoin C (Set.range x) →ₐ[C] Algebra.adjoin C u :=
    (i.comp (Algebra.adjoin C (Set.range x)).val).codRestrict _ hmem
  have hφ : Function.Injective φ := by
    intro t t' htt
    have := congrArg (fun r : Algebra.adjoin C u => (r : A)) htt
    exact Subtype.ext (Subalgebra.inclusion_injective h this)
  obtain ⟨p, hp0, hpz⟩ := halg.isAlgebraic z
  refine ⟨p.map (φ : Algebra.adjoin C (Set.range x) →+* Algebra.adjoin C u),
    (Polynomial.map_ne_zero_iff hφ).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (Algebra.adjoin C u) A).comp
      (φ : Algebra.adjoin C (Set.range x) →+* Algebra.adjoin C u) =
      (i : A₁ →+* A).comp (algebraMap (Algebra.adjoin C (Set.range x)) A₁) := by
    ext t; rfl
  rw [hcomp]
  have := (Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin C (Set.range x)) A₁)
    (i : A₁ →+* A) z).symm
  refine this.trans ?_
  rw [← Polynomial.aeval_def, hpz, map_zero]

/-- Subadditivity of the transcendence degree. -/
theorem trdeg_adjoin_sum_le {S : Type*} [CommRing S] [IsDomain S] [Algebra C S] {ι κ : Type*}
    (a : ι → S) (b : κ → S) :
    Algebra.trdeg C (Algebra.adjoin C (Set.range (Sum.elim a b))) ≤
      Algebra.trdeg C (Algebra.adjoin C (Set.range a)) +
        Algebra.trdeg C (Algebra.adjoin C (Set.range b)) := by
  classical
  set A := Algebra.adjoin C (Set.range (Sum.elim a b))
  set A₁ := Algebra.adjoin C (Set.range a)
  set A₂ := Algebra.adjoin C (Set.range b)
  have h₁ : A₁ ≤ A := Algebra.adjoin_mono (Set.range_subset_iff.2 fun i => ⟨Sum.inl i, rfl⟩)
  have h₂ : A₂ ≤ A := Algebra.adjoin_mono (Set.range_subset_iff.2 fun i => ⟨Sum.inr i, rfl⟩)
  have : FaithfulSMul C A₁ :=
    (faithfulSMul_iff_algebraMap_injective C A₁).2 (algebraMap C A₁).injective
  have : FaithfulSMul C A₂ :=
    (faithfulSMul_iff_algebraMap_injective C A₂).2 (algebraMap C A₂).injective
  obtain ⟨ι₁, x₁, hx₁⟩ := exists_isTranscendenceBasis' C A₁
  obtain ⟨ι₂, x₂, hx₂⟩ := exists_isTranscendenceBasis' C A₂
  let u : Set A := Set.range (Subalgebra.inclusion h₁ ∘ x₁) ∪ Set.range (Subalgebra.inclusion h₂ ∘ x₂)
  have hg₁ := isAlgebraic_inclusion h₁ x₁ u Set.subset_union_left hx₁.isAlgebraic
  have hg₂ := isAlgebraic_inclusion h₂ x₂ u Set.subset_union_right hx₂.isAlgebraic
  let T : Subalgebra C A :=
    (Subalgebra.algebraicClosure (Algebra.adjoin C u) A).restrictScalars C
  have hT : A ≤ T.map A.val := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨k | k, rfl⟩
    · exact ⟨Subalgebra.inclusion h₁ ⟨a k, Algebra.subset_adjoin ⟨k, rfl⟩⟩, hg₁ _, rfl⟩
    · exact ⟨Subalgebra.inclusion h₂ ⟨b k, Algebra.subset_adjoin ⟨k, rfl⟩⟩, hg₂ _, rfl⟩
  have key : ∀ y : A, IsAlgebraic (Algebra.adjoin C u) y := by
    intro y
    obtain ⟨t, ht, hty⟩ := Subalgebra.mem_map.1 (hT y.2)
    have : t = y := Subtype.ext hty
    rw [← this]
    exact ht
  have : Algebra.IsAlgebraic (Algebra.adjoin C u) A := ⟨key⟩
  calc Algebra.trdeg C A ≤ Cardinal.mk u := Algebra.IsAlgebraic.trdeg_le_cardinalMk C u
    _ ≤ Cardinal.mk (Set.range (Subalgebra.inclusion h₁ ∘ x₁)) +
          Cardinal.mk (Set.range (Subalgebra.inclusion h₂ ∘ x₂)) := Cardinal.mk_union_le _ _
    _ ≤ Cardinal.mk ι₁ + Cardinal.mk ι₂ := add_le_add Cardinal.mk_range_le Cardinal.mk_range_le
    _ = _ := by rw [hx₁.cardinalMk_eq_trdeg, hx₂.cardinalMk_eq_trdeg]

end Dim

/-! ### The product module -/

section Prod

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]
variable (G : ProdModule Fq Kb) {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C]

theorem two_le_order_expSeries_sub (i : Fin G.n) :
    (2 : ℕ∞) ≤ (G.expSeries C i - MvPowerSeries.X i).order := by
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  rw [← FormalCriterion.expSubst_X G C i, FormalCriterion.expSubst_eq]
  have h1 := FormalCriterion.le_order_addSubst_sub (Fintype.card Fq) hQ
    (FormalCriterion.eC (C := C) (G.φ i)) (w := (MvPowerSeries.X i : MvPowerSeries (Fin G.n) C))
    (by simp) 1
  have ha0 : FormalCriterion.eC (C := C) (G.φ i) 0 = 1 := by
    simp [FormalCriterion.eC, DenisAxSchanuel.expCoeff_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_one, ha0, pow_zero, pow_one, map_one, one_mul,
    pow_one] at h1
  set e := DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (C := C) (G.φ i))
    (MvPowerSeries.X i : MvPowerSeries (Fin G.n) C)
  have h2 : (2 : ℕ∞) ≤ (MvPowerSeries.C (FormalCriterion.eC (C := C) (G.φ i) 1) *
      (MvPowerSeries.X i : MvPowerSeries (Fin G.n) C) ^ Fintype.card Fq).order := by
    refine le_trans ?_ MvPowerSeries.le_order_mul
    refine le_trans ?_ (add_le_add zero_le
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (Fintype.card Fq)
      (MvPowerSeries.constantCoeff_X i)))
    rw [zero_add]
    exact_mod_cast hQ
  have : e - MvPowerSeries.X i = (e - (MvPowerSeries.X i + MvPowerSeries.C
      (FormalCriterion.eC (C := C) (G.φ i) 1) * MvPowerSeries.X i ^ Fintype.card Fq)) +
      MvPowerSeries.C (FormalCriterion.eC (C := C) (G.φ i) 1) *
        MvPowerSeries.X i ^ Fintype.card Fq := by ring
  rw [this]
  exact le_trans (le_min (by exact_mod_cast h1) h2) MvPowerSeries.min_order_le_add

theorem eval_eS_eq (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) (f : MvPolynomial (Fin G.n) C) :
    MvPolynomial.eval₂ (algebraMap C (SS C G.n 𝔭)) (G.eS C 𝔭) f =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.aeval (G.expSeries C) f) :=
  FormalCriterion.eval₂_mk G C 𝔭 (G.expSeries C) f

theorem germIdeal_eq (H : Set (Fin G.n → C)) :
    G.germIdeal C H = Ideal.span ((MvPolynomial.aeval (G.expSeries C) :
      MvPolynomial (Fin G.n) C →ₐ[C] MvPowerSeries (Fin G.n) C) ''
        (MvPolynomial.vanishingIdeal C H : Set (MvPolynomial (Fin G.n) C))) := by
  rfl

theorem eval_eS_germ_of_mem (H : Set (Fin G.n → C)) (f : MvPolynomial (Fin G.n) C)
    (hf : f ∈ MvPolynomial.vanishingIdeal C H) :
    MvPolynomial.eval₂ (algebraMap C (SS C G.n (G.germIdeal C H))) (G.eS C (G.germIdeal C H)) f =
      0 := by
  rw [eval_eS_eq, Ideal.Quotient.eq_zero_iff_mem, germIdeal_eq]
  exact Ideal.subset_span ⟨f, hf, rfl⟩

/-- **`𝒪_{H,0} → 𝒪̂_{H,0}` is injective** (in logarithmic coordinates): a polynomial vanishing at
`z = e_G(x)` in `S = C⟦X⟧ ⧸ germIdeal H` vanishes on `H`. -/
theorem mem_vanishingIdeal_of_eval_eS (H : Set (Fin G.n → C))
    (hprime : (MvPolynomial.vanishingIdeal C H).IsPrime) (h0 : (0 : Fin G.n → C) ∈ H)
    (f : MvPolynomial (Fin G.n) C)
    (hf : MvPolynomial.eval₂ (algebraMap C (SS C G.n (G.germIdeal C H)))
      (G.eS C (G.germIdeal C H)) f = 0) :
    f ∈ MvPolynomial.vanishingIdeal C H := by
  rw [eval_eS_eq, Ideal.Quotient.eq_zero_iff_mem, germIdeal_eq] at hf
  have hI0 : MvPolynomial.vanishingIdeal C H ≤ MvPolynomial.idealOfVars (Fin G.n) C := by
    intro g hg
    have hg0 := (MvPolynomial.mem_vanishingIdeal_iff.1 hg) 0 h0
    rw [← pow_one (MvPolynomial.idealOfVars (Fin G.n) C), MvPolynomial.mem_pow_idealOfVars_iff']
    intro d hd
    have : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]; omega
    subst this
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact hg0
  exact mem_of_aeval_mem_span (G.expSeries C) (two_le_order_expSeries_sub G) _ hI0 f hf

/-- An algebraically independent family among the `x_i, e_G(x)_i` bounds `locusTrdeg`. -/
theorem card_le_locusTrdeg (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (s : Finset (Fin G.n ⊕ Fin G.n))
    (hind : AlgebraicIndependent C (fun j : s => G.graphL C 𝔭 j.1)) :
    (s.card : Cardinal) ≤ G.locusTrdeg C 𝔭 := by
  let w := Sum.elim (G.xS C 𝔭) (G.eS C 𝔭)
  have h1 : AlgebraicIndependent C (fun j : s => w j.1) := by
    have : (fun j : s => G.graphL C 𝔭 j.1) =
        (IsScalarTower.toAlgHom C (SS C G.n 𝔭) (LL C G.n 𝔭)) ∘ (fun j : s => w j.1) := by
      funext j; rcases j with ⟨j | j, hj⟩ <;> rfl
    rw [this] at hind
    exact AlgebraicIndependent.of_comp _ hind
  let A := Algebra.adjoin C (Set.range w)
  let y : s → A := fun j => ⟨w j.1, Algebra.subset_adjoin ⟨j.1, rfl⟩⟩
  have h2 : AlgebraicIndependent C y := by
    have : (fun j : s => w j.1) = A.val ∘ y := rfl
    rw [this] at h1
    exact AlgebraicIndependent.of_comp A.val h1
  have := h2.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_coe_finset, Cardinal.lift_natCast, Cardinal.lift_uzero] at this
  exact this

/-- The polynomial `ℓ_c(ν(Y)) = ∑_{i ∈ I_λ} c_i β_i Y_i^{m_i}`. -/
def lieForm (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) : MvPolynomial (Fin G.n) C :=
  ∑ i : G.Idx lam, MvPolynomial.C (algebraMap Kb C ((c i : Kb) * G.β i.1)) *
    MvPolynomial.X i.1 ^ G.m i.1

theorem aeval_lieForm {A : Type*} [CommRing A] [Algebra C A] [Algebra Kb A] [IsScalarTower Kb C A]
    (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (y : Fin G.n → A) :
    MvPolynomial.aeval y (lieForm G (C := C) lam c) = G.form A lam c (G.nu y) := by
  rw [lieForm, FormalCriterion.form_apply]
  simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X, nu,
    ← IsScalarTower.algebraMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The ideal of `S_L` generated by the forms `ℓ_c(ν(Y))`, `c ∈ R`. -/
def lieIdeal (R : G.RelSys) : Ideal (MvPolynomial (Fin G.n) C) :=
  Ideal.span {f | ∃ lam, ∃ c ∈ R.R lam, f = lieForm G lam c}

theorem zeroLocus_lieIdeal_subset (R : G.RelSys) :
    MvPolynomial.zeroLocus C (lieIdeal G (C := C) R) ⊆ R.lieSet C := by
  intro y hy
  rw [MvPolynomial.mem_zeroLocus_iff] at hy
  show G.nu y ∈ R.subspace C
  rw [FormalCriterion.mem_subspace_iff]
  intro lam c hc
  have := hy _ (Ideal.subset_span ⟨lam, c, hc, rfl⟩)
  rw [aeval_lieForm] at this
  exact this

theorem aeval_lieIdeal {A : Type*} [CommRing A] [Algebra C A] [Algebra Kb A] [IsScalarTower Kb C A]
    (R : G.RelSys) (y : Fin G.n → A) (hy : R.Sat y) :
    ∀ f ∈ lieIdeal G (C := C) R, MvPolynomial.aeval y f = 0 := by
  have : lieIdeal G (C := C) R ≤ RingHom.ker (MvPolynomial.aeval (R := C) y).toRingHom := by
    rw [lieIdeal, Ideal.span_le]
    rintro f ⟨lam, c, hc, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_lieForm]
    exact (FormalCriterion.mem_subspace_iff G R _).1 hy lam c hc
  exact fun f hf => RingHom.mem_ker.1 (this hf)

/-- **Upper bound for the locus** of `(x, e_G(x))` when `x` satisfies `R` and `e_G(x)` lies on
`H'`. -/
theorem locusTrdeg_le (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime] (R : G.RelSys)
    (hsat : R.Sat (G.xS C 𝔭)) (H' : Set (Fin G.n → C))
    (hz : ∀ f ∈ MvPolynomial.vanishingIdeal C H',
      MvPolynomial.eval₂ (algebraMap C (SS C G.n 𝔭)) (G.eS C 𝔭) f = 0)
    (d₁ d₂ : ℕ) (h₁ : varDim (R.lieSet C) ≤ d₁) (h₂ : varDim H' ≤ d₂) :
    G.locusTrdeg C 𝔭 ≤ (d₁ : Cardinal) + d₂ := by
  refine le_trans (trdeg_adjoin_sum_le _ _) (add_le_add ?_ ?_)
  · refine trdeg_adjoin_le_of_zeroLocus _ (lieIdeal G R) (aeval_lieIdeal G R _ hsat) d₁ ?_
    exact le_trans (varDim_mono (zeroLocus_lieIdeal_subset G R)) h₁
  · refine trdeg_adjoin_le_of_zeroLocus _ (MvPolynomial.vanishingIdeal C H') ?_ d₂ ?_
    · intro f hf; rw [MvPolynomial.aeval_def]; exact hz f hf
    · rw [varDim_zeroLocus_eq_ringKrullDim]; exact h₂

/-! ### The completed local ring of `H` at `0` (proved in `GermRegular`) -/

/-- The formal germ of a connected algebraic subgroup is integral: `germIdeal H` is prime
(`H` is smooth, so `𝒪̂_{H,0} ≅ C⟦t_1..t_d⟧`). -/
theorem germIdeal_isPrime (H : Set (Fin G.n → C)) (hH : IsConnAlgSubgroup H) :
    (G.germIdeal C H).IsPrime := by
  obtain ⟨d, hd⟩ := GermRegular.exists_varDim_eq H hH.2
  exact (GermRegular.germ_isPrime_and_le_dim H hH (G.expSeries C) (two_le_order_expSeries_sub G)
    d hd).1

/-- `dim 𝒪̂_{H,0} = dim H` (only `≥` is needed). -/
theorem le_ringKrullDim_germ (H : Set (Fin G.n → C)) (hH : IsConnAlgSubgroup H) (d : ℕ)
    (hd : varDim H = (d : WithBot ℕ∞)) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (SS C G.n (G.germIdeal C H)) :=
  (GermRegular.germ_isPrime_and_le_dim H hH (G.expSeries C) (two_le_order_expSeries_sub G)
    d hd).2

/-! ### Assembly -/

/-- **`prop:intrinsic`**, with the inputs `lieSet_isConnAlgSubgroup` (S1, dimension part) and
`special_isConnAlgSubgroup` (S3) as hypotheses. The conclusion is that of the frozen
`intrinsic`. -/
theorem intrinsic_of
    (hS1 : ∀ R : G.RelSys, varDim (R.lieSet C) = (R.dim : WithBot ℕ∞))
    (hS3 : ∀ R : G.RelSys,
      IsConnAlgSubgroup (R.specialSet C) ∧ varDim (R.specialSet C) = (R.dim : WithBot ℕ∞))
    (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (H : Set (Fin G.n → C))
    (hH : IsConnAlgSubgroup H) (d : ℕ) (hd : varDim H = (d : WithBot ℕ∞)) :
    ((2 * d : ℕ) : Cardinal) ≤ G.locusTrdeg C (G.germIdeal C H) ∧
      (G.locusTrdeg C (G.germIdeal C H) = ((2 * d : ℕ) : Cardinal) ↔ G.IsSpecial C H) := by
  set 𝔭 := G.germIdeal C H with h𝔭
  haveI : 𝔭.IsPrime := germIdeal_isPrime G H hH
  have hprime : (MvPolynomial.vanishingIdeal C H).IsPrime := hH.2
  have h0 : (0 : Fin G.n → C) ∈ H := hH.1.zero_mem
  set Lx := G.relSysOf (G.xS C 𝔭)
  have hsatx : Lx.Sat (G.xS C 𝔭) := (G.sat_iff_le_relSysOf _ _).2 fun _ => le_rfl
  have hsub : H ⊆ Lx.specialSet C := by
    intro y hy
    rw [RelSys.specialSet, MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    have h1 := formal_criterion_base G Lx 𝔭 hsatx f hf
    have h2 := mem_vanishingIdeal_of_eval_eS G H hprime h0 f h1
    exact (MvPolynomial.mem_vanishingIdeal_iff.1 h2) y hy
  have hdLx : d ≤ Lx.dim := by
    have := varDim_mono hsub
    rw [hd, (hS3 Lx).2] at this
    exact_mod_cast this
  obtain ⟨s, hs, hind⟩ := formalAS_proof G hP hT 𝔭 d (le_ringKrullDim_germ G H hH d hd)
  have hlow : ((d + Lx.dim : ℕ) : Cardinal) ≤ G.locusTrdeg C 𝔭 := by
    rw [← hs]; exact card_le_locusTrdeg G 𝔭 s hind
  have hfirst : ((2 * d : ℕ) : Cardinal) ≤ G.locusTrdeg C 𝔭 :=
    le_trans (by exact_mod_cast (show 2 * d ≤ d + Lx.dim by omega)) hlow
  refine ⟨hfirst, ⟨fun heq => ?_, fun hspec => ?_⟩⟩
  · rw [heq] at hlow
    have h2 : d + Lx.dim ≤ 2 * d := by exact_mod_cast hlow
    have hLd : Lx.dim = d := by omega
    refine ⟨Lx, ?_⟩
    exact eq_of_subset_of_varDim ⟨hH.1.closed, hH.2⟩ ⟨(hS3 Lx).1.1.closed, (hS3 Lx).1.2⟩ hsub d hd
      (by rw [(hS3 Lx).2, hLd])
  · obtain ⟨R, hR⟩ := hspec
    have hRd : R.dim = d := by
      have := (hS3 R).2
      rw [← hR, hd] at this
      exact_mod_cast this.symm
    have hsatR : R.Sat (G.xS C 𝔭) := by
      refine formal_criterion_mp G R 𝔭 (fun i => MvPowerSeries.X i) (fun i => by simp) ?_
      intro f hf
      simp only [FormalCriterion.expSubst_X]
      have : f ∈ MvPolynomial.vanishingIdeal C H := by
        rw [hR]
        exact MvPolynomial.mem_vanishingIdeal_iff.2 fun y hy =>
          (MvPolynomial.mem_zeroLocus_iff.1 hy) f hf
      exact eval_eS_germ_of_mem G H f this
    have hup := locusTrdeg_le G 𝔭 R hsatR H (fun f hf => eval_eS_germ_of_mem G H f hf) d d
      (by rw [hS1 R, hRd]) (by rw [hd])
    refine le_antisymm ?_ hfirst
    simpa [two_mul] using hup

end Prod

end Intrinsic

end

end WeakZilberPink

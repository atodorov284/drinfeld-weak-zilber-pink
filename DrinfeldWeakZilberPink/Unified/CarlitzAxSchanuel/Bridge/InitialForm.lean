module

public import Mathlib

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Initial forms of multivariate power series (task E14)

For `f ≠ 0` in `C⟦X₁..X_h⟧`, `lead f` is the lowest-degree homogeneous part, as a polynomial. It is
multiplicative (Mathlib: `MvPowerSeries.order_mul`, `homogeneousComponent_mul_of_le_order`). Used to
show that an element of `Frac C⟦X⟧` that is a `p^b`-th power for every `b` is a constant
(`mem_ring_of_forall_pow`, task L3.3a-2).
-/

open MvPowerSeries

namespace CarlitzAxSchanuel.Bridge.InitialForm
variable {C : Type*} [Field C] {h : ℕ}

/-- initial form -/
noncomputable def lead (f : MvPowerSeries (Fin h) C) : MvPolynomial (Fin h) C :=
  truncTotal (f.order.toNat + 1) (homogeneousComponent f.order.toNat f)

theorem coe_lead (f : MvPowerSeries (Fin h) C) :
    ((lead f : MvPolynomial (Fin h) C) : MvPowerSeries (Fin h) C) =
      homogeneousComponent f.order.toNat f := by
  ext d
  rw [MvPolynomial.coeff_coe]
  simp only [lead, coeff_truncTotal_eq_ite, coeff_homogeneousComponent]
  split_ifs <;> first | rfl | omega

theorem order_ne_top {f : MvPowerSeries (Fin h) C} (hf : f ≠ 0) : f.order ≠ ⊤ := fun H =>
  hf (order_eq_top_iff.mp H)

theorem order_natCast {f : MvPowerSeries (Fin h) C} (hf : f ≠ 0) :
    ((f.order.toNat : ℕ) : ℕ∞) = f.order := ENat.natCast_toNat (order_ne_top hf)

theorem lead_mul {f g : MvPowerSeries (Fin h) C} (hf : f ≠ 0) (hg : g ≠ 0) :
    lead (f * g) = lead f * lead g := by
  apply MvPolynomial.coe_injective
  rw [MvPolynomial.coe_mul, coe_lead, coe_lead, coe_lead]
  have h1 : (f * g).order.toNat = f.order.toNat + g.order.toNat := by
    rw [order_mul, ENat.toNat_add (order_ne_top hf) (order_ne_top hg)]
  rw [h1]
  exact homogeneousComponent_mul_of_le_order (le_of_eq (order_natCast hf))
    (le_of_eq (order_natCast hg))

theorem lead_pow {f : MvPowerSeries (Fin h) C} (hf : f ≠ 0) (n : ℕ) :
    lead (f ^ n) = lead f ^ n := by
  induction n with
  | zero =>
    apply MvPolynomial.coe_injective
    rw [pow_zero, pow_zero, coe_lead] 
    have h1 : (1 : MvPowerSeries (Fin h) C).order = 0 := weightedOrder_one _
    rw [h1]
    ext d
    rw [coeff_homogeneousComponent, MvPolynomial.coeff_coe]
    have hc1 : (1 : MvPolynomial (Fin h) C).coeff d = if d = 0 then 1 else 0 := by
      rw [MvPolynomial.coeff_one]; simp [eq_comm]
    rw [hc1, MvPowerSeries.coeff_one]
    by_cases hd : d = 0
    · simp [hd]
    · have : Finsupp.degree d ≠ 0 := fun H => hd ((Finsupp.degree_eq_zero_iff d).mp H)
      simp [hd, this]
  | succ n ih => rw [pow_succ, lead_mul (pow_ne_zero n hf) hf, ih, pow_succ]

theorem lead_ne_zero {f : MvPowerSeries (Fin h) C} (hf : f ≠ 0) : lead f ≠ 0 := by
  intro H
  have := congrArg (fun x : MvPolynomial (Fin h) C => (x : MvPowerSeries (Fin h) C)) H
  rw [coe_lead] at this
  exact homogeneousComponent_of_order (order_natCast hf) (by simpa using this)

/-- an associate of a q-th power has degree divisible by q -/
theorem totalDegree_of_assoc_pow {R : Type*} [Field R] {n : ℕ} {u s : MvPolynomial (Fin n) R}
    (hu : u ≠ 0) (hs : s ≠ 0) (q : ℕ) (hassoc : Associated u (s ^ q)) :
    u.totalDegree = q * s.totalDegree := by
  obtain ⟨v, hv⟩ := hassoc
  have hv' : IsUnit (v : MvPolynomial (Fin n) R) := v.isUnit
  obtain ⟨r, hr, hrv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hv'
  have hv0 : (v : MvPolynomial (Fin n) R) ≠ 0 := hv'.ne_zero
  have h1 : (u * v).totalDegree = u.totalDegree + (v : MvPolynomial (Fin n) R).totalDegree :=
    MvPolynomial.totalDegree_mul_of_isDomain hu hv0
  have h2 : (v : MvPolynomial (Fin n) R).totalDegree = 0 := by
    rw [hrv]; exact MvPolynomial.totalDegree_C r
  have h3 : ∀ m : ℕ, (s ^ m).totalDegree = m * s.totalDegree := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero m hs) hs, ih]; ring
  rw [← h3 q, ← hv, h1, h2, add_zero]

/-- Over a UFD with degree: if `u / w` is a `p^k`-th power of a fraction for every `k`,
then `u = c w` for a constant `c`. -/
theorem ufd_const {R : Type*} [Field R] {n : ℕ} (p : ℕ) (hp : p.Prime)
    (u w : MvPolynomial (Fin n) R) (hw : w ≠ 0)
    (hpow : ∀ k : ℕ, ∃ s t : MvPolynomial (Fin n) R, t ≠ 0 ∧ u * t ^ (p ^ k) = s ^ (p ^ k) * w) :
    ∃ c : R, u = MvPolynomial.C c * w := by
  classical
  by_cases hu : u = 0
  · exact ⟨0, by simp [hu]⟩
  obtain ⟨u1, w1, c', hrel, hcu, hcw⟩ := UniqueFactorizationMonoid.exists_reduced_factors' u w hw
  have hc'0 : c' ≠ 0 := fun h => hw (by rw [← hcw, h, zero_mul])
  have hu1 : u1 ≠ 0 := fun h => hu (by rw [← hcu, h, mul_zero])
  have hw1 : w1 ≠ 0 := fun h => hw (by rw [← hcw, h, mul_zero])
  -- the degrees of `u1` and `w1` are divisible by every `p^k`
  have hdeg : ∀ k, (p ^ k) ∣ u1.totalDegree ∧ (p ^ k) ∣ w1.totalDegree := by
    intro k
    obtain ⟨s, t, ht, hst⟩ := hpow k
    have hs : s ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ hp.ne_zero), zero_mul] at hst
      exact (mul_ne_zero hu (pow_ne_zero _ ht)) hst
    obtain ⟨s1, t1, e, hrel2, hes, het⟩ := UniqueFactorizationMonoid.exists_reduced_factors' s t ht
    have he0 : e ≠ 0 := fun h => ht (by rw [← het, h, zero_mul])
    have hs1 : s1 ≠ 0 := fun h => hs (by rw [← hes, h, mul_zero])
    have ht1 : t1 ≠ 0 := fun h => ht (by rw [← het, h, mul_zero])
    have heq : u1 * t1 ^ (p ^ k) = s1 ^ (p ^ k) * w1 := by
      have h1 : (c' * e ^ (p ^ k)) * (u1 * t1 ^ (p ^ k)) = (c' * e ^ (p ^ k)) * (s1 ^ (p ^ k) * w1) := by
        calc (c' * e ^ (p ^ k)) * (u1 * t1 ^ (p ^ k)) = (c' * u1) * (e * t1) ^ (p ^ k) := by ring
          _ = u * t ^ (p ^ k) := by rw [hcu, het]
          _ = s ^ (p ^ k) * w := hst
          _ = (e * s1) ^ (p ^ k) * (c' * w1) := by rw [hes, hcw]
          _ = (c' * e ^ (p ^ k)) * (s1 ^ (p ^ k) * w1) := by ring
      exact mul_left_cancel₀ (mul_ne_zero hc'0 (pow_ne_zero _ he0)) h1
    have hr1 : IsRelPrime (s1 ^ (p ^ k)) (t1 ^ (p ^ k)) := hrel2.pow
    -- u1 ~ s1^q
    have hd1 : u1 ∣ s1 ^ (p ^ k) := by
      have : u1 ∣ s1 ^ (p ^ k) * w1 := ⟨t1 ^ (p ^ k), heq.symm⟩
      exact hrel.dvd_of_dvd_mul_right this
    have hd2 : s1 ^ (p ^ k) ∣ u1 := by
      have : s1 ^ (p ^ k) ∣ u1 * t1 ^ (p ^ k) := ⟨w1, heq⟩
      exact hr1.dvd_of_dvd_mul_right this
    have hassocu : Associated u1 (s1 ^ (p ^ k)) := associated_of_dvd_dvd hd1 hd2
    -- w1 ~ t1^q
    have hd3 : w1 ∣ t1 ^ (p ^ k) := by
      have : w1 ∣ u1 * t1 ^ (p ^ k) := ⟨s1 ^ (p ^ k), by rw [heq]; ring⟩
      exact hrel.symm.dvd_of_dvd_mul_left this
    have hd4 : t1 ^ (p ^ k) ∣ w1 := by
      have : t1 ^ (p ^ k) ∣ s1 ^ (p ^ k) * w1 := ⟨u1, by rw [← heq]; ring⟩
      exact hr1.symm.dvd_of_dvd_mul_left this
    have hassocw : Associated w1 (t1 ^ (p ^ k)) := associated_of_dvd_dvd hd3 hd4
    exact ⟨⟨s1.totalDegree, (totalDegree_of_assoc_pow hu1 hs1 _ hassocu)⟩,
      ⟨t1.totalDegree, (totalDegree_of_assoc_pow hw1 ht1 _ hassocw)⟩⟩
  have hzero : ∀ D : ℕ, (∀ k, (p ^ k) ∣ D) → D = 0 := by
    intro D hD
    have h1 := hD D
    have h2 : D < p ^ D := Nat.lt_pow_self hp.one_lt
    exact Nat.eq_zero_of_dvd_of_lt h1 h2
  have hc1 : u1 = MvPolynomial.C (u1.coeff 0) := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
    (hzero _ fun k => (hdeg k).1)
  have hc2 : w1 = MvPolynomial.C (w1.coeff 0) := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).mp
    (hzero _ fun k => (hdeg k).2)
  set c1 := u1.coeff 0
  set c2 := w1.coeff 0
  have hc20 : c2 ≠ 0 := by
    intro h0
    exact hw1 (by rw [hc2, h0]; simp)
  refine ⟨c1 / c2, ?_⟩
  rw [← hcu, ← hcw, hc1, hc2]
  rw [show MvPolynomial.C (c1 / c2) * (c' * MvPolynomial.C c2) = c' * (MvPolynomial.C (c1 / c2) * MvPolynomial.C c2) by ring,
    ← map_mul, div_mul_cancel₀ _ hc20]

theorem ordN_mul {f g : MvPowerSeries (Fin h) C} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order.toNat = f.order.toNat + g.order.toNat := by
  rw [order_mul, ENat.toNat_add (order_ne_top hf) (order_ne_top hg)]

theorem ordN_pow {f : MvPowerSeries (Fin h) C} (hf : f ≠ 0) (n : ℕ) :
    (f ^ n).order.toNat = n * f.order.toNat := by
  induction n with
  | zero =>
    have h1 : (1 : MvPowerSeries (Fin h) C).order = 0 := weightedOrder_one _
    simp [h1]
  | succ n ih => rw [pow_succ, ordN_mul (pow_ne_zero n hf) hf, ih]; ring

section main
variable (p : ℕ) [Fact p.Prime]

/-- the orders of numerator and denominator agree. -/
theorem order_eq_of_pow {a b : MvPowerSeries (Fin h) C} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : ∀ k : ℕ, ∃ a' b' : MvPowerSeries (Fin h) C, b' ≠ 0 ∧ a * b' ^ (p ^ k) = a' ^ (p ^ k) * b) :
    a.order = b.order := by
  have key : ∀ k : ℕ, ((p ^ k : ℕ) : ℤ) ∣ ((a.order.toNat : ℤ) - b.order.toNat) := by
    intro k
    obtain ⟨a', b', hb', hh⟩ := hy k
    have ha' : a' ≠ 0 := by
      rintro rfl
      rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul] at hh
      exact mul_ne_zero ha (pow_ne_zero _ hb') hh
    have h1 : (a * b' ^ (p ^ k)).order.toNat = (a' ^ (p ^ k) * b).order.toNat := by rw [hh]
    rw [ordN_mul ha (pow_ne_zero _ hb'), ordN_mul (pow_ne_zero _ ha') hb, ordN_pow hb',
      ordN_pow ha'] at h1
    refine ⟨(a'.order.toNat : ℤ) - b'.order.toNat, ?_⟩
    have h2 : ((a.order.toNat + p ^ k * b'.order.toNat : ℕ) : ℤ) =
        ((p ^ k * a'.order.toNat + b.order.toNat : ℕ) : ℤ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  have hD : (a.order.toNat : ℤ) - b.order.toNat = 0 := by
    set D : ℤ := (a.order.toNat : ℤ) - b.order.toNat
    have hlt : D.natAbs < p ^ D.natAbs := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    have hdvd : ((p ^ D.natAbs : ℕ) : ℤ) ∣ D := key _
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by
      rw [Int.abs_eq_natAbs]; exact_mod_cast hlt)
    exact this
  have : a.order.toNat = b.order.toNat := by omega
  rw [← order_natCast ha, ← order_natCast hb, this]


theorem lead_const {a b : MvPowerSeries (Fin h) C} (ha : a ≠ 0) (hb : b ≠ 0)
    (hy : ∀ k : ℕ, ∃ a' b' : MvPowerSeries (Fin h) C, b' ≠ 0 ∧ a * b' ^ (p ^ k) = a' ^ (p ^ k) * b) :
    ∃ c : C, lead a = MvPolynomial.C c * lead b := by
  refine ufd_const p (Fact.out) (lead a) (lead b) (lead_ne_zero hb) fun k => ?_
  obtain ⟨a', b', hb', hh⟩ := hy k
  have ha' : a' ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul] at hh
    exact mul_ne_zero ha (pow_ne_zero _ hb') hh
  refine ⟨lead a', lead b', lead_ne_zero hb', ?_⟩
  have := congrArg lead hh
  rw [lead_mul ha (pow_ne_zero _ hb'), lead_pow hb', lead_mul (pow_ne_zero _ ha') hb,
    lead_pow ha'] at this
  exact this

theorem order_sub_gt {a b : MvPowerSeries (Fin h) C} (ha : a ≠ 0) (hb : b ≠ 0)
    (hord : a.order = b.order) {c : C} (hc : lead a = MvPolynomial.C c * lead b) :
    ((b.order.toNat + 1 : ℕ) : ℕ∞) ≤ (a - MvPowerSeries.C c * b).order := by
  apply nat_le_order
  intro d hd
  rw [map_sub, MvPowerSeries.coeff_C_mul]
  have hna : a.order.toNat = b.order.toNat := by rw [hord]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | heq
  · have h1 : coeff d a = 0 := coeff_of_lt_order (by
      rw [hord, ← order_natCast hb]; exact_mod_cast hlt)
    have h2 : coeff d b = 0 := coeff_of_lt_order (by
      rw [← order_natCast hb]; exact_mod_cast hlt)
    rw [h1, h2]; simp
  · have h1 : coeff d a = (lead a).coeff d := by
      rw [← MvPolynomial.coeff_coe, coe_lead, coeff_homogeneousComponent, if_pos (by rw [hna]; exact heq)]
    have h2 : coeff d b = (lead b).coeff d := by
      rw [← MvPolynomial.coeff_coe, coe_lead, coeff_homogeneousComponent, if_pos heq]
    rw [h1, h2, hc, MvPolynomial.coeff_C_mul, sub_self]


variable [CharP C p] [PerfectRing C p]

theorem E14main (y : FractionRing (MvPowerSeries (Fin h) C))
    (hy : ∀ b : ℕ, ∃ z, y = z ^ (p ^ b)) :
    ∃ f : MvPowerSeries (Fin h) C,
      y = algebraMap (MvPowerSeries (Fin h) C) (FractionRing (MvPowerSeries (Fin h) C)) f ∧
        ∀ b : ℕ, ∃ g : MvPowerSeries (Fin h) C, f = g ^ (p ^ b) := by
  classical
  set A := MvPowerSeries (Fin h) C with hA
  haveI hAdom : IsDomain A := NoZeroDivisors.to_isDomain _
  haveI hcharA : CharP A p := charP_of_injective_ringHom (MvPowerSeries.C (σ := Fin h) (R := C)).injective p
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hroot : ∀ (c : C) (k : ℕ), ∃ r : C, r ^ (p ^ k) = c := fun c k =>
    (iterateFrobeniusEquiv C p k).surjective c |>.imp fun r hr => by
      simpa [iterateFrobenius_def] using hr
  have hinj := IsFractionRing.injective A (FractionRing A)
  by_cases ha0 : a = 0
  · refine ⟨0, by simp [ha0], fun k => ⟨0, ?_⟩⟩
    rw [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  have hy' : ∀ k : ℕ, ∃ a' b' : A, b' ≠ 0 ∧ a * b' ^ (p ^ k) = a' ^ (p ^ k) * b := by
    intro k
    obtain ⟨z, hz⟩ := hy k
    obtain ⟨a', b', hb', rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hb0' : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
    refine ⟨a', b', hb0', hinj ?_⟩
    have hbL : algebraMap A (FractionRing A) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0
    have hbL' : algebraMap A (FractionRing A) b' ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0'
    rw [div_pow] at hz
    rw [div_eq_div_iff hbL (pow_ne_zero _ hbL')] at hz
    simpa [map_mul, map_pow] using hz
  have hord := order_eq_of_pow p ha0 hb0 hy'
  obtain ⟨c, hc⟩ := lead_const p ha0 hb0 hy'
  have hgt := order_sub_gt ha0 hb0 hord hc
  have key : a - MvPowerSeries.C c * b = 0 := by
    by_contra hg
    have hy'' : ∀ k : ℕ, ∃ a'' b'' : A, b'' ≠ 0 ∧
        (a - MvPowerSeries.C c * b) * b'' ^ (p ^ k) = a'' ^ (p ^ k) * b := by
      intro k
      obtain ⟨a', b', hb', hh⟩ := hy' k
      obtain ⟨r, hr⟩ := hroot c k
      refine ⟨a' - MvPowerSeries.C r * b', b', hb', ?_⟩
      rw [sub_pow_char_pow, mul_pow, ← map_pow, hr]
      linear_combination hh
    have := order_eq_of_pow p hg hb0 hy''
    have h3 : ((b.order.toNat + 1 : ℕ) : ℕ∞) ≤ ((b.order.toNat : ℕ) : ℕ∞) :=
      hgt.trans (by rw [this]; exact (order_natCast hb0).ge)
    exact absurd (ENat.coe_le_coe.mp h3) (by omega)
  have hac : a = MvPowerSeries.C c * b := sub_eq_zero.mp key
  refine ⟨MvPowerSeries.C c, ?_, fun k => ?_⟩
  · have hbL : algebraMap A (FractionRing A) b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0
    rw [hac, map_mul]
    exact mul_div_cancel_right₀ _ hbL
  · obtain ⟨r, hr⟩ := hroot c k
    exact ⟨MvPowerSeries.C r, by rw [← map_pow, hr]⟩

end main
end CarlitzAxSchanuel.Bridge.InitialForm

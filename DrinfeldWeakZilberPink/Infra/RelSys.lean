module

public import DrinfeldWeakZilberPink.Foundations.Defs
public import DrinfeldWeakZilberPink.Foundations.Audit.Sanity
public import DrinfeldWeakZilberPink.Unified.Drinfeld.PhaseC

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Relation systems and the map `ν` (task I4)

Infrastructure for `goals/weak-zilber-pink/STATEMENTS.md` §4, task I4, and the leaves of proposal
P4 of `goals/weak-zilber-pink/reviews/statement-audit-1.md`.

* `m_eq_pow`: `m_i = p^k` with `p = ringChar Fq` (from `m_i = [E_i : k]_i` and `m_i ≠ 0`).
* `β_ne_zero`: `β_i ≠ 0` (`lem:separable`: a nonzero morphism has nonzero differential).
* `nu_add`, `nuHom`, `nu_map`, `nu_eq_zero_iff`, ...: `ν` is additive (a Frobenius power times a
  constant in each coordinate), commutes with `Kb`-algebra maps, and is injective on reduced rings.
* `mem_relSysOf_iff` and its analogues: the `E_λ`-span in `relSysPred` adds nothing (span trick).
* `dim_add_card`: `dim L = n - |R|`, `|R| = ∑_λ dim_{E_λ} R_λ` (`RelSys.card`).
* `subspace_interL_sumL_proof`: discharges the frozen `subspace_interL_sumL`.
-/

namespace WeakZilberPink

open DenisAxSchanuel

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type*} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)

namespace ProdModule

/-! ### `β_i ≠ 0` and `m_i = p^k` -/

/-- `β_i = dQ_i ≠ 0` (`lem:separable`). -/
theorem β_ne_zero (i : Fin G.n) : G.β i ≠ 0 :=
  IsMorphG.coeff_zero_ne_zero (G.cd.iso_morph i) (G.cd.iso_ne i)

omit [Fintype Fq] in
theorem charP_ratFunc : CharP (RatFunc Fq) (ringChar Fq) :=
  charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective _

theorem charP_Kb : CharP Kb (ringChar Fq) := by
  have := charP_ratFunc (Fq := Fq)
  exact charP_of_injective_algebraMap (algebraMap (RatFunc Fq) Kb).injective _

theorem ringChar_prime : (ringChar Fq).Prime := CharP.char_is_prime Fq _

/-- `m_i = p^k`, `p = char Fq`: `m_i` is the (finite, nonzero) inseparable degree of `E_i / k`. -/
theorem m_eq_pow (i : Fin G.n) : ∃ k : ℕ, G.m i = ringChar Fq ^ k := by
  classical
  set E := endField (G.φ i)
  set S := separableClosure (RatFunc Fq) E
  have hm : G.m i = Field.finInsepDegree (RatFunc Fq) E := (G.N i).m_eq
  have h0 : Field.finInsepDegree (RatFunc Fq) E ≠ 0 := hm ▸ G.m_ne_zero i
  rw [Field.finInsepDegree_def'] at h0
  have hlt : Field.insepDegree (RatFunc Fq) E < Cardinal.aleph0 := (Cardinal.toNat_ne_zero.1 h0).2
  have : Module.Free S E := Module.Free.of_divisionRing S E
  have : Module.Finite S E := Module.rank_lt_aleph0_iff.1 hlt
  have : Algebra.IsAlgebraic S E := Algebra.IsAlgebraic.of_finite S E
  have : Algebra.IsAlgebraic (RatFunc Fq) E := Algebra.IsAlgebraic.trans (RatFunc Fq) S E
  have : IsPurelyInseparable S E := separableClosure.isPurelyInseparable (RatFunc Fq) E
  have := ringChar_prime (Fq := Fq)
  have : Fact (ringChar Fq).Prime := ⟨ringChar_prime⟩
  have : CharP (RatFunc Fq) (ringChar Fq) := charP_ratFunc
  have : CharP S (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap (RatFunc Fq) S).injective _
  have : ExpChar S (ringChar Fq) := ExpChar.prime ringChar_prime
  obtain ⟨k, hk⟩ := IsPurelyInseparable.finrank_eq_pow S E (ringChar Fq)
  refine ⟨k, ?_⟩
  rw [hm, Field.finInsepDegree_def', ← hk]
  rfl

/-! ### `ν` is additive -/

section Nu

variable {A : Type*} [CommRing A] [Algebra Kb A]

/-- `a ↦ a^{m_i}` is additive in every `Kb`-algebra. -/
theorem add_pow_m (i : Fin G.n) (a b : A) : (a + b) ^ G.m i = a ^ G.m i + b ^ G.m i := by
  obtain ⟨k, hk⟩ := G.m_eq_pow i
  rw [hk]
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : Fact (ringChar Fq).Prime := ⟨ringChar_prime⟩
  have : CharP Kb (ringChar Fq) := charP_Kb (Fq := Fq) (Kb := Kb)
  have : CharP A (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Kb A).injective _
  exact add_pow_char_pow a b _ _

theorem nu_apply (x : Fin G.n → A) (i : Fin G.n) :
    G.nu x i = algebraMap Kb A (G.β i) * x i ^ G.m i := rfl

theorem nu_zero : G.nu (0 : Fin G.n → A) = 0 := by
  funext i
  simp [nu, zero_pow (G.m_ne_zero i)]

theorem nu_add (x y : Fin G.n → A) : G.nu (x + y) = G.nu x + G.nu y := by
  funext i
  simp only [nu, Pi.add_apply, G.add_pow_m, mul_add]

/-- `ν` as an additive map (in particular `ν(-x) = -ν(x)`, `ν(x - y) = ν(x) - ν(y)`). -/
def nuHom (A : Type*) [CommRing A] [Algebra Kb A] : (Fin G.n → A) →+ (Fin G.n → A) where
  toFun := G.nu
  map_zero' := G.nu_zero
  map_add' := G.nu_add

@[simp] theorem nuHom_apply (x : Fin G.n → A) : G.nuHom A x = G.nu x := rfl

theorem nu_neg (x : Fin G.n → A) : G.nu (-x) = -G.nu x := (G.nuHom A).map_neg x

theorem nu_sub (x y : Fin G.n → A) : G.nu (x - y) = G.nu x - G.nu y := (G.nuHom A).map_sub x y

theorem nu_sum {ι : Type*} (s : Finset ι) (x : ι → Fin G.n → A) :
    G.nu (∑ j ∈ s, x j) = ∑ j ∈ s, G.nu (x j) := map_sum (G.nuHom A) x s

/-- Each coordinate of `ν` is a constant times a power of Frobenius:
`ν(x)_i = β_i · Frob^k(x_i)` with `m_i = p^k`. -/
theorem nu_eq_iterateFrobenius [ExpChar A (ringChar Fq)] (i : Fin G.n) :
    ∃ k : ℕ, ∀ x : Fin G.n → A,
      G.nu x i = algebraMap Kb A (G.β i) * iterateFrobenius A (ringChar Fq) k (x i) := by
  obtain ⟨k, hk⟩ := G.m_eq_pow i
  exact ⟨k, fun x => by rw [nu_apply, iterateFrobenius_def, hk]⟩

/-- `ν` commutes with `Kb`-algebra maps. -/
theorem nu_map {B : Type*} [CommRing B] [Algebra Kb B] (f : A →ₐ[Kb] B) (x : Fin G.n → A) :
    G.nu (fun i => f (x i)) = fun i => f (G.nu x i) := by
  funext i
  simp [nu, map_mul, map_pow, AlgHom.commutes]

/-- In a reduced ring, `ν(x) = 0 ↔ x = 0`. -/
theorem nu_eq_zero_iff [IsReduced A] (x : Fin G.n → A) : G.nu x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, nu_zero]⟩
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  funext i
  have h1 := congrFun h i
  simp only [nu, Pi.zero_apply] at h1
  have hu : IsUnit (algebraMap Kb A (G.β i)) := (IsUnit.mk0 _ (G.β_ne_zero i)).map _
  have h2 : x i ^ G.m i = 0 := (hu.mul_right_eq_zero).1 h1
  exact IsReduced.eq_zero _ ⟨_, h2⟩

/-- `ν` is injective on reduced rings. -/
theorem nu_injective [IsReduced A] : Function.Injective (G.nu (A := A)) := by
  intro x y h
  have : G.nu (x - y) = 0 := by rw [nu_sub, h, sub_self]
  exact sub_eq_zero.1 ((G.nu_eq_zero_iff _).1 this)

end Nu

/-! ### The span trick: `relSysPred` is the set of relations -/

section Span

variable {A : Type*} [CommRing A] [Algebra Kb A]

theorem form_add (lam : Fin G.cd.ℓ) (c c' : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form A lam (c + c') v = G.form A lam c v + G.form A lam c' v := by
  simp only [form_apply, Pi.add_apply, IntermediateField.coe_add, map_add, add_mul,
    Finset.sum_add_distrib]

theorem form_smul (lam : Fin G.cd.ℓ) (e : G.E lam) (c : G.Idx lam → G.E lam) (v : Fin G.n → A) :
    G.form A lam (e • c) v = algebraMap Kb A (e : Kb) * G.form A lam c v := by
  simp only [form_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_mul, map_mul,
    mul_assoc, Finset.mul_sum]

theorem form_zero (lam : Fin G.cd.ℓ) (v : Fin G.n → A) : G.form A lam 0 v = 0 := by
  simp [form_apply]

/-- If the predicate `P` is closed under `0`, `+` and multiplication by constants of `Kb`, the span
in `relSysPred` adds nothing. -/
theorem mem_relSysPred_iff (P : A → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (e : Kb) (a : A), P a → P (algebraMap Kb A e * a)) (x : Fin G.n → A)
    (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    c ∈ (G.relSysPred P x).R lam ↔ P (G.form A lam c (G.nu x)) := by
  refine ⟨fun hc => ?_, fun hc => Submodule.subset_span hc⟩
  induction hc using Submodule.span_induction with
  | mem c hc => exact hc
  | zero => rw [form_zero]; exact h0
  | add c c' _ _ h h' => rw [form_add]; exact hadd _ _ h h'
  | smul e c _ h => rw [form_smul]; exact hsmul _ _ h

/-- `R(x)` (`L_x = R(x)^⊥`) is exactly the set of relations satisfied by `ν(x)`. -/
theorem mem_relSysOf_iff (x : Fin G.n → A) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    c ∈ (G.relSysOf x).R lam ↔ G.form A lam c (G.nu x) = 0 :=
  by
  unfold relSysOf
  exact G.mem_relSysPred_iff _ (by simp) (fun a b ha hb => by simp_all)
    (fun e a ha => by simp_all) x lam c

theorem relSysOf_R_coe (x : Fin G.n → A) (lam : Fin G.cd.ℓ) :
    ((G.relSysOf x).R lam : Set (G.Idx lam → G.E lam)) = {c | G.form A lam c (G.nu x) = 0} :=
  Set.ext fun c => G.mem_relSysOf_iff x lam c

/-- `x` satisfies `R` iff `R ≤ R(x)` blockwise. -/
theorem sat_iff_le_relSysOf (R : G.RelSys) (x : Fin G.n → A) :
    R.Sat x ↔ ∀ lam, R.R lam ≤ (G.relSysOf x).R lam := by
  refine ⟨fun h lam => G.le_relSysOf R x h lam, fun h => ?_⟩
  refine (G.mem_subspace_iff R _).2 fun lam c hc => ?_
  exact (G.mem_relSysOf_iff x lam c).1 (h lam hc)

/-- `L_Z` is the set of relations `c` with `ℓ_c(u - a) = 0` for all `u ∈ Z`. -/
theorem mem_relSysSet_iff {C : Type*} [Field C] [Algebra Kb C] (Z : Set (Fin G.n → C))
    (a : Fin G.n → C) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) :
    c ∈ (G.relSysSet Z a).R lam ↔ ∀ u ∈ Z, G.form C lam c (G.nu (u - a)) = 0 := by
  refine ⟨fun hc u hu => ?_, fun hc => Submodule.subset_span hc⟩
  exact G.form_eq_zero_of_mem_span lam _ _
    (fun c (hc : ∀ u ∈ Z, G.form C lam c (G.nu (u - a)) = 0) => hc u hu) c hc

/-- `R_F(x)` is the set of relations `c` with `ℓ_c(x) ∈ F` (constant field of `D`). -/
theorem mem_relSysModConst_iff {K : Type*} [Field K] [Algebra Kb K] {h : ℕ} (H : HSField Kb K h)
    (x : Fin G.n → K) (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam)
    (hKb : ∀ e : Kb, algebraMap Kb K e ∈ H.constField) :
    c ∈ (G.relSysModConst H x).R lam ↔ G.form K lam c (G.nu x) ∈ H.constField :=
  G.mem_relSysPred_iff _ H.constField.zero_mem (fun _ _ => H.constField.add_mem)
    (fun e _ ha => H.constField.mul_mem (hKb e) ha) x lam c

/-- `R_∞` is the set of relations holding for `U`-almost all `N`. -/
theorem mem_honestRelSys_iff {ι : Type*} (U : Ultrafilter ι) (C : ι → Type*) [∀ N, Field (C N)]
    [∀ N, Algebra Kb (C N)] (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) (lam : Fin G.cd.ℓ)
    (c : G.Idx lam → G.E lam) :
    c ∈ (G.honestRelSys U C 𝔭).R lam ↔
      ∀ᶠ N in (U : Filter ι), G.form (SS (C N) G.n (𝔭 N)) lam c (G.nu (G.xS (C N) (𝔭 N))) = 0 := by
  refine ⟨fun hc => ?_, fun hc => Submodule.subset_span hc⟩
  induction hc using Submodule.span_induction with
  | mem c hc => exact hc
  | zero => exact Filter.Eventually.of_forall fun N => G.form_zero lam _
  | add c c' _ _ h h' =>
    filter_upwards [h, h'] with N hN hN'
    rw [form_add, hN, hN', add_zero]
  | smul e c _ h =>
    filter_upwards [h] with N hN
    rw [form_smul, hN, mul_zero]

end Span

/-! ### Monotonicity and `L ∩ L'` -/

namespace RelSys

variable {G}

/-- `|R| = ∑_λ dim_{E_λ} R_λ`, the number of independent relations. -/
def card (R : G.RelSys) : ℕ := ∑ lam, Module.finrank (G.E lam) (R.R lam)

end RelSys

theorem subspace_anti {R R' : G.RelSys} (h : ∀ lam, R.R lam ≤ R'.R lam) (A : Type*) [CommRing A]
    [Algebra Kb A] : R'.subspace A ≤ R.subspace A := fun v hv =>
  (G.mem_subspace_iff R v).2 fun lam c hc => (G.mem_subspace_iff R' v).1 hv lam c (h lam hc)

/-- `interL` encodes `L ∩ L'`, over every `Kb`-algebra. -/
theorem subspace_interL (R R' : G.RelSys) (A : Type*) [CommRing A] [Algebra Kb A] :
    (R.interL R').subspace A = R.subspace A ⊓ R'.subspace A := by
  refine le_antisymm (le_inf (G.subspace_anti (fun lam => le_sup_left) A)
    (G.subspace_anti (fun lam => le_sup_right) A)) fun v hv => ?_
  refine (G.mem_subspace_iff _ v).2 fun lam c hc => ?_
  refine G.form_eq_zero_of_mem_span lam v (R.R lam ∪ R'.R lam) ?_ c ?_
  · rintro c (hc | hc)
    · exact (G.mem_subspace_iff R v).1 hv.1 lam c hc
    · exact (G.mem_subspace_iff R' v).1 hv.2 lam c hc
  · exact (sup_le (fun d hd => Submodule.subset_span (Or.inl hd))
      (fun d hd => Submodule.subset_span (Or.inr hd)) : R.R lam ⊔ R'.R lam ≤ _) hc

/-! ### `dim L = n - |R|` -/

section Dim

/-- The vector of `Kb^n` of a relation `c ∈ E_λ^{I_λ}` (zero outside `I_λ`): `ℓ_c = ⟨relVec c, ·⟩`. -/
def relVec (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) : Fin G.n → Kb := fun i =>
  if h : G.cd.cls i = lam then (c ⟨i, h⟩ : Kb) else 0

theorem form_eq_dotProduct (lam : Fin G.cd.ℓ) (c : G.Idx lam → G.E lam) (v : Fin G.n → Kb) :
    G.form Kb lam c v = dotProduct (G.relVec lam c) v := by
  classical
  rw [form_apply, dotProduct,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => G.cd.cls i = lam)]
  have h2 : ∑ i : {i // ¬ G.cd.cls i = lam}, G.relVec lam c i * v i = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [relVec, i.2]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [relVec, i.2]

theorem relVec_apply_of_cls {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) (i : G.Idx lam) :
    G.relVec lam c i.1 = (c i : Kb) := by
  simp [relVec, i.2]

theorem relVec_apply_of_ne {lam : Fin G.cd.ℓ} (c : G.Idx lam → G.E lam) (i : Fin G.n)
    (h : G.cd.cls i ≠ lam) : G.relVec lam c i = 0 := by
  simp [relVec, h]

variable {G}

/-- The index type of the chosen relation basis: pairs `(λ, j)`, `j < dim_{E_λ} R_λ`. -/
abbrev RelSys.BIdx (R : G.RelSys) : Type :=
  Σ lam : Fin G.cd.ℓ, Fin (Module.finrank (G.E lam) (R.R lam))

/-- The vectors of `Kb^n` of a chosen `E_λ`-basis of each `R_λ`. -/
def RelSys.basisVec (R : G.RelSys) (x : R.BIdx) : Fin G.n → Kb :=
  G.relVec x.1 ((Module.finBasis (G.E x.1) (R.R x.1) x.2 : R.R x.1) : G.Idx x.1 → G.E x.1)

theorem RelSys.mem_subspace_iff_basisVec (R : G.RelSys) (v : Fin G.n → Kb) :
    v ∈ R.subspace Kb ↔ ∀ x : R.BIdx, dotProduct (R.basisVec x) v = 0 := by
  rw [G.mem_subspace_iff]
  refine ⟨fun h x => ?_, fun h lam c hc => ?_⟩
  · rw [RelSys.basisVec, ← form_eq_dotProduct]
    exact h x.1 _ (Submodule.coe_mem _)
  · let b := Module.finBasis (G.E lam) (R.R lam)
    have hspan : Submodule.span (G.E lam) (Set.range ((R.R lam).subtype ∘ b)) = R.R lam := by
      rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
        Submodule.range_subtype]
    rw [← hspan] at hc
    refine G.form_eq_zero_of_mem_span lam v _ ?_ c hc
    rintro _ ⟨j, rfl⟩
    rw [form_eq_dotProduct]
    exact h ⟨lam, j⟩

set_option synthInstance.maxHeartbeats 200000 in
theorem RelSys.linearIndependent_basisVec (R : G.RelSys) :
    LinearIndependent Kb R.basisVec := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg x
  obtain ⟨μ, j⟩ := x
  let b := Module.finBasis (G.E μ) (R.R μ)
  let w : Fin (Module.finrank (G.E μ) (R.R μ)) → G.Idx μ → G.E μ := (R.R μ).subtype ∘ b
  have hw : LinearIndependent (G.E μ) w :=
    b.linearIndependent.map' (R.R μ).subtype (Submodule.ker_subtype _)
  have : FaithfulSMul (G.E μ) Kb :=
    (faithfulSMul_iff_algebraMap_injective (G.E μ) Kb).2 (algebraMap (G.E μ) Kb).injective
  have hw' := (linearIndependent_algebraMap_comp_iff (S := Kb)).2 hw
  rw [Fintype.linearIndependent_iff] at hw'
  refine hw' (fun j => g ⟨μ, j⟩) ?_ j
  funext i
  have := congrFun hg i.1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
  rw [Fintype.sum_sigma, Finset.sum_eq_single μ] at this
  · simpa [RelSys.basisVec, relVec_apply_of_cls, w, b] using this
  · intro lam _ hlam
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [RelSys.basisVec, relVec_apply_of_ne _ _ _ (by rw [i.2]; exact Ne.symm hlam), mul_zero]
  · simp

theorem RelSys.card_BIdx (R : G.RelSys) : Fintype.card R.BIdx = R.card := by
  simp [RelSys.card, Fintype.card_sigma]

/-- **`dim L = n - |R|`**, in the subtraction-free form `dim L + |R| = n`. -/
theorem RelSys.dim_add_card (R : G.RelSys) : R.dim + R.card = G.n := by
  classical
  let M : Matrix R.BIdx (Fin G.n) Kb := Matrix.of R.basisVec
  have hker : R.subspace Kb = LinearMap.ker M.mulVecLin := by
    ext v
    rw [R.mem_subspace_iff_basisVec, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h; funext x; exact h x
    · intro h x; exact congrFun h x
  have hrank : M.rank = R.card := by
    rw [Matrix.rank_eq_finrank_span_row, ← R.card_BIdx]
    exact finrank_span_eq_card R.linearIndependent_basisVec
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at this
  rw [RelSys.dim, hker, ← hrank, Matrix.rank]
  omega

theorem RelSys.card_le (R : G.RelSys) : R.card ≤ G.n := by
  have := R.dim_add_card; omega

/-- `dim L = n - |R|`. -/
theorem RelSys.dim_eq (R : G.RelSys) : R.dim = G.n - R.card := by
  have := R.dim_add_card; omega

end Dim

/-! ### `L + L'` and the frozen `subspace_interL_sumL` -/

variable {G}

theorem RelSys.card_interL_add_card_sumL (R R' : G.RelSys) :
    (R.interL R').card + (R.sumL R').card = R.card + R'.card := by
  simp only [RelSys.card, RelSys.interL, RelSys.sumL, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun lam _ => Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- `sumL` encodes `L + L'` (over `Kb`). -/
theorem RelSys.subspace_sumL (R R' : G.RelSys) :
    (R.sumL R').subspace Kb = R.subspace Kb ⊔ R'.subspace Kb := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq (sup_le (G.subspace_anti (fun lam => inf_le_left) Kb)
    (G.subspace_anti (fun lam => inf_le_right) Kb)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (R.subspace Kb) (R'.subspace Kb)
  rw [← G.subspace_interL] at h1
  have h2 := R.dim_add_card
  have h3 := R'.dim_add_card
  have h4 := (R.interL R').dim_add_card
  have h5 := (R.sumL R').dim_add_card
  have h6 := R.card_interL_add_card_sumL R'
  simp only [RelSys.dim] at h2 h3 h4 h5
  omega

theorem subspace_interL_sumL_general (R R' : G.RelSys) :
    (R.interL R').subspace Kb = R.subspace Kb ⊓ R'.subspace Kb ∧
      (R.sumL R').subspace Kb = R.subspace Kb ⊔ R'.subspace Kb :=
  ⟨G.subspace_interL R R' Kb, R.subspace_sumL R'⟩

/-! ### `dim L_x` as a sum of spans (eq. `(dimLx)`) -/

section DimLx

variable (G)

theorem sum_card_Idx : ∑ lam, Fintype.card (G.Idx lam) = G.n := by
  classical
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv G.cd.cls),
    Fintype.card_fin]

theorem algebraMap_E_apply {A : Type*} [CommRing A] [Algebra Kb A] (lam : Fin G.cd.ℓ)
    (e : G.E lam) : algebraMap (G.E lam) A e = algebraMap Kb A (e : Kb) := rfl

/-- `dim L_x = ∑_λ dim_{E_λ} span_{E_λ} {ν(x)_i : i ∈ I_λ}` (manuscript eq. `(dimLx)`), over any
`Kb`-algebra. -/
theorem relSysOf_dim_eq_sum {A : Type*} [CommRing A] [Algebra Kb A] (x : Fin G.n → A) :
    (G.relSysOf x).dim = ∑ lam, Module.finrank (G.E lam)
      (Submodule.span (G.E lam) {y | ∃ i, G.cd.cls i = lam ∧ y = G.nu x i}) := by
  classical
  have key : ∀ lam, Module.finrank (G.E lam) ((G.relSysOf x).R lam) +
      Module.finrank (G.E lam)
        (Submodule.span (G.E lam) {y | ∃ i, G.cd.cls i = lam ∧ y = G.nu x i}) =
      Fintype.card (G.Idx lam) := by
    intro lam
    let Φ := Fintype.linearCombination (G.E lam) (fun i : G.Idx lam => G.nu x i.1)
    have hker : (G.relSysOf x).R lam = LinearMap.ker Φ := by
      ext c
      rw [G.mem_relSysOf_iff, LinearMap.mem_ker, Fintype.linearCombination_apply, form_apply]
      simp only [Algebra.smul_def, algebraMap_E_apply]
    have hrange : Submodule.span (G.E lam) {y | ∃ i, G.cd.cls i = lam ∧ y = G.nu x i} =
        LinearMap.range Φ := by
      rw [Fintype.range_linearCombination]
      congr 1
      ext y
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i.1, i.2, rfl⟩
    have := LinearMap.finrank_range_add_finrank_ker Φ
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [hker, hrange]
    omega
  have hsum := Finset.sum_congr rfl (fun lam (_ : lam ∈ Finset.univ) => key lam)
  rw [Finset.sum_add_distrib, sum_card_Idx] at hsum
  have := (G.relSysOf x).dim_add_card
  simp only [RelSys.card] at this
  omega

/-- Transport of the dimension of a span along a bijection of scalar fields compatible with the
actions (e.g. `E_λ ≅ f(E_λ)` for an embedding `f : Kb → C`). -/
theorem finrank_span_eq_of_compat {E E' S : Type*} [Field E] [Field E'] [CommRing S] [Algebra E S]
    [Algebra E' S] (i : E → E') (hi : Function.Bijective i)
    (hc : ∀ e, algebraMap E' S (i e) = algebraMap E S e) (s : Set S) :
    Module.finrank E (Submodule.span E s) = Module.finrank E' (Submodule.span E' s) := by
  have hsm : ∀ (e : E) (y : S), e • y = i e • y := fun e y => by
    rw [Algebra.smul_def, Algebra.smul_def, hc]
  have h1 : ∀ y ∈ Submodule.span E s, y ∈ Submodule.span E' s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul e y _ h => rw [hsm]; exact Submodule.smul_mem _ _ h
  have h2 : ∀ y ∈ Submodule.span E' s, y ∈ Submodule.span E s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add _ _ _ _ h h' => exact add_mem h h'
    | smul e' y _ h =>
      obtain ⟨e, rfl⟩ := hi.2 e'
      rw [← hsm]; exact Submodule.smul_mem _ _ h
  let j : Submodule.span E s ≃+ Submodule.span E' s :=
    { toFun := fun y => ⟨y, h1 y y.2⟩
      invFun := fun y => ⟨y, h2 y y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have := rank_eq_of_equiv_equiv i j hi (fun e y => Subtype.ext (hsm e y))
  exact congrArg Cardinal.toNat this

end DimLx


end ProdModule

/-- Discharges the frozen `WeakZilberPink.subspace_interL_sumL` (`Statement.lean`, same type). -/
theorem subspace_interL_sumL_proof {Fq : Type*} [Field Fq] [Fintype Fq] {Kb : Type*} [Field Kb]
    [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) (R R' : G.RelSys) :
    (R.interL R').subspace Kb = R.subspace Kb ⊓ R'.subspace Kb ∧
      (R.sumL R').subspace Kb = R.subspace Kb ⊔ R'.subspace Kb :=
  ProdModule.subspace_interL_sumL_general R R'

end

end WeakZilberPink

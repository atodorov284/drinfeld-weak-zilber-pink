module

public import DrinfeldWeakZilberPink.Proofs.Wire
public import DrinfeldWeakZilberPink.Proofs.UltraASReps
public import DrinfeldWeakZilberPink.Proofs.AnalyticAS
public import DrinfeldWeakZilberPink.Proofs.HSAS
public import DrinfeldWeakZilberPink.Infra.VarDim
public import DrinfeldWeakZilberPink.Proofs.SpecialChar
public import DrinfeldWeakZilberPink.Unified.SupportingV2

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Supporting (non-vacuity) statements for the weak Zilber-Pink formalization

For the Palomar reviewer (integrator message 2502, item 3). Every statement uses the frozen
definitions of `WeakZilberPink/Defs.lean` and is proved here without `sorry`; this file never
imports `Statement.lean` or `StatementAux.lean`.

* (a) `exists_prodModule_of`, `exists_prodModule_ranks`: a `ProdModule` (normalization and class
  data included) exists for every finite family of Drinfeld modules over `𝔽_q[T]`, so for every
  rank pattern. `exists_prodModule_nonisogenous`: one with two non-isogenous factors (two classes).
  `exists_prodModule_bns`: the module `G = χ × C` of Example `ex:BNS`, with one class, `m = (q, 1)`
  (an inseparable case, `m_1 = q > 1`) and `β = (1, 1)`.
* (b) `exists_family_fibre_dim`: algebraic families `W ⊆ 𝔸^ι × 𝔸^m` over `k̄` with nonempty
  irreducible fibres of every dimension `d ≤ |ι|` over every algebraically closed `C ⊇ k̄`;
  `weakCIT_family_nonvacuous`: the hypothesis `hirr` of `weakCIT` and `optimal` in this form.
* (c) `exists_formalFamily_dim`: formal families `C⟦X_1, …, X_n⟧ ⧸ 𝔭` of every dimension `h ≤ n`.
* (d) `exists_prodModule_bns`, last clause: over every algebraically closed `C ⊇ k̄`, `χ × C` has a
  special subgroup that is not a sub-`Φ`-module (`ex:BNS`; via `Submodules.exists_not_blocks` and
  `submodule_iff_blocks_proof`). `finInsepDegree_chi`: `E_χ / k` has inseparable degree `q`.
* (e) `specialChar_hyps_nonvacuous`: the hypotheses of `prop:specialchar` (Theorem E) are
  satisfiable: an algebraically closed `K ⊇ 𝔽_q` exists, `U = V × V` is nonempty, and for
  `ψ_T = τ` there are infinitely many proper connected sub-modules `J_j` with an atypical
  component of `U ∩ J_j`.
* (f) `exists_cinfField_kb`, `summable_expPt`, `isRestricted_expSeries`: a `C_∞`-like field
  containing `k̄` exists in every large enough universe, the series `e_G(u)` converges at every
  point, and `e_{φ_i}(U_i)` is entire.
-/

universe u v w

namespace WeakZilberPink

open DenisAxSchanuel
open scoped RatFunc

noncomputable section

namespace Supporting

variable {Fq : Type*} [Field Fq] [Fintype Fq]

/-! ## (c) Formal families of every dimension -/

section Formal

variable (C : Type*) [Field C]

/-- The surjection `C⟦X_1, …, X_{h+k}⟧ → C⟦X_1, …, X_h⟧` setting the last `k` variables to `0`. -/
def dropVars (h : ℕ) : ∀ k : ℕ, MvPowerSeries (Fin (h + k)) C →+* MvPowerSeries (Fin h) C
  | 0 => RingHom.id _
  | k + 1 => (dropVars h k).comp
      ((PowerSeries.constantCoeff (R := MvPowerSeries (Fin (h + k)) C)).comp
        (MvPowerSeries.finSuccEquiv C (h + k)).toRingEquiv.toRingHom)

theorem dropVars_surjective (h : ℕ) : ∀ k : ℕ, Function.Surjective (dropVars C h k)
  | 0 => Function.surjective_id
  | k + 1 => by
    refine (dropVars_surjective h k).comp ?_
    intro a
    refine ⟨(MvPowerSeries.finSuccEquiv C (h + k)).symm (PowerSeries.C a), ?_⟩
    simp

/-- `dim C⟦X_1, …, X_h⟧ = h`. -/
theorem ringKrullDim_mvPowerSeries (h : ℕ) :
    ringKrullDim (MvPowerSeries (Fin h) C) = h := by
  obtain ⟨h', hh', he⟩ := exists_ringKrullDim_SS_eq C h ⊥
  have e : ringKrullDim (SS C h ⊥) = ringKrullDim (MvPowerSeries (Fin h) C) :=
    ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
  rw [← e, he]
  have hge := le_ringKrullDim_mvPowerSeries (k := C) (h := h)
  rw [← e, he] at hge
  have : h ≤ h' := by exact_mod_cast hge
  rw [le_antisymm hh' this]

/-- **(c) Formal families of every dimension.** For every field `C`, every `n` and every `h ≤ n`
there is a prime `𝔭` of `C⟦X_1, …, X_n⟧` with `dim C⟦X⟧ ⧸ 𝔭 = h` (the kernel of setting the last
`n - h` variables to `0`). So the hypotheses `𝔭.IsPrime` and `h ≤ dim S` of `formalAS`, `UAS`,
`UASgeneral` and of the Hasse-Schmidt statements are satisfiable with equality, for each `h`. -/
theorem exists_formalFamily_dim (n h : ℕ) (hh : h ≤ n) :
    ∃ 𝔭 : Ideal (MvPowerSeries (Fin n) C), 𝔭.IsPrime ∧ ringKrullDim (SS C n 𝔭) = h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  refine ⟨RingHom.ker (dropVars C h k), RingHom.ker_isPrime _, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv
    (RingHom.quotientKerEquivOfSurjective (dropVars_surjective C h k)),
    ringKrullDim_mvPowerSeries]

end Formal

/-! ## (a) Products of Drinfeld modules with normalization and class data -/

section Prod

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]

/-- **(a) Existence of the data of every theorem.** Every finite family `φ_1, …, φ_n` of Drinfeld
modules over `𝔽_q[T]` (`s = 1`) with coefficients in `k̄` underlies a `ProdModule`: normalization
data (`NormData`, manuscript §`ssec:norm` items 1-2) and class data (`ClassData`, item 3) exist
(`DenisAxSchanuel.exists_normData`, `exists_classData`). -/
theorem exists_prodModule_of {n : ℕ} (φ : Fin n → DrinfeldData Fq Kb) (hs : ∀ i, (φ i).s = 1) :
    ∃ (G : ProdModule Fq Kb) (e : Fin G.n ≃ Fin n), ∀ i, G.φ i = φ (e i) := by
  let N : ∀ i, NormData (φ i) := fun i => (exists_normData (φ i) (hs i)).some
  obtain ⟨cd⟩ := exists_classData (prodFamily φ) N
  exact ⟨⟨n, φ, hs, N, cd⟩, Equiv.refl _, fun _ => rfl⟩

/-- **(a) Every rank pattern.** For every `n` and all ranks `r_1, …, r_n ≥ 1` there is a
`ProdModule` `G = φ_1 × ⋯ × φ_n` over `k̄` with `rank φ_i = r_i` (`φ_{i,T} = θZ + Z^{q^{r_i}}`). -/
theorem exists_prodModule_ranks (n : ℕ) (r : Fin n → ℕ) (hr : ∀ i, 0 < r i) :
    ∃ (G : ProdModule Fq Kb) (e : Fin G.n ≃ Fin n), ∀ i, (G.φ i).r = r (e i) := by
  choose φ hφs hφr _ using fun i => exists_drinfeldData (Fq := Fq) Kb 1 (r i) one_pos (hr i)
  obtain ⟨G, e, hG⟩ := exists_prodModule_of φ hφs
  exact ⟨G, e, fun i => by rw [hG, hφr]⟩

/-- `r_i = m_i · rank ψ_{λ(i)}` (manuscript: `r_i = m_i n_λ`). -/
theorem rank_eq_m_mul (G : ProdModule Fq Kb) (i : Fin G.n) :
    (G.φ i).r = G.m i * (G.cd.ψ (G.cd.cls i)).r := by
  have hP : (G.N i).P ≠ 0 := fun h => by
    have := (G.N i).P_zero; rw [h] at this; exact zero_ne_one this
  rw [isMorphG_rank_eq (G.N i).P_morph hP,
    (G.N i).rank_eq (Nat.pos_of_ne_zero (FormalCriterion.m_ne_zero' G i)),
    isMorphG_rank_eq (G.cd.iso_morph i) (G.cd.iso_ne i)]
  rfl

/-- **(a) Non-isogenous factors.** There is a `ProdModule` with two factors of ranks `1` and
`q + 1` that are not isogenous and lie in different classes (`ℓ = 2`). -/
theorem exists_prodModule_nonisogenous [Algebra.IsAlgebraic (RatFunc Fq) Kb] :
    ∃ G : ProdModule Fq Kb, G.n = 2 ∧ ∃ i j : Fin G.n, (G.φ i).r = 1 ∧
      (G.φ j).r = Fintype.card Fq + 1 ∧ G.cd.cls i ≠ G.cd.cls j ∧
      ¬ ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b := by
  obtain ⟨G, e, hG⟩ := exists_prodModule_ranks (Fq := Fq) (Kb := Kb) 2
    ![1, Fintype.card Fq + 1] (by intro i; fin_cases i <;> simp)
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hi : (G.φ (e.symm 0)).r = 1 := by rw [hG]; simp
  have hj : (G.φ (e.symm 1)).r = Fintype.card Fq + 1 := by rw [hG]; simp
  refine ⟨G, by simpa using Fintype.card_congr e, e.symm 0, e.symm 1, hi, hj, ?_, ?_⟩
  · intro hcls
    have h1 := rank_eq_m_mul G (e.symm 0)
    have h2 := rank_eq_m_mul G (e.symm 1)
    rw [hi] at h1
    rw [hj, ← hcls, (Nat.eq_one_of_mul_eq_one_left h1.symm), mul_one] at h2
    obtain ⟨k, hk⟩ := G.m_eq_pow (e.symm 1)
    rw [hk] at h2
    obtain ⟨f, hp, hf⟩ := FiniteField.card Fq (ringChar Fq)
    rcases k with _ | k
    · simp at h2
    · have h3 : ringChar Fq ∣ Fintype.card Fq + 1 := by
        rw [h2]; exact dvd_pow_self _ (Nat.succ_ne_zero k)
      have h4 : ringChar Fq ∣ Fintype.card Fq := by
        rw [hf]; exact dvd_pow_self _ f.ne_zero
      exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h4).mp h3))
  · rintro ⟨b, hb0, hb⟩
    have := isMorphG_rank_eq hb hb0
    omega

end Prod

/-! ## (f) `C_∞`-like fields containing `k̄`, convergence of `e_G` -/

section Analytic

/-- **(f) The analytic setting is non-vacuous.** For every `k̄` (algebraic over `k`) there is a
`C_∞`-like field `K` (`CinfField`: complete, algebraically closed, ultrametric, `‖θ‖ = q`) with a
`k`-embedding `k̄ → K`, in every universe `max w u` (`Fq : Type w`). These are the hypotheses on
`K` of `special_exp_image`, `exp_preimage_special`, `analyticAS`, `AL` and `AL_maximal`. -/
theorem exists_cinfField_kb (Fq : Type w) [Field Fq] [Fintype Fq] (Kb : Type v) [Field Kb]
    [Algebra (RatFunc Fq) Kb] [Algebra.IsAlgebraic (RatFunc Fq) Kb] :
    ∃ (K : Type (max w u)) (_ : NormedField K) (_ : Algebra (RatFunc Fq) K) (_ : CinfField Fq K)
      (_ : Algebra Kb K), IsUltrametricDist K ∧ IsScalarTower (RatFunc Fq) Kb K := by
  obtain ⟨K, iN, iA, hC⟩ := exists_cinfField_ulift.{u, w} Fq
  have : IsAlgClosed K := hC.algClosed
  let σ : Kb →ₐ[RatFunc Fq] K := IsAlgClosed.lift
  let inst : Algebra Kb K := σ.toRingHom.toAlgebra
  exact ⟨K, iN, iA, hC, inst, hC.ultrametric,
    IsScalarTower.of_algebraMap_eq (fun x => (σ.commutes x).symm)⟩

variable {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb] (G : ProdModule Fq Kb)
variable {K : Type u} [NormedField K] [Algebra (RatFunc Fq) K]
  [CinfField Fq K] [Algebra Kb K] [IsScalarTower (RatFunc Fq) Kb K]

/-- **(f) Summability in `expPt`.** The series `e_{φ_i}(u_i) = ∑' j, c_{i,j} u_i^{q^j}` defining
`G.expPt K u` is the sum of a summable family at every point `u ∈ K^n`. -/
theorem summable_expPt (u : Fin G.n → K) (i : Fin G.n) :
    Summable fun j => G.expCoeffC K i j * u i ^ ((G.φ i).Q0 ^ j) :=
  summable_expCoeffC G i (u i)

/-- **(f) `e_{φ_i}` is entire.** The power series `e_{φ_i}(U_i) ∈ K⟦U⟧` (`G.expSeries K i`) is
restricted for every polyradius, so it converges on every polydisc (used in `analyticAS`,
whose hypotheses quantify over affinoid algebras `K⟨U/ρ⟩`). -/
theorem isRestricted_expSeries [IsUltrametricDist K] (i : Fin G.n) (r : Fin G.n → ℝ) :
    MvPowerSeries.IsRestricted r (G.expSeries K i) :=
  isEntireSer_expSeries G i r

end Analytic

/-! ## (a), (d) The module `G = χ × C` of Example `ex:BNS` -/

section BNS

variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

theorem intDegree_pow' {K : Type*} [Field K] (g : RatFunc K) (hg : g ≠ 0) (n : ℕ) :
    (g ^ n).intDegree = n * g.intDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hg) hg, ih]
    push_cast; ring

theorem ne_one_of_supp {j : ℕ} (hj : j = 0 ∨ 1 < j) : j ≠ 1 := by omega

theorem ne_zero_of_lt {r j : ℕ} (hj : r < j) : j ≠ 0 := by omega

variable (Fq Kb) in
/-- The Carlitz module `C_T = θZ + Z^q`. -/
def carlitz : DrinfeldData Fq Kb where
  s := 1
  s_pos := one_pos
  r := 1
  r_pos := one_pos
  κ := fun j => if j = 1 then 1 else 0
  κ_alg := fun _ => Algebra.IsAlgebraic.isAlgebraic _
  κ_top := by simp
  κ_supp := fun _ hj => ite_eq_right (ne_one_of_supp hj)

theorem carlitz_phi (j : ℕ) : (carlitz Fq Kb).phiCoeffsG j =
    if j = 0 then theta Fq Kb else if j = 1 then 1 else 0 := by
  unfold DrinfeldData.phiCoeffsG
  by_cases h0 : j = 0
  · simp [h0]
  · simp [h0, carlitz]

variable (Fq Kb) in
/-- `δ = θ^{1/q}`. -/
def bnsRoot : Kb :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (theta Fq Kb) (Fintype.card_pos (α := Fq)))

theorem bnsRoot_pow : bnsRoot Fq Kb ^ Fintype.card Fq = theta Fq Kb :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (theta Fq Kb) (Fintype.card_pos (α := Fq)))

variable (Fq Kb) in
/-- `D(Z) = θ^{1/q} Z + Z^q`. -/
def bnsD : ℕ → Kb := fun j => if j = 0 then bnsRoot Fq Kb else if j = 1 then 1 else 0

theorem bnsD_supp : ∀ i, 1 < i → bnsD Fq Kb i = 0 := fun i hi => by
  simp only [bnsD]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem bnsD_one : bnsD Fq Kb 1 = 1 := by simp [bnsD]

theorem bnsK_spec :
    (∀ i, 1 * Fintype.card Fq < i →
        addCompPowG (Fintype.card Fq) (bnsD Fq Kb) (Fintype.card Fq) i = 0) ∧
      addCompPowG (Fintype.card Fq) (bnsD Fq Kb) (Fintype.card Fq) (1 * Fintype.card Fq) ≠ 0 :=
  addCompPowG_support_top (Fq := Fq) (bnsD Fq Kb) bnsD_supp (by rw [bnsD_one]; exact one_ne_zero)
    (Fintype.card Fq)

variable (Fq Kb) in
/-- The module `χ` of Example `ex:BNS`: `χ_T = D^{∘q}`, of rank `q`. -/
def chi : DrinfeldData Fq Kb where
  s := 1
  s_pos := one_pos
  r := Fintype.card Fq
  r_pos := Fintype.card_pos
  κ := fun j => if j = 0 then 0 else addCompPowG (Fintype.card Fq) (bnsD Fq Kb) (Fintype.card Fq) j
  κ_alg := fun _ => Algebra.IsAlgebraic.isAlgebraic _
  κ_top := by
    rw [ite_eq_right Fintype.card_ne_zero]
    simpa using (bnsK_spec (Fq := Fq) (Kb := Kb)).2
  κ_supp := fun j hj => by
    rcases hj with rfl | hj
    · simp
    · rw [ite_eq_right (ne_zero_of_lt hj)]
      exact (bnsK_spec (Fq := Fq) (Kb := Kb)).1 j (by simpa using hj)

theorem chi_phi : (chi Fq Kb).phiCoeffsG =
    addCompPowG (Fintype.card Fq) (bnsD Fq Kb) (Fintype.card Fq) := by
  funext j
  unfold DrinfeldData.phiCoeffsG
  by_cases h0 : j = 0
  · subst h0
    rw [ite_eq_left rfl, addCompPowG_zero (Fq := Fq)]
    simp only [bnsD, ite_eq_left]
    exact bnsRoot_pow.symm
  · simp [h0, chi]

theorem bnsD_morph : IsMorphG (chi Fq Kb) (chi Fq Kb) (bnsD Fq Kb) :=
  ⟨rfl, rfl, ⟨1, bnsD_supp⟩, by rw [chi_phi]; exact (addCompPowG_comm (Fq := Fq) _ _).symm⟩

/-- The endomorphism field of `χ` has inseparable degree `q` (it is `k(θ^{1/q})`). Upper bound:
`r = m · rank φ^♮` for any normalization; lower bound: `θ^{1/q} = dD ∈ E_χ`, and if `m < q` then
`θ^{m/q}` would be separable and purely inseparable over `k`, hence in `k`, but `θ` is not a
`p`-th power in `k`. -/
theorem finInsepDegree_chi :
    Field.finInsepDegree (RatFunc Fq) (endField (chi Fq Kb)) = Fintype.card Fq := by
  set E := endField (chi Fq Kb)
  have hE : FiniteDimensional (RatFunc Fq) E := endField_finiteDimensional_rel (chi Fq Kb) rfl
  obtain ⟨a, ha⟩ := finInsepDegree_eq_ringChar_pow E hE
  obtain ⟨f, hp, hf⟩ := FiniteField.card Fq (ringChar Fq)
  obtain ⟨N0⟩ := exists_normData (chi Fq Kb) rfl
  have hm0 : 0 < N0.m := by rw [N0.m_eq, ha]; exact pow_pos hp.pos _
  have hr := N0.rank_eq hm0
  have hP : N0.P ≠ 0 := fun h => by
    have := N0.P_zero; rw [h] at this; exact zero_ne_one this
  rw [← isMorphG_rank_eq N0.P_morph hP] at hr
  have hle : N0.m ≤ Fintype.card Fq := by
    have h1 : (chi Fq Kb).r = Fintype.card Fq := rfl
    rw [← h1, hr]; exact Nat.le_mul_of_pos_right _ N0.φnat.r_pos
  rw [N0.m_eq, ha, hf] at hle
  have haf : a ≤ (f : ℕ) := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  rw [ha, hf]
  by_contra hne
  have hlt : a < (f : ℕ) := lt_of_le_of_ne haf (fun h => hne (h ▸ rfl))
  have hδ : bnsRoot Fq Kb ∈ E :=
    IntermediateField.subset_adjoin _ _ ⟨bnsD Fq Kb, bnsD_morph, rfl⟩
  have hsep := isSeparable_pow_finInsepDegree E hδ
  rw [ha] at hsep
  have : Fact (ringChar Fq).Prime := ⟨hp⟩
  have : CharP (RatFunc Fq) (ringChar Fq) := ProdModule.charP_ratFunc
  have : ExpChar (RatFunc Fq) (ringChar Fq) := ExpChar.prime hp
  have h1 := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_pow_of_isSeparable
    (RatFunc Fq) Kb hsep (ringChar Fq) ((f : ℕ) - a)
  have hy : (bnsRoot Fq Kb ^ ringChar Fq ^ a) ^ ringChar Fq ^ ((f : ℕ) - a) =
      algebraMap (RatFunc Fq) Kb RatFunc.X := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' haf, ← hf]
    exact bnsRoot_pow
  rw [hy, IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.algebraMap_mem _ _)]
    at h1
  have hmem : bnsRoot Fq Kb ^ ringChar Fq ^ a ∈ (⊥ : IntermediateField (RatFunc Fq) Kb) :=
    h1 ▸ IntermediateField.mem_adjoin_simple_self _ _
  obtain ⟨g, hg⟩ := IntermediateField.mem_bot.mp hmem
  have hgX : g ^ ringChar Fq ^ ((f : ℕ) - a) = RatFunc.X :=
    (algebraMap (RatFunc Fq) Kb).injective (by rw [map_pow, hg, hy])
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ hp.ne_zero)] at hgX
    exact RatFunc.X_ne_zero hgX.symm
  have hdeg := congrArg RatFunc.intDegree hgX
  rw [intDegree_pow' g hg0, RatFunc.intDegree_X] at hdeg
  have h1' := Int.eq_one_of_mul_eq_one_right (by positivity) hdeg
  have : ringChar Fq ^ ((f : ℕ) - a) = 1 := by exact_mod_cast h1'
  exact (Nat.one_lt_pow (by omega) hp.one_lt).ne' this

/-- The Carlitz module has separable endomorphism field (`m = 1`, since `1 = m · rank φ^♮`). -/
theorem one_eq_finInsepDegree_carlitz :
    1 = Field.finInsepDegree (RatFunc Fq) (endField (carlitz Fq Kb)) := by
  set E := endField (carlitz Fq Kb)
  have hE : FiniteDimensional (RatFunc Fq) E := endField_finiteDimensional_rel (carlitz Fq Kb) rfl
  obtain ⟨a, ha⟩ := finInsepDegree_eq_ringChar_pow E hE
  obtain ⟨f, hp, hf⟩ := FiniteField.card Fq (ringChar Fq)
  obtain ⟨N0⟩ := exists_normData (carlitz Fq Kb) rfl
  have hm0 : 0 < N0.m := by rw [N0.m_eq, ha]; exact pow_pos hp.pos _
  have hr := N0.rank_eq hm0
  have hP : N0.P ≠ 0 := fun h => by
    have := N0.P_zero; rw [h] at this; exact zero_ne_one this
  rw [← isMorphG_rank_eq N0.P_morph hP] at hr
  rw [← N0.m_eq]
  exact (Nat.eq_one_of_mul_eq_one_right hr.symm).symm

variable (Fq Kb) in
/-- Normalization data of `χ`: `m = q`, `χ^* = χ`, `D` as above and `χ^♮ = D^{(q)} = C`. -/
def chiNorm : NormData (chi Fq Kb) where
  m := Fintype.card Fq
  m_eq := finInsepDegree_chi.symm
  φ' := chi Fq Kb
  P := addIdG
  P_morph := (isMorphG_id (chi Fq Kb) rfl).1
  P_zero := by simp [addIdG]
  D := bnsD Fq Kb
  D_morph := bnsD_morph
  D_pow := chi_phi.symm
  φnat := carlitz Fq Kb
  φnat_s := rfl
  φnat_coeff j := by
    rw [carlitz_phi]
    simp only [bnsD]
    by_cases h0 : j = 0
    · simp only [h0]; exact bnsRoot_pow.symm
    · by_cases h1 : j = 1
      · simp [h1]
      · simp [h0, h1, Fintype.card_ne_zero]

variable (Fq Kb) in
/-- The normalization data of the two factors of `χ × C`. -/
def bnsNorm : ∀ i : Fin 2, NormData (![chi Fq Kb, carlitz Fq Kb] i) :=
  fun i => Fin.cases (motive := fun i => NormData (![chi Fq Kb, carlitz Fq Kb] i)) (chiNorm Fq Kb)
    (fun j => Fin.cases (motive := fun j => NormData (![chi Fq Kb, carlitz Fq Kb] j.succ))
      (trivNormData (carlitz Fq Kb) rfl one_eq_finInsepDegree_carlitz) (fun k => k.elim0) j) i

theorem bnsNorm_nat (i : Fin 2) : (bnsNorm Fq Kb i).φnat = carlitz Fq Kb := by
  fin_cases i <;> rfl

theorem bns_s_eq (i : Fin 2) : (![chi Fq Kb, carlitz Fq Kb] i).s = 1 := by
  fin_cases i <;> rfl

theorem bns_iso_morph (i : Fin 2) : IsMorphG (bnsNorm Fq Kb i).φnat (carlitz Fq Kb) addIdG := by
  rw [bnsNorm_nat]; exact (isMorphG_id (carlitz Fq Kb) rfl).1

variable (Fq Kb) in
/-- **Example `ex:BNS`.** `G = χ × C` with one class (representative `C`), `m = (q, 1)` and
`β = (1, 1)`. -/
def bnsModule : ProdModule Fq Kb where
  n := 2
  φ := ![chi Fq Kb, carlitz Fq Kb]
  s_eq := bns_s_eq
  N := bnsNorm Fq Kb
  cd :=
    { ℓ := 1
      cls := fun _ => 0
      cls_surj := fun _ => ⟨0, Subsingleton.elim _ _⟩
      ψ := fun _ => carlitz Fq Kb
      ψ_s := fun _ => rfl
      iso := fun _ => addIdG
      iso_morph := bns_iso_morph
      iso_ne := fun _ => (isMorphG_id (carlitz Fq Kb) rfl).2
      sep := fun l l' h => absurd (Subsingleton.elim l l') h }

/-- **(a) An inseparable case, and (d) a special subgroup that is not a sub-module**
(Example `ex:BNS`, after Binyamini-Novikov-Saettone). There is a `ProdModule` `G = χ × C` with two
factors of ranks `q` and `1`, which are not isogenous but whose normalizations are isogenous
(one class), with `m = (q, 1)` (so `E_χ / k` is inseparable, `m_χ = q > 1`) and `β = (1, 1)`.
Over every algebraically closed `C ⊇ k̄` it has a special subgroup that is not a sub-`Φ`-module
(here `H_L` for `L = {u = v}` on the Lie side of `G^♮ = C × C`, i.e. `v = u^q`). -/
theorem exists_prodModule_bns :
    ∃ G : ProdModule Fq Kb, G.n = 2 ∧ ∃ i j : Fin G.n, i ≠ j ∧
      (G.φ i).r = Fintype.card Fq ∧ (G.φ j).r = 1 ∧
      (¬ ∃ b : ℕ → Kb, b ≠ 0 ∧ IsMorphG (G.φ i) (G.φ j) b) ∧
      G.cd.cls i = G.cd.cls j ∧ G.m i = Fintype.card Fq ∧ 1 < G.m i ∧ G.m j = 1 ∧
      G.β i = 1 ∧ G.β j = 1 ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C],
        ∃ H : Set (Fin G.n → C), G.IsSpecial C H ∧ ¬ G.IsSubModule C H := by
  have hq : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  let G := bnsModule Fq Kb
  let i0 : Fin G.n := (0 : Fin 2)
  let i1 : Fin G.n := (1 : Fin 2)
  have hm0 : G.m i0 = Fintype.card Fq := rfl
  have hm1 : G.m i1 = 1 := rfl
  refine ⟨G, rfl, i0, i1, (by decide : (0 : Fin 2) ≠ 1), rfl, rfl, ?_, rfl, hm0, by omega, hm1,
    by simp [G, ProdModule.β, bnsModule, addIdG], by simp [G, ProdModule.β, bnsModule, addIdG],
    fun C _ _ _ => ?_⟩
  · rintro ⟨b, hb0, hb⟩
    have := isMorphG_rank_eq hb hb0
    change Fintype.card Fq = 1 at this
    omega
  · obtain ⟨R, hR⟩ := Submodules.exists_not_blocks G (i := i0) (j := i1) rfl (by rw [hm0, hm1]; omega)
    exact ⟨R.specialSet C, ⟨R, rfl⟩, fun h => hR ((submodule_iff_blocks_proof G R).1 h)⟩

end BNS

/-! ## (b) Algebraic families with fibres of every dimension -/

section Families

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate projection `C[Y_i : i ∈ ι] → C[Y_i : i ∉ s]`, `Y_i ↦ 0` for `i ∈ s`. -/
def coordProj (C : Type*) [Field C] (s : Finset ι) :
    MvPolynomial ι C →ₐ[C] MvPolynomial {i // i ∉ s} C :=
  MvPolynomial.aeval fun i => if h : i ∈ s then 0 else MvPolynomial.X ⟨i, h⟩

theorem coordProj_surjective (C : Type*) [Field C] (s : Finset ι) :
    Function.Surjective (coordProj C s) := by
  intro p
  refine ⟨MvPolynomial.rename Subtype.val p, ?_⟩
  rw [coordProj, MvPolynomial.aeval_rename]
  conv_rhs => rw [← MvPolynomial.aeval_X_left_apply p]
  congr 2
  funext j
  simp [j.2]

/-- The coordinate subspace `{y | y_i = 0 for i ∈ s}` is the zero locus of `ker coordProj`. -/
theorem zeroLocus_ker_coordProj (C : Type*) [Field C] (s : Finset ι) :
    MvPolynomial.zeroLocus C (RingHom.ker (coordProj C s)) = {y | ∀ i ∈ s, y i = 0} := by
  ext y
  simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    have hX : MvPolynomial.X i ∈ RingHom.ker (coordProj C s) := by
      rw [RingHom.mem_ker]; simp [coordProj, hi]
    simpa using h _ hX
  · intro h p hp
    have hfac : MvPolynomial.aeval y p =
        MvPolynomial.aeval (fun j : {i // i ∉ s} => y j.1) (coordProj C s p) := by
      rw [coordProj, ← AlgHom.comp_apply]
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : i ∈ s
      · simp [hi, h i hi]
      · simp [hi]
    rw [hfac, RingHom.mem_ker.mp hp, map_zero]

/-- **(b) Algebraic families with nonempty irreducible fibres of every dimension.** For every
finite `ι`, every `m` and every `d ≤ |ι|` there is a closed subset `W = V(I) ⊆ 𝔸^ι × 𝔸^m` over any
field `K₀` (here `k̄`) all of whose fibres `W_c`, over every algebraically closed `C ⊇ K₀` and every
`c ∈ C^m`, are nonempty, irreducible and of dimension `d` (`W = L × 𝔸^m` for a coordinate subspace
`L` of dimension `d`). With `ι = Fin n ⊕ Fin n` these are inputs of `UAS`; with `ι = Fin G.n`
they satisfy the hypothesis `hirr` of `weakCIT` and `optimal` (for every `IP`). -/
theorem exists_family_fibre_dim (K₀ : Type*) [Field K₀] (m d : ℕ) (hd : d ≤ Fintype.card ι) :
    ∃ I : Ideal (MvPolynomial (ι ⊕ Fin m) K₀), ∀ (C : Type u) [Field C] [IsAlgClosed C]
      [Algebra K₀ C] (c : Fin m → C),
      (fibre I c).Nonempty ∧ IsIrred (fibre I c) ∧ varDim (fibre I c) = (d : WithBot ℕ∞) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := Fintype.card ι - d) (by simp)
  let S : Set (MvPolynomial (ι ⊕ Fin m) K₀) := (fun i => MvPolynomial.X (Sum.inl i)) '' (s : Set ι)
  refine ⟨Ideal.span S, ?_⟩
  intro C _ _ _ c
  have hfib : fibre (Ideal.span S) c =
      MvPolynomial.zeroLocus C (RingHom.ker (coordProj C s)) := by
    rw [zeroLocus_ker_coordProj]
    ext y
    simp only [fibre, Set.mem_ofPred_eq]
    constructor
    · intro h i hi
      simpa using h _ (Ideal.subset_span ⟨i, hi, rfl⟩)
    · intro h f hf
      have hle : Ideal.span S ≤
          RingHom.ker (MvPolynomial.aeval (R := K₀) (Sum.elim y c)) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        simp [h i hi]
      exact (RingHom.mem_ker (f := (MvPolynomial.aeval (R := K₀) (Sum.elim y c)).toRingHom)).mp
        (hle hf)
  rw [hfib]
  have hprime : (RingHom.ker (coordProj C s)).IsPrime := RingHom.ker_isPrime _
  have hvan : MvPolynomial.vanishingIdeal C
      (MvPolynomial.zeroLocus C (RingHom.ker (coordProj C s))) = RingHom.ker (coordProj C s) := by
    rw [MvPolynomial.vanishingIdeal_zeroLocus_eq_radical, hprime.radical]
  refine ⟨⟨0, ?_⟩, ⟨⟨_, rfl⟩, by rw [hvan]; exact hprime⟩, ?_⟩
  · rw [zeroLocus_ker_coordProj]; intro i _; rfl
  · rw [varDim, hvan]
    refine (ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective (coordProj_surjective C s))).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe, hs]
    congr 1
    omega

/-- **(b), the hypothesis `hirr` of `weakCIT` and `optimal`.** For every `ProdModule` `G`, every
parameter space `P = V(IP) ⊆ 𝔸^m` and every `d ≤ n` there is a family `U = V(IU)` whose fibres
`U_p` are irreducible of dimension `d` for every `p ∈ P(C)` over every algebraically closed
`C ⊇ k̄`. -/
theorem weakCIT_family_nonvacuous {Kb : Type v} [Field Kb] [Algebra (RatFunc Fq) Kb]
    (G : ProdModule Fq Kb) {m : ℕ} (IP : Ideal (MvPolynomial (Fin m) Kb)) (d : ℕ)
    (hd : d ≤ G.n) :
    ∃ IU : Ideal (MvPolynomial (Fin G.n ⊕ Fin m) Kb),
      (∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        p ∈ MvPolynomial.zeroLocus C IP → IsIrred (fibre IU p)) ∧
      ∀ (C : Type u) [Field C] [IsAlgClosed C] [Algebra Kb C] (p : Fin m → C),
        varDim (fibre IU p) = (d : WithBot ℕ∞) := by
  obtain ⟨IU, hIU⟩ := exists_family_fibre_dim (ι := Fin G.n) Kb m d (by simpa using hd)
  exact ⟨IU, fun C _ _ _ p _ => (hIU C p).2.1, fun C _ _ _ p => (hIU C p).2.2⟩

end Families

/-! ## (e) Theorem E: the module of special characteristic -/

section SpecialChar

open WeakZilberPink.Counterexamples WeakZilberPink.Proofs.SpecialChar in
/-- **(e) The hypotheses of `prop:specialchar` (Theorem E) are satisfiable.** An algebraically
closed field `K` with `[Algebra 𝔽_q K]` exists (`AlgebraicClosure 𝔽_q`, in the universe of `𝔽_q`).
For every such `K`, with `ψ_T(Z) = Z^q` acting coordinatewise on `𝔾_a^4`: the surface
`U = V × V` is nonempty, and for every `j` there are a proper connected sub-`A`-module `J_j`
(`y_3 = y_1^{q^j}`, `y_4 = y_2^{q^j}`) and an irreducible component `X_j ∋ (1,1,1,1)` of
`U ∩ (0 + J_j)` that is atypical, `dim U + dim J_j < dim X_j + 4`, and the `J_j` are pairwise
distinct. So the inner hypotheses of the property denied by `specialchar_counterexample` are met
for infinitely many `J`. -/
theorem specialChar_hyps_nonvacuous (Fq : Type w) [Field Fq] [Fintype Fq] :
    (∃ (K : Type w) (_ : Field K) (_ : IsAlgClosed K), Nonempty (Algebra Fq K)) ∧
    ∀ (K : Type*) [Field K] [IsAlgClosed K] [Algebra Fq K],
      (hyperbolaSq K).Nonempty ∧
      ∃ J X : ℕ → Set (Fin 4 → K), Function.Injective J ∧
        ∀ j, IsSubModSpecialChar (Fq := Fq) (J j) ∧ J j ≠ Set.univ ∧
          IsComponentOf (X j) (hyperbolaSq K ∩ transl 0 (J j)) ∧
          (![1, 1, 1, 1] : Fin 4 → K) ∈ X j ∧
          varDim (hyperbolaSq K) + varDim (J j) < varDim (X j) + 4 := by
  refine ⟨⟨AlgebraicClosure Fq, inferInstance, inferInstance, ⟨inferInstance⟩⟩, ?_⟩
  intro K _ _ _
  set p := ringChar Fq
  have : CharP Fq p := ringChar.charP Fq
  obtain ⟨r, hp, hq⟩ := FiniteField.card Fq p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap Fq K).injective p
  have hQ : 2 ≤ p ^ (r : ℕ) := hq ▸ Fintype.one_lt_card
  -- distinctness of the `J_j`
  have hne : ∀ a b : ℕ, a < b → (specialGraph K p r a : Set (Fin 4 → K)) ≠ specialGraph K p r b := by
    classical
    intro a b hab h
    have hQab : (p ^ (r : ℕ)) ^ a ≠ (p ^ (r : ℕ)) ^ b := (Nat.pow_lt_pow_right (by omega) hab).ne
    let P : Polynomial K := Polynomial.X ^ ((p ^ (r : ℕ)) ^ b) - Polynomial.X ^ ((p ^ (r : ℕ)) ^ a)
    have hP : P ≠ 0 := by
      intro h0
      have := congrArg (fun f : Polynomial K => f.coeff ((p ^ (r : ℕ)) ^ b)) h0
      simp [P, Polynomial.coeff_X_pow, hQab.symm] at this
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
    have hPt : P.eval t ≠ 0 := fun h0 =>
      ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr h0))
    have hy : (![t, 0, t ^ (p ^ (r : ℕ)) ^ a, 0] : Fin 4 → K) ∈
        (specialGraph K p r a : Set (Fin 4 → K)) := by
      rw [SetLike.mem_coe, mem_specialGraph_iff]
      simp [zero_pow (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))]
    rw [h, SetLike.mem_coe, mem_specialGraph_iff] at hy
    apply hPt
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    have := hy.1
    simp at this
    rw [← this, sub_self]
  refine ⟨⟨![1, 1, 1, 1], ?_⟩, fun k => specialGraph K p r k, fun k => specialCurve K p r k,
    ?_, fun k => ⟨specialGraph_isSubModSpecialChar (Fq := Fq) (K := K) hq k, ?_,
      specialCurve_isComponentOf r k, one_mem_specialCurve r k, ?_⟩⟩
  · exact ((specialCurve_isComponentOf (K := K) r 0).2.1 (one_mem_specialCurve r 0)).1
  · intro a b h
    by_contra hab
    rcases Nat.lt_or_gt_of_ne hab with hab | hab
    · exact hne a b hab h
    · exact hne b a hab h.symm
  · intro h
    have h' : (specialGraph K p r k : Set (Fin 4 → K)) = Set.univ := h
    have hy : (![0, 0, 1, 0] : Fin 4 → K) ∈ (specialGraph K p r k : Set (Fin 4 → K)) := by
      rw [h']; trivial
    rw [SetLike.mem_coe, mem_specialGraph_iff] at hy
    simp [zero_pow (pow_ne_zero _ (pow_ne_zero _ hp.ne_zero))] at hy
  · show varDim (hyperbolaSq K) + varDim (specialGraph K p r k : Set (Fin 4 → K)) <
      varDim (specialCurve K p r k) + 4
    rw [specialGraph, varDim_frobGraph]
    exact dim_ineq _ _ varDim_hyperbolaSq_le (varDim_specialCurve_pos r k)

end SpecialChar

end Supporting

end

end WeakZilberPink

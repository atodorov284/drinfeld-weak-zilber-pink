module

public import DrinfeldWeakZilberPink.Proofs.SpecialSubset
public import DrinfeldWeakZilberPink.Proofs.Intrinsic
public import DrinfeldWeakZilberPink.Infra.RelSys
public import TauCeti.RingTheory.KrullDimension.Integral
public import TauCeti.Order.Catenary
public import TauCeti.RingTheory.Catenary
public import TauCeti.RingTheory.IntegralClosure.GoingDown
public import TauCeti.RingTheory.KrullDimension.Basic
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
# Helpers for `lem:structure`(b), (d): `dim H_L = dim L` and `H_L ∩ H_{L'} ⊇ H_{L ∩ L'}` at `0`

Two helpers of `Proofs/SpecialStructure.lean` (`opus-wz-sh2`).

## `subset_specialSet_interL_aux`

An irreducible `Y ∋ 0` inside `H_L ∩ H_{L'}` lies in `H_{L ∩ L'}`. No formal branch is needed:
for `f ∈ I(H_{L ∩ L'})`, `f(e_G(X))` lies in every prime `𝔭 ⊇ germIdeal Y` of `C⟦X⟧`. Indeed,
`I(H_L) ⊆ I(Y)` gives `g(e_G(X)) ∈ 𝔭` for `g ∈ I(H_L)`, so `X mod 𝔭` satisfies `L` by the formal
criterion (`formal_criterion_mp`), likewise `L'`, hence `L ∩ L'` (`subspace_interL`), and
`formal_criterion_mpr` gives `f(e_G(X)) ∈ 𝔭`. So `f(e_G(X))` lies in the radical of `germIdeal Y`,
`f^N(e_G(X)) ∈ germIdeal Y`, hence `f^N ∈ I(Y)` (`mem_vanishingIdeal_of_eval_eS`, the injectivity of
`𝒪_{Y,0} → 𝒪̂_{Y,0}`) and `f ∈ I(Y)` since `I(Y)` is prime.

## `varDim_specialSet_aux`

`dim H_L = dim L`. The coordinate ring of `H_L` is `C[z] ⊆ C⟦t_1..t_d⟧`, `z = e_G(x(t))`
(`specialIdeal_eq_ker`). Choose pivots `P_λ ⊆ I_λ` of each relation space `R_λ` (reduced echelon
form over `E_λ`, `exists_pivots`); the remaining *free* coordinates `J` number `n - |R| = dim L`
(`card_Jset`).

* Integrality (`integral_rel`): for a pivot `i` with relation `c = e_i + ∑_{k ∈ J} c_k e_k ∈ R_λ`,
  clear denominators by an endomorphism differential `D`; with `π_j = Q_j ∘ Frob^{m_j} ∘ P_j` as
  one-variable polynomials (`exists_pi_poly`) and endomorphisms as one-variable polynomials
  (`exists_morph_poly`), `D(π_i(z_i)) = -∑_k (D c_k)(π_k(z_k))`, a nonconstant polynomial relation
  of `z_i` over `C[z_J]`.
* Independence (`genE_free_injective`): the linear forms `u_k`, `k ∈ J`, of
  `x(t)_k = u_k^{e_k}` are independent (`exists_rightInv`: a vector of `L` vanishing on `J`
  vanishes), and additive series in independent linear forms are algebraically independent
  (`aeval_addSubst_lin_injective`: take `e_k`-th roots of the coefficients, substitute the inverse
  linear map so that the series become `≡ X_k` to order `2`, apply `Intrinsic.le_order_coe_of_le_order_aeval`,
  and undo the exponents with `MvPolynomial.expand`).

Then `C[z]` is integral over the polynomial ring `C[z_J]` and
`TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul` gives `dim H_L = |J| = dim L`.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]


/-! ## 0. Algebraic independence of additive series in independent linear forms -/

section Indep

variable {K : Type*} [Field K]

/-- `e(X_k) ≡ X_k` to order `2` for an additive series with `c_0 = 1`. -/
theorem two_le_order_addSubst_X_sub {J : Type*} (Q : ℕ) (hQ : 2 ≤ Q) (b : ℕ → K) (hb : b 0 = 1)
    (k : J) : (2 : ℕ∞) ≤ (DenisAxSchanuel.addSubst Q b (MvPowerSeries.X k : MvPowerSeries J K) -
      MvPowerSeries.X k).order := by
  have h1 := FormalCriterion.le_order_addSubst_sub Q hQ b
    (w := (MvPowerSeries.X k : MvPowerSeries J K)) (by simp) 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, hb, pow_zero, pow_one, map_one, one_mul,
    pow_one] at h1
  set e := DenisAxSchanuel.addSubst Q b (MvPowerSeries.X k : MvPowerSeries J K)
  have h2 : (2 : ℕ∞) ≤ (MvPowerSeries.C (b 1) *
      (MvPowerSeries.X k : MvPowerSeries J K) ^ Q).order := by
    refine le_trans ?_ MvPowerSeries.le_order_mul
    refine le_trans ?_ (add_le_add zero_le
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero Q (MvPowerSeries.constantCoeff_X k)))
    rw [zero_add]
    exact_mod_cast hQ
  have : e - MvPowerSeries.X k = (e - (MvPowerSeries.X k + MvPowerSeries.C (b 1) *
      MvPowerSeries.X k ^ Q)) + MvPowerSeries.C (b 1) * MvPowerSeries.X k ^ Q := by ring
  rw [this]
  exact le_trans (le_min (by exact_mod_cast h1) h2) MvPowerSeries.min_order_le_add

/-- **Algebraic independence.** For linearly independent linear forms `u_k = ∑_j A_{kj} t_j`
(`A` has a right inverse `B`), additive series `e_k` with `c_0 = 1` and `p`-powers `p^{r_k}`,
the series `e_k(u_k^{p^{r_k}})` are algebraically independent over `K`. -/
theorem aeval_addSubst_lin_injective [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {J : Type*} [Fintype J] [DecidableEq J] {d : ℕ} (A : J → Fin d → K) (B : Fin d → J → K)
    (hAB : ∀ k k', ∑ j, A k j * B j k' = if k = k' then 1 else 0) (Q : ℕ) (hQ : 2 ≤ Q)
    (a : J → ℕ → K) (ha : ∀ k, a k 0 = 1) (r : J → ℕ) :
    Function.Injective (MvPolynomial.aeval (R := K) fun k => DenisAxSchanuel.addSubst Q (a k)
      ((∑ j, MvPowerSeries.C (A k j) * MvPowerSeries.X j : MvPowerSeries (Fin d) K) ^ (p ^ r k))) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [injective_iff_map_eq_zero]
  intro P hP
  set u : J → MvPowerSeries (Fin d) K := fun k => ∑ j, MvPowerSeries.C (A k j) * MvPowerSeries.X j
  have hu0 : ∀ k, MvPowerSeries.constantCoeff (u k) = 0 := fun k => by simp [u, map_sum]
  -- `p^{r_k}`-th roots of the coefficients
  let b : J → ℕ → K := fun k j => if j = 0 then 1 else
    (IsAlgClosed.exists_pow_nat_eq (a k j) (pow_pos (Nat.pos_of_ne_zero hp0) (r k))).choose
  have hb : ∀ k, (fun j => b k j ^ (p ^ r k)) = a k := by
    intro k
    funext j
    by_cases hj : j = 0
    · simp [b, hj, ha]
    · simp only [b, if_neg hj]
      exact (IsAlgClosed.exists_pow_nat_eq (a k j) (pow_pos (Nat.pos_of_ne_zero hp0) (r k))).choose_spec
  have hb0 : ∀ k, b k 0 = 1 := fun k => by simp [b]
  have hf : ∀ k, DenisAxSchanuel.addSubst Q (a k) (u k ^ (p ^ r k)) =
      (DenisAxSchanuel.addSubst Q (b k) (u k)) ^ (p ^ r k) := by
    intro k
    rw [FormalCriterion.addSubst_pow_char Q hQ p (r k) (b k) (hu0 k), hb]
  -- the linear substitution `t ↦ B s`
  let sB : Fin d → MvPowerSeries J K := fun j => ∑ k', MvPowerSeries.C (B j k') * MvPowerSeries.X k'
  have hsB0 : ∀ j, MvPowerSeries.constantCoeff (sB j) = 0 := fun j => by simp [sB, map_sum]
  have hsB : MvPowerSeries.HasSubst sB := MvPowerSeries.hasSubst_of_constantCoeff_zero hsB0
  let Φ : MvPowerSeries (Fin d) K →ₐ[K] MvPowerSeries J K := MvPowerSeries.substAlgHom hsB
  have hΦu : ∀ k, Φ (u k) = MvPowerSeries.X k := by
    intro k
    have hC : ∀ c : K, Φ (MvPowerSeries.C c) = MvPowerSeries.C c := fun c => by
      rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes, ← MvPowerSeries.c_eq_algebraMap]
    simp only [u, map_sum, map_mul, hC, Φ, MvPowerSeries.substAlgHom_X, sB]
    simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← map_sum, hAB]
    simp
  have hΦe : ∀ k, Φ (DenisAxSchanuel.addSubst Q (b k) (u k)) =
      DenisAxSchanuel.addSubst Q (b k) (MvPowerSeries.X k) := by
    intro k
    rw [MvPowerSeries.coe_substAlgHom, FormalCriterion.subst_addSubst Q hQ _ sB hsB0 (hu0 k),
      ← MvPowerSeries.coe_substAlgHom hsB]
    exact congrArg _ (hΦu k)
  set e : J → MvPowerSeries J K := fun k => DenisAxSchanuel.addSubst Q (b k) (MvPowerSeries.X k)
  have he : ∀ k, (2 : ℕ∞) ≤ (e k - MvPowerSeries.X k).order := fun k =>
    two_le_order_addSubst_X_sub Q hQ (b k) (hb0 k) k
  set P' : MvPolynomial J K := MvPolynomial.aeval (fun k => MvPolynomial.X k ^ (p ^ r k)) P
  have hP' : MvPolynomial.aeval e P' = 0 := by
    have h1 := congrArg Φ hP
    rw [map_zero, ← AlgHom.comp_apply, MvPolynomial.comp_aeval] at h1
    rw [← h1, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    refine congrArg (fun v => MvPolynomial.aeval v P) (funext fun k => ?_)
    simp only [map_pow, MvPolynomial.aeval_X]
    change _ = Φ (DenisAxSchanuel.addSubst Q (a k) (u k ^ p ^ r k))
    rw [hf, map_pow, hΦe]
  have hP'0 : P' = 0 := by
    rw [← MvPolynomial.coe_eq_zero_iff, ← MvPowerSeries.order_eq_top_iff, ENat.eq_top_iff_forall_ge]
    intro m
    exact Intrinsic.le_order_coe_of_le_order_aeval e he P' m (by rw [hP']; simp)
  have hr : ∀ k, r k ≤ ∑ k', r k' := fun k =>
    Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hexp : MvPolynomial.expand (p ^ ∑ k', r k') P =
      MvPolynomial.aeval (fun k => MvPolynomial.X k ^ (p ^ (∑ k', r k' - r k))) P' := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    change MvPolynomial.aeval _ P = _
    refine congrArg (fun v => MvPolynomial.aeval v P) (funext fun k => ?_)
    rw [map_pow, MvPolynomial.aeval_X, ← pow_mul, ← pow_add, Nat.sub_add_cancel (hr k)]
  have := MvPolynomial.expand_injective (σ := J) (R := K) (pow_pos (Nat.pos_of_ne_zero hp0)
    (∑ k', r k'))
  apply this
  rw [hexp, hP'0, map_zero, map_zero]

end Indep

namespace SpecialGeneric

open LieSetProof

variable {G : ProdModule Fq Kb}
variable (C : Type u) [Field C] [Algebra Kb C]

/-! ## 1. `H_{L ∩ L'}` contains every irreducible `Y ∋ 0` inside `H_L ∩ H_{L'}` -/

/-- If `Y ⊆ H_L`, the generic formal point of any prime above the germ ideal of `Y` satisfies `L`. -/
theorem sat_of_le_germ [IsAlgClosed C] (R : G.RelSys) (Y : Set (Fin G.n → C))
    (hY : Y ⊆ R.specialSet C) (𝔭 : Ideal (MvPowerSeries (Fin G.n) C)) [𝔭.IsPrime]
    (h𝔭 : G.germIdeal C Y ≤ 𝔭) : R.Sat (G.xS C 𝔭) := by
  have h := formal_criterion_mp G R 𝔭 (fun i => MvPowerSeries.X i) (fun i => by simp) ?_
  · exact h
  intro f hf
  have hfY : f ∈ MvPolynomial.vanishingIdeal C Y := by
    have : f ∈ MvPolynomial.vanishingIdeal C (R.specialSet C) := by
      rw [vanishingIdeal_specialSet]; exact hf
    exact MvPolynomial.vanishingIdeal_anti_mono hY this
  have hE : (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (MvPowerSeries.X i))) =
      fun i => Ideal.Quotient.mk 𝔭 (G.expSeries C i) := by
    funext i; rw [FormalCriterion.expSubst_X]
  rw [hE, FormalCriterion.eval₂_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact h𝔭 (Ideal.subset_span ⟨f, hfY, rfl⟩)

theorem subset_specialSet_interL_aux [IsAlgClosed C] (R R' : G.RelSys) (Y : Set (Fin G.n → C))
    (hY : (MvPolynomial.vanishingIdeal C Y).IsPrime) (h0 : (0 : Fin G.n → C) ∈ Y)
    (h : Y ⊆ R.specialSet C ∩ R'.specialSet C) : Y ⊆ (R.interL R').specialSet C := by
  intro y hy f hf
  suffices hfY : f ∈ MvPolynomial.vanishingIdeal C Y from
    MvPolynomial.mem_vanishingIdeal_iff.1 hfY y hy
  -- `f(e_G(X))` lies in every prime above `germIdeal Y`
  have hrad : MvPolynomial.aeval (G.expSeries C) f ∈ (G.germIdeal C Y).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro 𝔭 ⟨h𝔭, hprime⟩
    have h1 := sat_of_le_germ C R Y (fun z hz => (h hz).1) 𝔭 h𝔭
    have h2 := sat_of_le_germ C R' Y (fun z hz => (h hz).2) 𝔭 h𝔭
    have h3 : (R.interL R').Sat (G.xS C 𝔭) := by
      rw [RelSys.Sat, subspace_interL]
      exact ⟨h1, h2⟩
    have h4 := formal_criterion_mpr G (R.interL R') 𝔭 (fun i => MvPowerSeries.X i)
      (fun i => by simp) h3 f hf
    have hE : (fun i => Ideal.Quotient.mk 𝔭 (G.expSubst C i (MvPowerSeries.X i))) =
        fun i => Ideal.Quotient.mk 𝔭 (G.expSeries C i) := by
      funext i; rw [FormalCriterion.expSubst_X]
    rw [hE, FormalCriterion.eval₂_mk, Ideal.Quotient.eq_zero_iff_mem] at h4
    exact h4
  obtain ⟨N, hN⟩ := hrad
  rw [← map_pow] at hN
  have h5 := Intrinsic.mem_vanishingIdeal_of_eval_eS G Y hY h0 (f ^ N) (by
    rw [Intrinsic.eval_eS_eq, Ideal.Quotient.eq_zero_iff_mem]; exact hN)
  exact hY.mem_of_pow_mem N h5

/-! ## 2. `dim H_L = dim L`: pivots of the relation spaces -/

/-- Pivot coordinates of a subspace `W ⊆ E^ι`: a set `P` of `dim W` coordinates such that for each
`i ∈ P` some `c ∈ W` has `c_i = 1` and `c_{i'} = 0` on the other pivots (reduced echelon form). -/
theorem exists_pivots {E ι : Type*} [Field E] [Fintype ι] [DecidableEq ι]
    (W : Submodule E (ι → E)) :
    ∃ P : Finset ι, P.card = Module.finrank E W ∧
      ∀ i ∈ P, ∃ c ∈ W, c i = 1 ∧ ∀ i' ∈ P, i' ≠ i → c i' = 0 := by
  classical
  let f : ι → Module.Dual E W := fun i => (LinearMap.proj i).comp W.subtype
  have hf : ∀ i (c : W), f i c = (c : ι → E) i := fun i c => rfl
  have hspan : Submodule.span E (Set.range f) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span E (Set.range f))]
    have h0 : (Submodule.span E (Set.range f)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro c hc
      rw [Submodule.mem_dualCoannihilator] at hc
      rw [Submodule.mem_bot]
      ext i
      exact hc (f i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [h0, Submodule.dualAnnihilator_bot]
  obtain ⟨s, hs, hsspan, hsli⟩ := exists_linearIndependent E (Set.range f)
  let b : Module.Basis s E (Module.Dual E W) :=
    Module.Basis.mk hsli (by rw [Subtype.range_coe, hsspan, hspan])
  have hb : ∀ φ, b φ = φ.1 := fun φ => Module.Basis.mk_apply _ _ _
  choose idx hidx using fun φ : s => hs φ.2
  have hidxinj : Function.Injective idx := by
    intro φ ψ h
    apply Subtype.ext
    rw [← hidx φ, ← hidx ψ, h]
  haveI : Fintype s := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  refine ⟨Finset.univ.image idx, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hidxinj, Finset.card_univ, ← Module.finrank_eq_card_basis b,
      Subspace.dual_finrank_eq]
  · intro i hi
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hi
    let c : W := (Module.evalEquiv E W).symm (b.dualBasis φ)
    have hc : ∀ ψ : s, (c : ι → E) (idx ψ) = if ψ = φ then 1 else 0 := by
      intro ψ
      rw [← hf, hidx ψ, ← hb, Module.apply_evalEquiv_symm_apply, Module.Basis.dualBasis_apply_self]
    refine ⟨c, c.2, by rw [hc]; simp, fun i' hi' hne => ?_⟩
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hi'
    rw [hc]
    have : ψ ≠ φ := by rintro rfl; exact hne rfl
    simp [this]

/-- The pivots of `R_λ`. -/
def piv (R : G.RelSys) (lam : Fin G.cd.ℓ) : Finset (G.Idx lam) :=
  (exists_pivots (R.R lam)).choose

theorem card_piv (R : G.RelSys) (lam : Fin G.cd.ℓ) :
    (piv R lam).card = Module.finrank (G.E lam) (R.R lam) :=
  (exists_pivots (R.R lam)).choose_spec.1

theorem piv_rel (R : G.RelSys) (lam : Fin G.cd.ℓ) (i : G.Idx lam) (hi : i ∈ piv R lam) :
    ∃ c ∈ R.R lam, c i = 1 ∧ ∀ i' ∈ piv R lam, i' ≠ i → c i' = 0 :=
  (exists_pivots (R.R lam)).choose_spec.2 i hi

/-- The free (non-pivot) coordinates. -/
def Jset (R : G.RelSys) : Finset (Fin G.n) :=
  Finset.univ.filter fun i => (⟨i, rfl⟩ : G.Idx (G.cd.cls i)) ∉ piv R (G.cd.cls i)

/-- There are `dim L` free coordinates. -/
theorem card_Jset (R : G.RelSys) : (Jset R).card = R.dim := by
  classical
  have h1 : (Jset R).card = ∑ lam, ((Finset.univ : Finset (G.Idx lam)) \ piv R lam).card := by
    rw [Jset, Finset.card_filter,
      ← Fintype.sum_equiv (Equiv.sigmaFiberEquiv G.cd.cls) _ _ (fun _ => rfl), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hc : ((Finset.univ : Finset (G.Idx lam)) \ piv R lam).card =
        ∑ y : G.Idx lam, if y ∉ piv R lam then 1 else 0 := by
      rw [Finset.sum_boole, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    rw [hc]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨i, hi⟩ := y
    subst hi
    rfl
  have h2 : ∀ lam, ((Finset.univ : Finset (G.Idx lam)) \ piv R lam).card =
      Fintype.card (G.Idx lam) - Module.finrank (G.E lam) (R.R lam) := by
    intro lam
    rw [Finset.card_univ_sdiff, card_piv]
  have h3 : ∀ lam, Module.finrank (G.E lam) (R.R lam) ≤ Fintype.card (G.Idx lam) := by
    intro lam
    rw [← card_piv]
    exact Finset.card_le_univ _
  rw [h1, Finset.sum_congr rfl fun lam _ => h2 lam, Finset.sum_tsub_distrib _ fun lam _ => h3 lam,
    sum_card_Idx, R.dim_eq]
  rfl

/-! ## 3. The coordinate ring of `H_L` is integral over the free coordinates -/

/-- A morphism `b : χ → ψ` is a one-variable polynomial `q` with `q(e_χ(g)) = e_ψ(db · g)`. -/
theorem exists_morph_poly {χ ψ : DrinfeldData Fq Kb} {bb : ℕ → Kb} (hb : IsMorphG χ ψ bb) :
    ∃ q : Polynomial C, ∀ {N : ℕ} (g : MvPowerSeries (Fin N) C),
      MvPowerSeries.constantCoeff g = 0 →
      Polynomial.aeval (DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC χ) g) q =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC ψ)
          (MvPowerSeries.C (algebraMap Kb C (bb 0)) * g) := by
  obtain ⟨B, hB⟩ := hb.2.2.1
  refine ⟨∑ j ∈ Finset.range (B + 1), Polynomial.C (algebraMap Kb C (bb j)) *
    Polynomial.X ^ (Fintype.card Fq ^ j), fun g hg => ?_⟩
  rw [← FormalCriterion.apE_addSubst_morph hb hB hg]
  simp [FormalCriterion.apE, MvPowerSeries.algebraMap_apply]

/-- `π_j = Q_j ∘ Frob^{m_j} ∘ P_j` as a one-variable polynomial: `π_j(e_{φ_j}(y)) = e_{ψ_λ}(β_j y^{m_j})`. -/
theorem exists_pi_poly (lam : Fin G.cd.ℓ) (j : G.Idx lam) :
    ∃ π : Polynomial C, ∀ {N : ℕ} (y : MvPowerSeries (Fin N) C),
      MvPowerSeries.constantCoeff y = 0 →
      Polynomial.aeval (G.expSubst C j.1 y) π =
        DenisAxSchanuel.addSubst (Fintype.card Fq) (FormalCriterion.eC (G.cd.ψ lam))
          (MvPowerSeries.C (algebraMap Kb C (G.β j.1)) * y ^ G.m j.1) := by
  have hQm : IsMorphG (G.N j.1).φnat (G.cd.ψ lam) (G.cd.iso j.1) := by
    have h := G.cd.iso_morph j.1
    rwa [j.2] at h
  obtain ⟨qP, hqP⟩ := exists_morph_poly (C := C) (G.N j.1).P_morph
  obtain ⟨qQ, hqQ⟩ := exists_morph_poly (C := C) hQm
  obtain ⟨km, hkm⟩ := FormalCriterion.m_eq_pow G j.1
  have hm0 : G.m j.1 ≠ 0 := FormalCriterion.m_ne_zero' G j.1
  refine ⟨qQ.comp (qP ^ G.m j.1), fun y hy => ?_⟩
  have hy0 : MvPowerSeries.constantCoeff (y ^ G.m j.1) = 0 := by
    rw [map_pow, hy, zero_pow hm0]
  rw [Polynomial.aeval_comp, map_pow, FormalCriterion.expSubst_eq, hqP y hy, (G.N j.1).P_zero,
    map_one, map_one, one_mul]
  have hn := FormalCriterion.addSubst_nat (C := C) (G.N j.1) hkm hy
  change DenisAxSchanuel.addSubst _ _ y ^ G.m j.1 = DenisAxSchanuel.addSubst _ _ (y ^ G.m j.1) at hn
  rw [hn, hqQ _ hy0]
  rfl

/-- Every coordinate `z_i = e_G(x(t))_i` satisfies a nonconstant one-variable polynomial over the
algebra generated by the free coordinates. -/
theorem mem_piv_of_not_mem_Jset (R : G.RelSys) {lam : Fin G.cd.ℓ} (j : G.Idx lam)
    (h : j.1 ∉ Jset R) : j ∈ piv R lam := by
  obtain ⟨j, hj⟩ := j
  subst hj
  simpa [Jset] using h

theorem integral_rel (R : G.RelSys) (i : Fin G.n) :
    ∃ (g : Polynomial C) (F : MvPolynomial (Jset R) C), g.natDegree ≠ 0 ∧
      Polynomial.aeval (genE C R i) g = MvPolynomial.aeval (fun k : Jset R => genE C R k.1) F := by
  classical
  by_cases hi : i ∈ Jset R
  · exact ⟨Polynomial.X, MvPolynomial.X ⟨i, hi⟩, by simp, by simp⟩
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  let : Algebra (RatFunc Fq) C := ((algebraMap Kb C).comp (algebraMap (RatFunc Fq) Kb)).toAlgebra
  let i' : G.Idx (G.cd.cls i) := ⟨i, rfl⟩
  have hpiv : i' ∈ piv R (G.cd.cls i) := mem_piv_of_not_mem_Jset R i' hi
  obtain ⟨c, hc, hci, hc0⟩ := piv_rel R _ i' hpiv
  obtain ⟨D, hD, hD0, hDc⟩ := FormalCriterion.exists_common_denom (G.cd.ψ_s (G.cd.cls i)) c
  choose π hπ using exists_pi_poly (C := C) (G := G) (G.cd.cls i)
  obtain ⟨bD, hbD, hbD0⟩ := hD
  obtain ⟨qD, hqD⟩ := exists_morph_poly (C := C) hbD
  choose bb hbb hbb0 using hDc
  choose qq hqq using fun j => exists_morph_poly (C := C) (hbb j)
  set eψ := FormalCriterion.eC (C := C) (G.cd.ψ (G.cd.cls i))
  have hx0 : ∀ j, MvPowerSeries.constantCoeff (genX C R j) = 0 := genX_constantCoeff C R
  have hm0 : ∀ j, MvPowerSeries.constantCoeff
      (MvPowerSeries.C (algebraMap Kb C (G.β j)) * genX C R j ^ G.m j) = 0 := by
    intro j
    rw [map_mul, map_pow, hx0, zero_pow (FormalCriterion.m_ne_zero' G j), mul_zero]
  let t : G.Idx (G.cd.cls i) → MvPowerSeries (Fin R.dim) C := fun j =>
    DenisAxSchanuel.addSubst (Fintype.card Fq) eψ (MvPowerSeries.C (algebraMap Kb C
      (D * (c j : Kb))) * (MvPowerSeries.C (algebraMap Kb C (G.β j.1)) * genX C R j.1 ^ G.m j.1))
  have ht : ∀ j, Polynomial.aeval (genE C R j.1) ((qq j).comp (π j)) = t j := by
    intro j
    rw [Polynomial.aeval_comp, genE, hπ j _ (hx0 j.1), hqq j _ (hm0 j.1), hbb0 j]
  have hg : Polynomial.aeval (genE C R i) (qD.comp (π i')) = t i' := by
    rw [Polynomial.aeval_comp, genE, hπ i' _ (hx0 i), hqD _ (hm0 i), hbD0]
    simp only [t, hci]
    rw [OneMemClass.coe_one, mul_one]
  -- the relation
  have hrel : ∑ j : G.Idx (G.cd.cls i), MvPowerSeries.C (algebraMap Kb C (c j : Kb)) *
      (MvPowerSeries.C (algebraMap Kb C (G.β j.1)) * genX C R j.1 ^ G.m j.1) = 0 := by
    have h := (FormalCriterion.mem_subspace_iff G R _).1 (sat_genX C R) _ c hc
    rw [FormalCriterion.form_apply] at h
    simpa [ProdModule.nu, MvPowerSeries.algebraMap_apply] using h
  have hsum : ∑ j, t j = 0 := by
    simp only [t]
    rw [← DenisAxSchanuel.addSubst_sum_arg]
    simp_rw [map_mul (algebraMap Kb C), map_mul MvPowerSeries.C, mul_assoc]
    rw [← Finset.mul_sum, hrel, mul_zero]
    exact DenisAxSchanuel.addSubst_zero (by omega) _
  have hsplit : ∀ j, t j = (if j = i' then t j else 0) +
      (if hj : j.1 ∈ Jset R then t j else 0) := by
    intro j
    by_cases hji : j = i'
    · subst hji
      simp [i', hi]
    · by_cases hj : j.1 ∈ Jset R
      · simp [hji, hj]
      · have hcj := hc0 j (mem_piv_of_not_mem_Jset R j hj) hji
        simp only [hji, hj, if_false, dite_false, add_zero, t, hcj]
        simp only [ZeroMemClass.coe_zero, mul_zero, map_zero, zero_mul]
        exact DenisAxSchanuel.addSubst_zero (by omega) _
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, if_true] at hsum
  refine ⟨qD.comp (π i'), -∑ j : G.Idx (G.cd.cls i), if hj : j.1 ∈ Jset R then
    Polynomial.aeval (MvPolynomial.X ⟨j.1, hj⟩) ((qq j).comp (π j)) else 0, ?_, ?_⟩
  · -- `g` is not constant
    intro h0
    have hgC := Polynomial.eq_C_of_natDegree_eq_zero h0
    let y : MvPowerSeries (Fin 1) C := MvPowerSeries.X 0
    have hy : MvPowerSeries.constantCoeff y = 0 := by simp [y]
    have hmy : MvPowerSeries.constantCoeff
        (MvPowerSeries.C (algebraMap Kb C (G.β i)) * y ^ G.m i) = 0 := by
      rw [map_mul, map_pow, hy, zero_pow (FormalCriterion.m_ne_zero' G i), mul_zero]
    have hev : Polynomial.aeval (G.expSubst C i y) (qD.comp (π i')) =
        DenisAxSchanuel.addSubst (Fintype.card Fq) eψ (MvPowerSeries.C (algebraMap Kb C D) *
          (MvPowerSeries.C (algebraMap Kb C (G.β i)) * y ^ G.m i)) := by
      rw [Polynomial.aeval_comp, hπ i' _ hy, hqD _ hmy, hbD0]
    have hw0 : MvPowerSeries.constantCoeff (MvPowerSeries.C (algebraMap Kb C D) *
        (MvPowerSeries.C (algebraMap Kb C (G.β i)) * y ^ G.m i)) = 0 := by
      rw [map_mul, hmy, mul_zero]
    obtain ⟨u, hu0, hu⟩ := FormalCriterion.addSubst_eq_mul (Fintype.card Fq) hQ eψ hw0
    have he0 : eψ 0 = 1 := by simp [eψ, FormalCriterion.eC, DenisAxSchanuel.expCoeff_zero]
    have hune : u ≠ 0 := by
      intro h; rw [h, map_zero, he0] at hu0; exact zero_ne_one hu0
    have hwne : MvPowerSeries.C (algebraMap Kb C D) *
        (MvPowerSeries.C (algebraMap Kb C (G.β i)) * y ^ G.m i) ≠ 0 := by
      refine mul_ne_zero ?_ (mul_ne_zero ?_ (pow_ne_zero _ ?_))
      · simpa using hD0
      · simpa using G.β_ne_zero i
      · exact MvPowerSeries.X_ne_zero 0
    rw [hu, hgC, Polynomial.aeval_C] at hev
    have h1 := congrArg MvPowerSeries.constantCoeff hev
    rw [map_mul, hw0, zero_mul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, MvPowerSeries.constantCoeff_C] at h1
    rw [h1, map_zero] at hev
    exact mul_ne_zero hwne hune hev.symm
  · rw [hg, map_neg, map_sum]
    rw [eq_neg_iff_add_eq_zero, ← hsum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 ∈ Jset R
    · rw [dif_pos hj, dif_pos hj, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, ht]
    · rw [dif_neg hj, dif_neg hj, map_zero]

/-! ## 4. The free coordinates are algebraically independent -/

/-- A vector of `L` vanishing on the free coordinates vanishes on the pivots. -/
theorem pivot_zero (R : G.RelSys) (v : Fin G.n → Kb) (hv : v ∈ R.subspace Kb)
    (hJ : ∀ k ∈ Jset R, v k = 0) (lam : Fin G.cd.ℓ) (i : G.Idx lam) (hi : i ∈ piv R lam) :
    v i.1 = 0 := by
  obtain ⟨c, hc, hci, hc0⟩ := piv_rel R lam i hi
  have h := (FormalCriterion.mem_subspace_iff G R v).1 hv lam c hc
  rw [FormalCriterion.form_apply, Finset.sum_eq_single i] at h
  · simpa [hci] using h
  · intro i' _ hne
    by_cases hp : i' ∈ piv R lam
    · rw [hc0 i' hp hne]; simp
    · have : i'.1 ∈ Jset R := by
        obtain ⟨j, hj⟩ := i'
        subst hj
        simpa [Jset] using hp
      rw [hJ _ this, mul_zero]
  · simp

theorem eq_zero_of_free (R : G.RelSys) (v : Fin G.n → Kb) (hv : v ∈ R.subspace Kb)
    (hJ : ∀ k ∈ Jset R, v k = 0) : v = 0 := by
  funext i
  by_cases hi : i ∈ Jset R
  · exact hJ i hi
  · refine pivot_zero R v hv hJ (G.cd.cls i) ⟨i, rfl⟩ ?_
    simpa [Jset] using hi

/-- The free coordinates of the parametrization of `V₀` are a linear isomorphism: a right inverse. -/
theorem exists_rightInv (R : G.RelSys) : ∃ B : Fin R.dim → Jset R → Kb,
    ∀ k k', ∑ j, avec R j k.1 * B j k' = if k = k' then 1 else 0 := by
  classical
  let T : (Fin R.dim → Kb) →ₗ[Kb] (Jset R → Kb) :=
    (LinearMap.pi fun k : Jset R => LinearMap.proj k.1) ∘ₗ Alin R
  have hT : ∀ c k, T c k = ∑ j, avec R j k.1 * c j := by
    intro c k
    simp [T, Alin_apply, Finset.sum_apply, mul_comm]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    have hu : Alin R c ∈ V0 R := by
      simp only [Alin, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      exact Submodule.coe_mem _
    have hJ : ∀ k ∈ Jset R, Alin R c k = 0 := fun k hk => congrFun hc ⟨k, hk⟩
    have hM : 0 < ringChar Fq ^ Ktot G := pow_pos (prime_ringChar (Fq := Fq)).pos _
    have hv := eq_zero_of_free R _ hu (fun k hk => by
      simp [hJ k hk, zero_pow hM.ne'])
    have hu0 : Alin R c = 0 := by
      funext i
      have := congrFun hv i
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Pi.zero_apply, mul_eq_zero,
        G.β_ne_zero i, false_or] at this
      exact pow_eq_zero_iff hM.ne' |>.1 this
    have := ker_Alin R
    rw [LinearMap.ker_eq_bot] at this
    exact (Submodule.mem_bot Kb).2 (this (hu0.trans (map_zero _).symm))
  have hsurj : Function.Surjective T := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj
    rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_Jset]
  choose c hc using hsurj
  refine ⟨fun j k' => c (Pi.single k' 1) j, fun k k' => ?_⟩
  rw [← hT, hc]
  simp [Pi.single_apply, eq_comm]

theorem genE_free_injective [IsAlgClosed C] (R : G.RelSys) :
    Function.Injective (MvPolynomial.aeval (R := C) (fun k : Jset R => genE C R k.1)) := by
  classical
  obtain ⟨B, hB⟩ := exists_rightInv R
  haveI : Fact (ringChar Fq).Prime := ⟨prime_ringChar (Fq := Fq)⟩
  haveI := charP_of_alg (Fq := Fq) (Kb := Kb) C
  have hQ : 2 ≤ Fintype.card Fq := by have := Fintype.one_lt_card (α := Fq); omega
  have h := aeval_addSubst_lin_injective (K := C) (ringChar Fq) (J := Jset R)
    (fun k j => algebraMap Kb C (avec R j k.1)) (fun j k => algebraMap Kb C (B j k)) (by
      intro k k'
      simp_rw [← map_mul, ← map_sum, hB]
      split_ifs <;> simp)
    (Fintype.card Fq) hQ (fun k => FormalCriterion.eC (C := C) (G.φ k.1))
    (fun k => by simp [FormalCriterion.eC, DenisAxSchanuel.expCoeff_zero])
    (fun k => Ktot G - kexp G k.1)
  convert h using 3
  funext k
  rw [genE, FormalCriterion.expSubst_eq, genX, genLin]
  rfl

/-! ## 5. Assembly -/

set_option synthInstance.maxHeartbeats 400000 in
theorem varDim_specialSet_aux [IsAlgClosed C] (R : G.RelSys) :
    varDim (R.specialSet C) = (R.dim : WithBot ℕ∞) := by
  unfold varDim
  rw [vanishingIdeal_specialSet, specialIdeal_eq_ker]
  set I := RingHom.ker (genHom C R)
  let θ : (MvPolynomial (Fin G.n) C ⧸ I) →ₐ[C] MvPowerSeries (Fin R.dim) C :=
    Ideal.Quotient.liftₐ I (genHom C R) (fun a ha => ha)
  have hθmk : ∀ f, θ (Ideal.Quotient.mk I f) = genHom C R f := fun f => rfl
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hθmk] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.2 hx
  let ι : MvPolynomial (Jset R) C →ₐ[C] (MvPolynomial (Fin G.n) C ⧸ I) :=
    MvPolynomial.aeval fun k => Ideal.Quotient.mk I (MvPolynomial.X k.1)
  have hθι : θ.comp ι = MvPolynomial.aeval (fun k : Jset R => genE C R k.1) := by
    refine MvPolynomial.algHom_ext fun k => ?_
    simp [ι, hθmk, genHom]
  have hι : Function.Injective ι := by
    intro a b hab
    apply genE_free_injective C R
    rw [← hθι]
    simp [hab]
  let _ : Algebra (MvPolynomial (Jset R) C) (MvPolynomial (Fin G.n) C ⧸ I) := ι.toRingHom.toAlgebra
  have hι' : ∀ a, algebraMap (MvPolynomial (Jset R) C) (MvPolynomial (Fin G.n) C ⧸ I) a = ι a :=
    fun a => rfl
  haveI : IsScalarTower C (MvPolynomial (Jset R) C) (MvPolynomial (Fin G.n) C ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun a => (ι.commutes a).symm
  haveI : FaithfulSMul (MvPolynomial (Jset R) C) (MvPolynomial (Fin G.n) C ⧸ I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hι
  have hX : ∀ i, IsIntegral (MvPolynomial (Jset R) C) (Ideal.Quotient.mk I (MvPolynomial.X i)) := by
    intro i
    obtain ⟨g, F, hg, hgF⟩ := integral_rel C R i
    have hg0 : g ≠ 0 := by rintro rfl; simp at hg
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg0
    set g' := Polynomial.C g.leadingCoeff⁻¹ * g
    have hg'm : g'.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc)
    have hg'd : g'.natDegree = g.natDegree :=
      Polynomial.natDegree_C_mul (inv_ne_zero hlc)
    refine IsIntegral.of_aeval_monic (p := g'.map (algebraMap C (MvPolynomial (Jset R) C)))
      (hg'm.map _) ?_ ?_
    · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap C _).injective, hg'd]; exact hg
    · rw [Polynomial.aeval_map_algebraMap]
      have : Polynomial.aeval (Ideal.Quotient.mk I (MvPolynomial.X i)) g =
          algebraMap (MvPolynomial (Jset R) C) _ F := by
        apply hθ
        rw [hι', ← Polynomial.aeval_algHom_apply, hθmk]
        change _ = (θ.comp ι) F
        rw [hθι, ← hgF]
        simp [genHom]
      rw [map_mul, Polynomial.aeval_C, this, IsScalarTower.algebraMap_apply C
        (MvPolynomial (Jset R) C), ← map_mul]
      exact isIntegral_algebraMap
  haveI : Algebra.IsIntegral (MvPolynomial (Jset R) C) (MvPolynomial (Fin G.n) C ⧸ I) := by
    constructor
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
        IsScalarTower.algebraMap_apply C (MvPolynomial (Jset R) C)]
      exact isIntegral_algebraMap
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f j hf => rw [map_mul]; exact hf.mul (hX j)
  rw [TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul
      (R := MvPolynomial (Jset R) C) (S := MvPolynomial (Fin G.n) C ⧸ I),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_eq_fintype_card, Fintype.card_coe, card_Jset]

end SpecialGeneric

end

end WeakZilberPink

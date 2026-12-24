module

public import DrinfeldWeakZilberPink.Infra.HSFormal
public import DrinfeldWeakZilberPink.Infra.RelSys
public import DrinfeldWeakZilberPink.Proofs.UltraASAux
public import DrinfeldWeakZilberPink.Proofs.UltraASReps
public import DrinfeldWeakZilberPink.Proofs.UltraASExp
public import DrinfeldWeakZilberPink.Infra.HSFrob

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task A4: `prop:multiscale` and `thm:ultraAS`

Manuscript: `~/dev/drinfeld-weak-zilber-pink/paper/manuscript/main.tex`, Section 5.4, proofs of
`lem:ultra`, `prop:multiscale` and `thm:ultraAS`. Frozen statements: `WeakZilberPink.multiscale`,
`WeakZilberPink.ultraAS` (`StatementAux.lean`). This file does not import `StatementAux.lean`.
The still open frozen inputs enter as hypotheses with literally their frozen statements:

* `HSASProp` = the frozen `thm:HSAS` (`WeakZilberPink.HSAS hP hT`, task A3),
* `HSformalFrobBProp` = clause (b) of the frozen `HSformal_frob` (task of `opus-wz-hfb`).

`lem:HSformal` itself is `HSformal_proof` and clause (a) of `HSformal_frob` is `HSformal_frob_a`
(both proved, `Infra/HSFormal.lean`).

## Route (statement-first split)

* `multiscale_of` (= frozen `multiscale` minus `hP hT`, plus the two hypotheses): strong induction
  on `s` through `multiscale_step`.
* `multiscale_step`: one Frobenius scale. `scale_choice` picks, for `U`-almost all `N`, the
  structure `D_N` of `lem:HSformal` (rank `h` constant along `U`), the scale
  `e_N = min_j e_j(N)`, the index `j_0` attaining it, `p^{e_N}`-th roots `g_{j,N}` of `u_{j,N}`
  and `E_{j,N}` of `e_ψ(u_{j,N})` with `(g, E)` an exponential pair for the rescaled
  coefficients, and `k_0` with `δ_{k_0} g_{j_0,N} ≠ 0`. On the ultraproduct `K'` of the twisted
  fields `Twist p K_N e_N` (`UltraASAux`) the original structures form `D'*`, the pairs
  `([g_j], [E_j])` are exponential (`Ultraproduct.isExpPair_mk`), and the Jacobian rank of `[g]` is
  `≥ 1` (`Ultraproduct.le_jacRank_mk`). `HSAS_reps` (frozen `HSAS` for the tuple of
  representatives `ψ_{lam j}`) gives independence over `F' = K'^{D'*}`; `twistFrob` maps it into
  `K*` (`algebraicIndependent_map_subfield`), onto the frozen family. The relations modulo `F'`
  (`relModConst`) give the arguments `κ_c`, honestly independent and of smaller number, the
  induction hypothesis applies to them, `κ_c, e_ψ(κ_c) ∈ twistFrob(F')`
  (`mem_constField_of_isExpPair`), `e_ψ(κ_c)` is integral over `Kb[e_ψ(u)]`
  (`exp_linComb_integral`), and `exists_algebraicIndependent_of_tower` concludes.
* `ultraAS_of`: `ultra_choice` gives `D_N` and a fixed nonzero `h' × h'` minor (`h' ≥ h`);
  `D*` on `K*`, `(x*, e_G(x*))` exponential (`HSformalFrobBProp` with `e = 0`), Jacobian rank
  `≥ h'`, frozen `HSAS` over `F_1 = K*^{D*}`; the relations of `R_1 = R_{F_1}(x*)` in a complement
  of `R_∞` give `κ_c = ℓ_c(x*)`, `multiscale_of` applies to them, `e_{ψ_λ}(κ_c)` is integral over
  `Kb[e_G(x*)]` (`eqN_integral`, eq. `eq:N`), and the tower lemma concludes.
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule MvPowerSeries Filter
open scoped RatFunc

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

variable (Fq Kb) in
/-- Clause (b) of the frozen `HSformal_frob` (`lem:ultra`(b) at one `N`). -/
def HSformalFrobBProp : Prop :=
  ∀ {C : Type u} [Field C] [IsAlgClosed C] [Algebra Kb C] {n h : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin n) C)) [𝔭.IsPrime],
    ∀ (H : HSField Kb (LL C n 𝔭) h) (c c' : ℕ → Kb) (e : ℕ),
      (∀ j, c' j ^ (ringChar Fq ^ e) = c j) →
      ∀ f : MvPowerSeries (Fin n) C, MvPowerSeries.constantCoeff f = 0 →
      ∀ g : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭 f) = g ^ (ringChar Fq ^ e) →
      ∃ E : LL C n 𝔭,
        algebraMap (SS C n 𝔭) (LL C n 𝔭) (Ideal.Quotient.mk 𝔭
          (DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb C (c j)) f)) =
            E ^ (ringChar Fq ^ e) ∧
        H E = algebraMap (LL C n 𝔭) _ E +
          DenisAxSchanuel.addSubst (Fintype.card Fq) (fun j => algebraMap Kb (LL C n 𝔭) (c' j))
            (H g - algebraMap (LL C n 𝔭) _ g)

/-! ### Exponentials of linear combinations (eq. `eq:N`) -/

/-- **Endomorphisms and the exponential.** For `b ∈ E_l^J`, `e_{ψ_l}(∑_j b_j f_j)` is integral
over `Kb[e_{ψ_l}(f_j)]`, by a monic polynomial over `Kb` independent of `C` and of the `f_j`.
Route: write `b_j = r_j / a` with `r_j ∈ R_{ψ_l}` (the order of differentials of endomorphisms,
`endDiffs`) and `0 ≠ a ∈ 𝔽_q[T]`; then `ψ_{l,a}(e(∑ b_j f_j)) = ∑_j [r_j](e(f_j))` by
`P ∘ e_ψ = e_ψ ∘ (dP · Z)` (generic-field form of `IsMorphism.addComp_expCoeff`), and
`ψ_{l,a}` is an additive polynomial with nonzero leading coefficient. -/
theorem exp_linComb_integral (G : ProdModule Fq Kb) (l : Fin G.cd.ℓ) {J : Type} [Fintype J]
    (b : J → G.E l) :
    ∃ P : Polynomial (MvPolynomial J Kb), P.Monic ∧
      ∀ (C : Type u) [Field C] [Algebra Kb C] {M : ℕ} (f : J → MvPowerSeries (Fin M) C),
        (∀ j, MvPowerSeries.constantCoeff (f j) = 0) →
        Polynomial.eval₂ (MvPolynomial.aeval (fun j => DenisAxSchanuel.addSubst (G.cd.ψ l).Q0
            (fun k => algebraMap Kb C ((G.cd.ψ l).expCoeff k)) (f j))).toRingHom
          (DenisAxSchanuel.addSubst (G.cd.ψ l).Q0
            (fun k => algebraMap Kb C ((G.cd.ψ l).expCoeff k))
            (∑ j, algebraMap Kb (MvPowerSeries (Fin M) C) (b j : Kb) * f j)) P = 0 :=
  exp_endo_integral (G.cd.ψ l) (G.cd.ψ_s l) b

/-- **Eq. `eq:N`, integral form.** For `c ∈ E_l^{I_l}`, `e_{ψ_l}(ℓ_c(X))` is integral over
`Kb[e_G(X)]` by a monic polynomial over `Kb` independent of `C`. Route: Lemma `lem:pinu`(b),
`e_{ψ_l}(β_i X_i^{m_i}) = π_i(e_{φ_i}(X_i))` with `π_i = Q_i ∘ Frob^{m_i} ∘ P_i` (normalization
data), combined with `exp_linComb_integral`. -/
theorem eqN_integral (G : ProdModule Fq Kb) (l : Fin G.cd.ℓ) (c : G.Idx l → G.E l) :
    ∃ P : Polynomial (MvPolynomial (Fin G.n) Kb), P.Monic ∧
      ∀ (C : Type u) [Field C] [Algebra Kb C],
        Polynomial.eval₂ (MvPolynomial.aeval (G.expSeries C)).toRingHom
          (DenisAxSchanuel.addSubst (G.cd.ψ l).Q0
            (fun k => algebraMap Kb C ((G.cd.ψ l).expCoeff k))
            (G.form (MvPowerSeries (Fin G.n) C) l c (G.nu MvPowerSeries.X))) P = 0 :=
  eqN_integral_proof G l c

/-! ### `prop:multiscale` -/

/-- `Frac S` image of a `Kb`-linear combination of power series. -/
theorem algebraMap_mk_linComb {C : Type*} [Field C] [Algebra Kb C] {M : ℕ}
    (𝔭 : Ideal (MvPowerSeries (Fin M) C)) [𝔭.IsPrime] {J : Type*} [Fintype J] (b : J → Kb)
    (f : J → MvPowerSeries (Fin M) C) :
    algebraMap (SS C M 𝔭) (LL C M 𝔭) (Ideal.Quotient.mk 𝔭
      (∑ j, algebraMap Kb (MvPowerSeries (Fin M) C) (b j) * f j)) =
      ∑ j, algebraMap Kb (LL C M 𝔭) (b j) *
        algebraMap (SS C M 𝔭) (LL C M 𝔭) (Ideal.Quotient.mk 𝔭 (f j)) := by
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1

/-- The dimension of the formal families is constant along `U`. -/
theorem constant_dim {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u)
    [∀ N, Field (C N)] {M : ℕ} (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin M) (C N)))
    [∀ N, (𝔭 N).IsPrime] :
    ∃ h : ℕ, ∀ᶠ N in (𝒰 : Filter ι), ringKrullDim (SS (C N) M (𝔭 N)) = h := by
  have hex : ∀ᶠ N in (𝒰 : Filter ι), ∃ a : Fin (M + 1),
      ringKrullDim (SS (C N) M (𝔭 N)) = (a : ℕ) := Filter.Eventually.of_forall fun N => by
    obtain ⟨h, hle, hh⟩ := exists_ringKrullDim_SS_eq (C N) M (𝔭 N)
    exact ⟨⟨h, Nat.lt_succ_of_le hle⟩, hh⟩
  obtain ⟨a, ha⟩ := Ultrafilter.exists_eventually_of_finite 𝒰 hex
  exact ⟨a, ha⟩

section Multiscale

variable (G : ProdModule Fq Kb) {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u)
  [∀ N, Field (C N)] [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)] {M : ℕ}
  (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin M) (C N))) [∀ N, (𝔭 N).IsPrime]

/-- The conclusion of `prop:multiscale` for arguments indexed by a finite type `J` (all `lam`,
`f`); the frozen statement is the case `J = Fin s`. -/
def MultiscaleConcl (J : Type) [Fintype J] : Prop :=
  ∀ (lam : J → Fin G.cd.ℓ) (f : J → ∀ N, MvPowerSeries (Fin M) (C N)),
    (∀ j N, MvPowerSeries.constantCoeff (f j N) = 0) →
    (∀ l : Fin G.cd.ℓ, ∀ c : {j : J // lam j = l} → G.E l,
      (∀ᶠ N in (𝒰 : Filter ι), ∑ j, algebraMap Kb (SS (C N) M (𝔭 N)) (c j : Kb) *
        Ideal.Quotient.mk (𝔭 N) (f j.1 N) = 0) → c = 0) →
    ∃ t : Finset (J ⊕ J), t.card = Fintype.card J ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) M (𝔭 N)))).fieldRange
        (fun j : t => Ultraproduct.mk 𝒰 (fun N => LL (C N) M (𝔭 N)) (fun N =>
          algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
            (Sum.elim (fun j => f j N)
              (fun j => DenisAxSchanuel.addSubst (G.cd.ψ (lam j)).Q0
                (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam j)).expCoeff k)) (f j N)) j.1))))

/-- **One Frobenius scale** (`lem:HSformal`, `lem:ultra`(b), choice of `e_N`, `j_0`, `k_0`). For
nonempty `J` and honestly nonzero arguments: a rank `h`, structures `D_N` (those of
`lem:HSformal` for `U`-almost all `N`), scales `e_N`, `p^{e_N}`-th roots `c'_l` of the
coefficients of `e_{ψ_l}`, roots `g_{j,N}` of `u_{j,N}` and `E_{j,N}` of `e_ψ(u_{j,N})` forming
exponential pairs for `c'`, and `δ_{k_0} g_{j_0,N} ≠ 0`. Route: `HSformal_proof` at the
`U`-a.e. constant dimension (`exists_ringKrullDim_SS_eq`, `mk_eq_zero_of_ringKrullDim_eq_zero`
for `h ≥ 1`), `e_N` the least `e` such that some `u_{j,N}` is not a `p^{e+1}`-th power
(`HSformal_frob_a`), `j_0`, `k_0` by `Ultrafilter.exists_eventually_of_finite`,
`g_{j_0,N} ∉ K_N^p` and `lem:HSformal`(ii), `E` by `hfrob`. -/
theorem scale_choice (hfrob : HSformalFrobBProp.{u} Fq Kb) {J : Type} [Fintype J] (j₁ : J)
    (lam : J → Fin G.cd.ℓ) (f : J → ∀ N, MvPowerSeries (Fin M) (C N))
    (hf : ∀ j N, MvPowerSeries.constantCoeff (f j N) = 0)
    (hne : ∀ j, ∀ᶠ N in (𝒰 : Filter ι), Ideal.Quotient.mk (𝔭 N) (f j N) ≠ 0) :
    ∃ (h : ℕ) (D : ∀ N, HSField Kb (LL (C N) M (𝔭 N)) h) (e : ι → ℕ) (j0 : J) (k0 : Fin h)
      (c' : Fin G.cd.ℓ → ℕ → ι → Kb) (g E : J → ∀ N, LL (C N) M (𝔭 N)),
      (∀ l k N, c' l k N ^ (ringChar Fq ^ e N) = (G.cd.ψ l).expCoeff k) ∧
      ∀ᶠ N in (𝒰 : Filter ι),
        (∀ c : C N, D N (algebraMap (C N) (LL (C N) M (𝔭 N)) c) =
          algebraMap (LL (C N) M (𝔭 N)) _ (algebraMap (C N) (LL (C N) M (𝔭 N)) c)) ∧
        (∀ j, algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))
          (Ideal.Quotient.mk (𝔭 N) (f j N)) = g j N ^ (ringChar Fq ^ e N)) ∧
        (∀ j, algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))
          (Ideal.Quotient.mk (𝔭 N) (DenisAxSchanuel.addSubst (G.cd.ψ (lam j)).Q0
            (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam j)).expCoeff k)) (f j N))) =
              E j N ^ (ringChar Fq ^ e N)) ∧
        (∀ j, (D N).IsExpPair (G.cd.ψ (lam j)).Q0
          (fun k => algebraMap Kb (LL (C N) M (𝔭 N)) (c' (lam j) k N)) (g j N) (E j N)) ∧
        (D N).delta k0 (g j0 N) ≠ 0 := by
  classical
  set p := ringChar Fq with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP Kb p := ProdModule.charP_ringChar (Fq := Fq) Kb Kb
  have hQ : ∀ l, (G.cd.ψ l).Q0 = Fintype.card Fq := fun l => by
    rw [DenisAxSchanuel.DrinfeldData.Q0, G.cd.ψ_s l, pow_one]
  obtain ⟨h, hh⟩ := constant_dim 𝒰 C 𝔭
  have hpos : 1 ≤ h := by
    by_contra h0
    have h0 : h = 0 := by omega
    obtain ⟨N, h1, h2⟩ := (hh.and (hne j₁)).exists
    rw [h0] at h1
    exact h2 (mk_eq_zero_of_ringKrullDim_eq_zero (𝔭 N) (by exact_mod_cast h1) _ (hf j₁ N))
  have hex : ∀ N, ∃ H : HSField Kb (LL (C N) M (𝔭 N)) h,
      ringKrullDim (SS (C N) M (𝔭 N)) = h →
      (∀ c : C N, H (algebraMap (C N) (LL (C N) M (𝔭 N)) c) =
        algebraMap (LL (C N) M (𝔭 N)) _ (algebraMap (C N) (LL (C N) M (𝔭 N)) c)) ∧
      (∀ y : LL (C N) M (𝔭 N), (∀ k, H.delta k y = 0) ↔ ∃ g : LL (C N) M (𝔭 N), y = g ^ p) := by
    intro N
    by_cases hN : ringKrullDim (SS (C N) M (𝔭 N)) = h
    · obtain ⟨H, h1, -, h3, -⟩ := HSformal_proof (Fq := Fq) (Kb := Kb) (𝔭 N) hN hpos
      exact ⟨H, fun _ => ⟨h1, h3⟩⟩
    · exact ⟨HSStructure.trivial Kb _ _, fun h => absurd h hN⟩
  choose D hD using hex
  let u : J → ∀ N, LL (C N) M (𝔭 N) := fun j N =>
    algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N) (f j N))
  have hgood : ∀ᶠ N in (𝒰 : Filter ι), ∀ j, Ideal.Quotient.mk (𝔭 N) (f j N) ≠ 0 :=
    Filter.eventually_all.2 hne
  have hexE : ∀ N, ∃ e : ℕ, ((∀ j, Ideal.Quotient.mk (𝔭 N) (f j N) ≠ 0) →
      ∃ j, ∀ g', u j N ≠ g' ^ (p ^ (e + 1))) ∧ ∀ j, ∃ g', u j N = g' ^ (p ^ e) := by
    intro N
    by_cases hN : ∀ j, Ideal.Quotient.mk (𝔭 N) (f j N) ≠ 0
    · have hP : ∃ e : ℕ, ∃ j, ∀ g', u j N ≠ g' ^ (p ^ (e + 1)) := by
        obtain ⟨e₁, he₁⟩ := HSformal_frob_a (Fq := Fq) (Kb := Kb) (𝔭 N) (f j₁ N) (hf j₁ N)
          (hN j₁)
        have he₁0 : e₁ ≠ 0 := by
          rintro rfl
          exact he₁ (u j₁ N) (by simp [u])
        refine ⟨e₁ - 1, j₁, fun g' => ?_⟩
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 he₁0)]
        exact he₁ g'
      refine ⟨Nat.find hP, fun _ => Nat.find_spec hP, fun j => ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find hP) with h0 | h0
      · exact ⟨u j N, by rw [h0]; simp⟩
      · have hmin := Nat.find_min hP (Nat.sub_lt h0 Nat.one_pos)
        push_neg at hmin
        obtain ⟨g', hg'⟩ := hmin j
        rw [Nat.sub_add_cancel h0] at hg'
        exact ⟨g', hg'⟩
    · exact ⟨0, fun h => absurd h hN, fun j => ⟨u j N, by simp⟩⟩
  choose e he using hexE
  choose g hg using fun N j => (he N).2 j
  let c' : Fin G.cd.ℓ → ℕ → ι → Kb := fun l k N =>
    (iterateFrobeniusEquiv Kb p (e N)).symm ((G.cd.ψ l).expCoeff k)
  have hc' : ∀ l k N, c' l k N ^ (p ^ e N) = (G.cd.ψ l).expCoeff k := fun l k N => by
    show iterateFrobeniusEquiv Kb p (e N) (c' l k N) = _
    exact RingEquiv.apply_symm_apply _ _
  have hexE2 : ∀ j N, ∃ E' : LL (C N) M (𝔭 N),
      algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
        (DenisAxSchanuel.addSubst (Fintype.card Fq)
          (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam j)).expCoeff k)) (f j N))) =
        E' ^ (p ^ e N) ∧
      D N E' = algebraMap (LL (C N) M (𝔭 N)) _ E' +
        DenisAxSchanuel.addSubst (Fintype.card Fq)
          (fun k => algebraMap Kb (LL (C N) M (𝔭 N)) (c' (lam j) k N))
          (D N (g N j) - algebraMap (LL (C N) M (𝔭 N)) _ (g N j)) := fun j N =>
    hfrob (𝔭 N) (D N) (fun k => (G.cd.ψ (lam j)).expCoeff k) (fun k => c' (lam j) k N) (e N)
      (fun k => hc' (lam j) k N) (f j N) (hf j N) (g N j) (hg N j)
  choose E hE using hexE2
  have hj0 : ∀ᶠ N in (𝒰 : Filter ι), ∃ j, ∀ g', u j N ≠ g' ^ (p ^ (e N + 1)) := by
    filter_upwards [hgood] with N hN
    exact (he N).1 hN
  obtain ⟨j0, hj0⟩ := Ultrafilter.exists_eventually_of_finite 𝒰 hj0
  have hk0 : ∀ᶠ N in (𝒰 : Filter ι), ∃ k, (D N).delta k (g N j0) ≠ 0 := by
    filter_upwards [hh, hj0] with N hN hjN
    by_contra hall
    push_neg at hall
    obtain ⟨y, hy⟩ := ((hD N hN).2 (g N j0)).1 hall
    refine hjN y ?_
    rw [hg N j0, hy, ← pow_mul, pow_succ', mul_comm]
  obtain ⟨k0, hk0⟩ := Ultrafilter.exists_eventually_of_finite 𝒰 hk0
  refine ⟨h, D, e, j0, k0, c', fun j N => g N j, E, hc', ?_⟩
  filter_upwards [hh, hk0] with N hN hkN
  refine ⟨(hD N hN).1, fun j => hg N j, fun j => ?_, fun j => ?_, hkN⟩
  · rw [hQ]; exact (hE j N).1
  · unfold HSStructure.IsExpPair
    rw [hQ]
    exact (hE j N).2

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Induction step of `prop:multiscale`** (route in the module docstring). -/
theorem multiscale_step (hHSAS : HSASProp.{u} Fq Kb) (hfrob : HSformalFrobBProp.{u} Fq Kb)
    (J : Type) [Fintype J]
    (IH : ∀ (J' : Type) [Fintype J'], Fintype.card J' < Fintype.card J →
      MultiscaleConcl G 𝒰 C 𝔭 J') :
    MultiscaleConcl G 𝒰 C 𝔭 J := by
  classical
  intro lam f hf hind
  set p := ringChar Fq with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP Kb p := ProdModule.charP_ringChar (Fq := Fq) Kb Kb
  haveI : ∀ N, CharP (LL (C N) M (𝔭 N)) p := fun N => ProdModule.charP_ringChar (Fq := Fq) Kb _
  haveI : ∀ N, CharP (C N) p := fun N => ProdModule.charP_ringChar (Fq := Fq) Kb _
  -- the empty case
  by_cases hJ : IsEmpty J
  · refine ⟨∅, by simp [Fintype.card_eq_zero], algebraicIndependent_empty_type⟩
  obtain ⟨j₁⟩ := not_isEmpty_iff.1 hJ
  -- honest independence gives nonzero arguments
  have hne : ∀ j, ∀ᶠ N in (𝒰 : Filter ι), Ideal.Quotient.mk (𝔭 N) (f j N) ≠ 0 := by
    intro j
    refine Ultrafilter.eventually_not.2 fun h0 => ?_
    have h1 := hind (lam j) (Pi.single ⟨j, rfl⟩ 1) (by
      filter_upwards [h0] with N hN
      rw [Finset.sum_eq_single ⟨j, rfl⟩]
      · simp [hN]
      · intro b _ hb; simp [Pi.single_apply, hb]
      · simp)
    have h2 := congrFun h1 ⟨j, rfl⟩
    simp at h2
  obtain ⟨h, D, e, j0, k0, c', g, E, hc', hev⟩ := scale_choice G 𝒰 C 𝔭 hfrob j₁ lam f hf hne
  -- the twisted ultraproduct `K'` with the structure `D'*`
  let LLN : ι → Type u := fun N => LL (C N) M (𝔭 N)
  let KT : ι → Type u := fun N => Twist p (LLN N) (e N)
  let DT : ∀ N, HSStructure Kb (KT N) (Fin h) := fun N => Twist.hs (D N)
  let Dst : HSField Kb (Ultraproduct 𝒰 KT) h := Ultraproduct.hsStructure 𝒰 DT
  let gt : J → Ultraproduct 𝒰 KT := fun j => Ultraproduct.mk 𝒰 KT (g j)
  let Et : J → Ultraproduct 𝒰 KT := fun j => Ultraproduct.mk 𝒰 KT (E j)
  have hexpT : ∀ j, Dst.IsExpPair (G.cd.ψ (lam j)).Q0
      (fun k => algebraMap Kb (Ultraproduct 𝒰 KT) ((G.cd.ψ (lam j)).expCoeff k)) (gt j) (Et j) :=
    fun j => Ultraproduct.isExpPair_mk DT _ _ (g j) (E j) (by
      filter_upwards [hev] with N hN
      exact Twist.isExpPair_hs (D N) (fun k => hc' (lam j) k N) (hN.2.2.2.1 j))
  have hdelta : Dst.delta k0 (gt j0) ≠ 0 := by
    intro h0
    have h1 := (Ultraproduct.delta_hsStructure_mk (U := 𝒰) DT k0 (g j0)).symm.trans h0
    rw [Ultraproduct.mk_eq_zero_iff] at h1
    obtain ⟨N, hN, h2⟩ := (hev.and h1).exists
    exact hN.2.2.2.2 h2
  have hjac : 1 ≤ Dst.jacRank gt := by
    have := Ultraproduct.le_jacRank_mk DT g (fun _ : Fin 1 => j0) (fun _ => k0) (by
      filter_upwards [hev] with N hN
      simp only [HSStructure.jacMinor, Matrix.det_unique, Matrix.of_apply]
      exact hN.2.2.2.2)
    simpa using this
  obtain ⟨t, htcard, htind⟩ := HSAS_reps hHSAS G Dst lam gt Et hexpT
  -- the relations modulo `F'`
  set r : Fin G.cd.ℓ → ℕ := fun l => Module.finrank (G.E l) (relModConst G Dst lam gt l) with hr
  have hrlt : ∑ l, r l < Fintype.card J := by
    have hcardJ : ∑ l, Fintype.card {j : J // lam j = l} = Fintype.card J := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv lam)
    rw [← hcardJ]
    have hle : ∀ l, r l ≤ Fintype.card {j : J // lam j = l} := fun l => by
      have := Submodule.finrank_le (relModConst G Dst lam gt l)
      rwa [Module.finrank_fintype_fun_eq_card] at this
    refine Finset.sum_lt_sum (fun l _ => hle l) ⟨lam j0, Finset.mem_univ _, ?_⟩
    have hnt : relModConst G Dst lam gt (lam j0) < ⊤ := by
      refine lt_top_iff_ne_top.2 fun htop => ?_
      have hmem : (Pi.single ⟨j0, rfl⟩ 1 : {j : J // lam j = lam j0} → G.E (lam j0)) ∈
          relModConst G Dst lam gt (lam j0) := htop ▸ Submodule.mem_top
      change ∑ j, algebraMap Kb _ ((Pi.single ⟨j0, rfl⟩ 1 :
        {j : J // lam j = lam j0} → G.E (lam j0)) j : Kb) * gt j.1 ∈ Dst.constField at hmem
      rw [Finset.sum_eq_single ⟨j0, rfl⟩ (fun b _ hb => by simp [Pi.single_apply, hb])
        (by simp)] at hmem
      simp only [Pi.single_eq_same, IntermediateField.coe_one, map_one, one_mul] at hmem
      exact hdelta (HSStructure.delta_eq_zero_of_mem_constField _ hmem k0)
    have := Submodule.finrank_lt hnt.ne
    rwa [Module.finrank_fintype_fun_eq_card] at this
  let bl : ∀ l, Module.Basis (Fin (r l)) (G.E l) (relModConst G Dst lam gt l) :=
    fun l => Module.finBasis (G.E l) _
  let J' : Type := Σ l : Fin G.cd.ℓ, Fin (r l)
  have hJ' : Fintype.card J' = ∑ l, r l := by simp [J']
  let lam' : J' → Fin G.cd.ℓ := fun q => q.1
  let bq : ∀ q : J', {j : J // lam j = q.1} → G.E q.1 := fun q => (bl q.1 q.2 : _)
  let f' : J' → ∀ N, MvPowerSeries (Fin M) (C N) := fun q N =>
    ∑ j, algebraMap Kb (MvPowerSeries (Fin M) (C N)) (bq q j : Kb) * f j.1 N
  have hf' : ∀ q N, MvPowerSeries.constantCoeff (f' q N) = 0 := by
    intro q N
    simp [f', map_sum, hf]
  have hind' : ∀ l : Fin G.cd.ℓ, ∀ c : {q : J' // lam' q = l} → G.E l,
      (∀ᶠ N in (𝒰 : Filter ι), ∑ q, algebraMap Kb (SS (C N) M (𝔭 N)) (c q : Kb) *
        Ideal.Quotient.mk (𝔭 N) (f' q.1 N) = 0) → c = 0 := by
    intro l c hc
    let el : Fin (r l) → {q : J' // lam' q = l} := fun k => ⟨⟨l, k⟩, rfl⟩
    have hel : Function.Bijective el := by
      refine ⟨fun k k' hk => ?_, ?_⟩
      · have h1 := congrArg Subtype.val hk
        exact eq_of_heq (Sigma.mk.inj h1).2
      · rintro ⟨⟨l', k⟩, hl'⟩
        cases hl'
        exact ⟨k, rfl⟩
    let cc : Fin (r l) → G.E l := fun k => c (el k)
    let d : {j : J // lam j = l} → G.E l :=
      ∑ k, cc k • (bl l k).1
    have hd : d = 0 := hind l d (by
      filter_upwards [hc] with N hN
      rw [← hN, ← (Equiv.ofBijective el hel).sum_comp]
      simp only [Equiv.ofBijective_apply, el, f', bq, lam', d, cc, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum, IntermediateField.coe_mul,
        map_sum, map_mul, Ideal.Quotient.mk_algebraMap, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm)
    have hcc : cc = 0 := by
      have hli := (bl l).linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      funext k
      refine hli cc (Subtype.ext ?_) k
      rw [Submodule.coe_sum]
      simpa [d] using hd
    funext q
    obtain ⟨k, rfl⟩ := hel.2 q
    exact congrFun hcc k
  obtain ⟨t', ht'card, ht'ind⟩ := IH J' (hJ' ▸ hrlt) lam' f' hf' hind'
  -- transport to `K*` and the tower lemma
  let Φ := twistFrob p 𝒰 LLN e
  let Cs : Subfield (Ultraproduct 𝒰 LLN) :=
    (ultraMap 𝒰 (fun N => algebraMap (C N) (LLN N))).fieldRange
  let F'' : Subfield (Ultraproduct 𝒰 LLN) := Dst.constField.map Φ
  let v : J ⊕ J → Ultraproduct 𝒰 LLN := fun x => Ultraproduct.mk 𝒰 LLN (fun N =>
    algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
      (Sum.elim (fun j => f j N)
        (fun j => DenisAxSchanuel.addSubst (G.cd.ψ (lam j)).Q0
          (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam j)).expCoeff k)) (f j N)) x)))
  let a : t' → Ultraproduct 𝒰 LLN := fun q => Ultraproduct.mk 𝒰 LLN (fun N =>
    algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
      (Sum.elim (fun j => f' j N)
        (fun j => DenisAxSchanuel.addSubst (G.cd.ψ (lam' j)).Q0
          (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam' j)).expCoeff k)) (f' j N)) q.1)))
  have hΦv : ∀ x : J ⊕ J, Φ (Sum.elim gt Et x) = v x := by
    rintro (j | j)
    · refine (twistFrob_mk p 𝒰 LLN e (g j)).trans (Ultraproduct.mk_eq_mk_iff.2 ?_)
      filter_upwards [hev] with N hN
      exact (hN.2.1 j).symm
    · refine (twistFrob_mk p 𝒰 LLN e (E j)).trans (Ultraproduct.mk_eq_mk_iff.2 ?_)
      filter_upwards [hev] with N hN
      exact (hN.2.2.1 j).symm
  have hCF : Cs ≤ F'' := by
    rintro x ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := Ultraproduct.mk_surjective y
    rw [ultraMap_mk]
    refine Subfield.mem_map.2 ⟨Ultraproduct.mk 𝒰 KT (fun N => algebraMap (C N) (LLN N)
      ((iterateFrobeniusEquiv (C N) p (e N)).symm (c N))), ?_, ?_⟩
    · refine Ultraproduct.mk_mem_constField DT ?_
      filter_upwards [hev] with N hN
      exact hN.1 _
    · refine (twistFrob_mk p 𝒰 LLN e _).trans ?_
      congr 1
      funext N
      rw [← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  have hkappa : ∀ q0 : J', Ultraproduct.mk 𝒰 LLN (fun N =>
      algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N) (f' q0 N))) =
      ∑ j, algebraMap Kb (Ultraproduct 𝒰 LLN) (bq q0 j : Kb) * v (Sum.inl j.1) := by
    intro q0
    simp only [f', algebraMap_mk_linComb, v, Sum.elim_inl, Ultraproduct.algebraMap_eq,
      ← map_mul, ← map_sum]
    congr 1
    funext N
    simp only [Finset.sum_apply, Pi.mul_apply]
    rfl
  have hk : ∀ c : Kb, algebraMap Kb (Ultraproduct 𝒰 LLN) c ∈ Cs := fun c =>
    ⟨algebraMap Kb (Ultraproduct 𝒰 C) c, by
      rw [Ultraproduct.algebraMap_eq, ultraMap_mk, Ultraproduct.algebraMap_eq]
      congr 1
      funext N
      exact (IsScalarTower.algebraMap_apply Kb (C N) (LLN N) c).symm⟩
  have hQ : ∀ l, (G.cd.ψ l).Q0 = Fintype.card Fq := fun l => by
    rw [DenisAxSchanuel.DrinfeldData.Q0, G.cd.ψ_s l, pow_one]
  have haF : ∀ q, a q ∈ F'' := by
    rintro ⟨q0 | q0, hq⟩
    · refine Subfield.mem_map.2 ⟨_, (bl q0.1 q0.2).2, ?_⟩
      show twistFrob p 𝒰 LLN e
        (∑ j, algebraMap Kb (Ultraproduct 𝒰 KT) (bq q0 j : Kb) * gt j.1) = _
      have hΦalg : ∀ c : Kb, twistFrob p 𝒰 LLN e (algebraMap Kb (Ultraproduct 𝒰 KT) c) =
          algebraMap Kb (Ultraproduct 𝒰 LLN) c := fun c => twistFrob_algebraMap p 𝒰 LLN e c
      rw [map_sum]
      simp only [map_mul, hΦalg]
      simp only [show ∀ j, twistFrob p 𝒰 LLN e (gt j) = v (Sum.inl j) from
        fun j => hΦv (Sum.inl j)]
      exact (hkappa q0).symm
    · set l := q0.1 with hl
      let b' : {j : J // lam j = l} → ι → Kb := fun j N =>
        (iterateFrobeniusEquiv Kb p (e N)).symm (bq q0 j : Kb)
      let g' : ∀ N, LLN N := fun N => ∑ j, algebraMap Kb (LLN N) (b' j N) * g j.1 N
      have hg' : ∀ᶠ N in (𝒰 : Filter ι), algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))
          (Ideal.Quotient.mk (𝔭 N) (f' q0 N)) = g' N ^ (p ^ e N) := by
        filter_upwards [hev] with N hN
        have hb : ∀ j, b' j N ^ p ^ e N = (bq q0 j : Kb) := fun j => by
          show iterateFrobeniusEquiv Kb p (e N) (b' j N) = _
          exact RingEquiv.apply_symm_apply _ _
        simp only [f', algebraMap_mk_linComb, g', sum_pow_char_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hN.2.1 j.1, mul_pow, ← map_pow, hb]
      have hex : ∀ N, ∃ E' : LLN N, (algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))
          (Ideal.Quotient.mk (𝔭 N) (f' q0 N)) = g' N ^ (p ^ e N)) →
          algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
            (DenisAxSchanuel.addSubst (Fintype.card Fq)
              (fun k => algebraMap Kb (C N) ((G.cd.ψ l).expCoeff k)) (f' q0 N))) =
              E' ^ (p ^ e N) ∧
          D N E' = algebraMap (LL (C N) M (𝔭 N)) _ E' +
            DenisAxSchanuel.addSubst (Fintype.card Fq)
              (fun k => algebraMap Kb (LL (C N) M (𝔭 N)) (c' l k N))
              (D N (g' N) - algebraMap (LL (C N) M (𝔭 N)) _ (g' N)) := by
        intro N
        by_cases hN : algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))
            (Ideal.Quotient.mk (𝔭 N) (f' q0 N)) = g' N ^ (p ^ e N)
        · obtain ⟨E', h1, h2⟩ := hfrob (𝔭 N) (D N) (fun k => (G.cd.ψ l).expCoeff k)
            (fun k => c' l k N) (e N) (fun k => hc' l k N) (f' q0 N) (hf' q0 N) (g' N) hN
          exact ⟨E', fun _ => ⟨h1, h2⟩⟩
        · exact ⟨0, fun h => absurd h hN⟩
      choose E' hE' using hex
      have hgt' : Ultraproduct.mk 𝒰 KT g' =
          ∑ j, algebraMap Kb (Ultraproduct 𝒰 KT) (bq q0 j : Kb) * gt j.1 := by
        have hfun : (show ∀ N, KT N from g') = ∑ j, (fun N => algebraMap Kb (KT N) (bq q0 j : Kb)) *
            (show ∀ N, KT N from g j.1) := by
          funext N
          simp only [Finset.sum_apply, Pi.mul_apply]
          rfl
        rw [hfun, map_sum]
        simp only [map_mul]
        rfl
      have hgt'mem : Ultraproduct.mk 𝒰 KT g' ∈ Dst.constField := by
        rw [hgt']
        exact (bl q0.1 q0.2).2
      have hexp' : Dst.IsExpPair (G.cd.ψ l).Q0
          (fun k => algebraMap Kb (Ultraproduct 𝒰 KT) ((G.cd.ψ l).expCoeff k))
          (Ultraproduct.mk 𝒰 KT g') (Ultraproduct.mk 𝒰 KT E') :=
        Ultraproduct.isExpPair_mk DT _ _ g' E' (by
          filter_upwards [hg'] with N hN
          refine Twist.isExpPair_hs (D N) (fun k => hc' l k N) ?_
          unfold HSStructure.IsExpPair
          rw [hQ l]
          exact (hE' N hN).2)
      have hEmem := Dst.mem_constField_of_isExpPair (by rw [hQ l]; exact Fintype.card_pos) _
        hgt'mem hexp'
      refine Subfield.mem_map.2 ⟨_, hEmem, ?_⟩
      refine (twistFrob_mk p 𝒰 LLN e E').trans (Ultraproduct.mk_eq_mk_iff.2 ?_)
      filter_upwards [hg'] with N hN
      show _ = algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
        (DenisAxSchanuel.addSubst (G.cd.ψ l).Q0
          (fun k => algebraMap Kb (C N) ((G.cd.ψ l).expCoeff k)) (f' q0 N)))
      rw [hQ l]
      exact ((hE' N hN).1).symm
  have haI : ∀ q, IsAlgebraic (Algebra.adjoin Cs (Set.range v)) (a q) := by
    rintro ⟨q0 | q0, hq⟩
    · refine isAlgebraic_of_monic_aeval Cs hk v (fun j : {j : J // lam j = q0.1} => Sum.inl j.1)
        (Polynomial.X - Polynomial.C (∑ j, MvPolynomial.C (bq q0 j : Kb) * MvPolynomial.X j))
        (Polynomial.monic_X_sub_C _) _ ?_
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]
      refine (hkappa q0).trans ?_
      simp [map_sum, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    · obtain ⟨P, hP, hrel⟩ := exp_linComb_integral G q0.1 (bq q0)
      refine isAlgebraic_of_monic_aeval Cs hk v (fun j : {j : J // lam j = q0.1} => Sum.inr j.1)
        P hP _ ?_
      have hvw : (fun j : {j : J // lam j = q0.1} => v (Sum.inr j.1)) = fun j =>
          Ultraproduct.mk 𝒰 LLN (fun N => algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))
            (Ideal.Quotient.mk (𝔭 N) (DenisAxSchanuel.addSubst (G.cd.ψ q0.1).Q0
              (fun k => algebraMap Kb (C N) ((G.cd.ψ q0.1).expCoeff k)) (f j.1 N)))) := by
        funext j
        obtain ⟨j, hj⟩ := j
        simp only [v, Sum.elim_inr]
        rw [hj]
      rw [hvw]
      refine Ultraproduct.eval₂_aeval_mk_eq_zero 𝒰 P _ _ (Filter.Eventually.of_forall fun N => ?_)
      let Ψ : MvPowerSeries (Fin M) (C N) →ₐ[Kb] LL (C N) M (𝔭 N) :=
        (IsScalarTower.toAlgHom Kb (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N))).comp
          (Ideal.Quotient.mkₐ Kb (𝔭 N))
      have h1 := congrArg Ψ (hrel (C N) (fun j => f j.1 N) (fun j => hf _ _))
      rw [AlgHom.map_eval₂_aeval, map_zero] at h1
      exact h1
  have htind'' : AlgebraicIndependent F'' (fun x : t => v x) := by
    have := algebraicIndependent_map_subfield Φ Dst.constField htind
    simp only [hΦv] at this
    exact this
  obtain ⟨t'', ht''card, ht''ind⟩ :=
    exists_algebraicIndependent_of_tower Cs F'' hCF v a ht'ind haF haI t htind''
  have hcard : Fintype.card J ≤ t''.card := by
    have htc : Dst.jacRank gt + Fintype.card J ≤ t.card + ∑ l, r l := htcard
    have h1 := ht''card
    rw [Fintype.card_coe, ht'card, hJ'] at h1
    omega
  exact exists_algebraicIndependent_card_eq v t'' ht''ind hcard

/-- **`prop:multiscale`** for all finite index types, by strong induction on the cardinality. -/
theorem multiscaleConcl_all (hHSAS : HSASProp.{u} Fq Kb) (hfrob : HSformalFrobBProp.{u} Fq Kb)
    (n : ℕ) : ∀ (J : Type) [Fintype J], Fintype.card J = n → MultiscaleConcl G 𝒰 C 𝔭 J := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro J _ hJ
    exact multiscale_step G 𝒰 C 𝔭 hHSAS hfrob J (fun J' _ hJ' => IH _ (hJ ▸ hJ') J' rfl)

end Multiscale

/-- **`prop:multiscale`**: the frozen statement `WeakZilberPink.multiscale` without `hP hT`, from
the frozen `HSAS` and `HSformal_frob`(b). -/
theorem multiscale_of (hHSAS : HSASProp.{u} Fq Kb) (hfrob : HSformalFrobBProp.{u} Fq Kb)
    (G : ProdModule Fq Kb)
    {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)] {M : ℕ}
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin M) (C N))) [∀ N, (𝔭 N).IsPrime]
    {s : ℕ} (lam : Fin s → Fin G.cd.ℓ) (f : Fin s → ∀ N, MvPowerSeries (Fin M) (C N))
    (hf : ∀ j N, MvPowerSeries.constantCoeff (f j N) = 0)
    (hind : ∀ l : Fin G.cd.ℓ, ∀ c : {j : Fin s // lam j = l} → G.E l,
      (∀ᶠ N in (𝒰 : Filter ι), ∑ j, algebraMap Kb (SS (C N) M (𝔭 N)) (c j : Kb) *
        Ideal.Quotient.mk (𝔭 N) (f j.1 N) = 0) → c = 0) :
    ∃ t : Finset (Fin s ⊕ Fin s), t.card = s ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) M (𝔭 N)))).fieldRange
        (fun j : t => Ultraproduct.mk 𝒰 (fun N => LL (C N) M (𝔭 N)) (fun N =>
          algebraMap (SS (C N) M (𝔭 N)) (LL (C N) M (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
            (Sum.elim (fun j => f j N)
              (fun j => DenisAxSchanuel.addSubst (G.cd.ψ (lam j)).Q0
                (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam j)).expCoeff k)) (f j N)) j.1)))) :=
  multiscaleConcl_all G 𝒰 C 𝔭 hHSAS hfrob s (Fin s) (Fintype.card_fin s) lam f hf hind |>.imp
    fun t ht => ⟨ht.1.trans (Fintype.card_fin s), ht.2⟩

/-! ### `thm:ultraAS` -/

/-- **Data of `lem:ultra`(a).** A rank `h' ≥ h`, structures `D_N` (those of `lem:HSformal` for
`U`-almost all `N`, `C_N`-linear) and a fixed `h' × h'` minor of the Jacobian matrix of `x_N`
that is nonzero for `U`-almost all `N`. Route: `exists_ringKrullDim_SS_eq` and
`Ultrafilter.exists_eventually_of_finite` for the constant dimension `h'`, `HSformal_proof`
(`HSStructure.trivial` if `h' = 0` or off the good set), `HSStructure.exists_jacMinor_ne_zero`,
and again `exists_eventually_of_finite` for the rows. -/
theorem ultra_choice (G : ProdModule Fq Kb) {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u)
    [∀ N, Field (C N)] [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)]
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) [∀ N, (𝔭 N).IsPrime] (h : ℕ)
    (hh : ∀ᶠ N in (𝒰 : Filter ι), (h : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N))) :
    ∃ (h' : ℕ) (D : ∀ N, HSField Kb (LL (C N) G.n (𝔭 N)) h') (r : Fin h' → Fin G.n), h ≤ h' ∧
      ∀ᶠ N in (𝒰 : Filter ι),
        (∀ c : C N, D N (algebraMap (C N) (LL (C N) G.n (𝔭 N)) c) =
          algebraMap (LL (C N) G.n (𝔭 N)) _ (algebraMap (C N) (LL (C N) G.n (𝔭 N)) c)) ∧
        (D N).jacMinor (fun i => algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N))
          (G.xS (C N) (𝔭 N) i)) r id ≠ 0 := by
  classical
  obtain ⟨h', hh'⟩ := constant_dim 𝒰 C 𝔭
  have hle : h ≤ h' := by
    obtain ⟨N, h1, h2⟩ := (hh.and hh').exists
    rw [h2] at h1
    exact_mod_cast h1
  refine ⟨h', ?_⟩
  rcases Nat.eq_zero_or_pos h' with h0 | hpos
  · subst h0
    refine ⟨fun _ => HSStructure.trivial Kb _ _, fun i => i.elim0, hle,
      Filter.Eventually.of_forall fun N => ⟨fun c => rfl, ?_⟩⟩
    simp [HSStructure.jacMinor]
  · have hex : ∀ N, ∃ H : HSField Kb (LL (C N) G.n (𝔭 N)) h',
        ringKrullDim (SS (C N) G.n (𝔭 N)) = h' →
        (∀ c : C N, H (algebraMap (C N) (LL (C N) G.n (𝔭 N)) c) =
          algebraMap (LL (C N) G.n (𝔭 N)) _ (algebraMap (C N) (LL (C N) G.n (𝔭 N)) c)) ∧
        H.jacRank (fun i => algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N))
          (G.xS (C N) (𝔭 N) i)) = h' := by
      intro N
      by_cases hN : ringKrullDim (SS (C N) G.n (𝔭 N)) = h'
      · obtain ⟨H, h1, h2, -⟩ := HSformal_proof (Fq := Fq) (Kb := Kb) (𝔭 N) hN hpos
        exact ⟨H, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨HSStructure.trivial Kb _ _, fun h => absurd h hN⟩
    choose D hD using hex
    have hr : ∀ᶠ N in (𝒰 : Filter ι), ∃ r : Fin h' → Fin G.n,
        (D N).jacMinor (fun i => algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N))
          (G.xS (C N) (𝔭 N) i)) r id ≠ 0 := by
      filter_upwards [hh'] with N hN
      exact HSStructure.exists_jacMinor_ne_zero _ _ (hD N hN).2
    obtain ⟨r, hr⟩ := Ultrafilter.exists_eventually_of_finite 𝒰 hr
    refine ⟨D, r, hle, ?_⟩
    filter_upwards [hh', hr] with N hN hrN
    exact ⟨(hD N hN).1, hrN⟩

section UltraHelpers

variable (G : ProdModule Fq Kb)

/-- `ℓ_c ∘ ν` commutes with taking classes in an ultraproduct. -/
theorem form_nu_ultra {ι : Type*} (𝒰 : Ultrafilter ι) (K : ι → Type*) [∀ N, Field (K N)]
    [∀ N, Algebra Kb (K N)] (l : Fin G.cd.ℓ) (c : G.Idx l → G.E l) (y : Fin G.n → ∀ N, K N) :
    G.form (Ultraproduct 𝒰 K) l c (G.nu (fun i => Ultraproduct.mk 𝒰 K (y i))) =
      Ultraproduct.mk 𝒰 K (fun N => G.form (K N) l c (G.nu (fun i => y i N))) := by
  have h1 := FormalCriterion.map_form_nu G (Ultraproduct.mk 𝒰 K) (fun k => rfl) l c y
  rw [← h1]
  congr 1
  funext N
  exact FormalCriterion.map_form_nu G (Pi.evalRingHom K N) (fun k => rfl) l c y

/-- `ℓ_c ∘ ν` commutes with `S → Frac S`. -/
theorem form_nu_SL (C : Type*) [Field C] [Algebra Kb C] (𝔭 : Ideal (MvPowerSeries (Fin G.n) C))
    [𝔭.IsPrime] (l : Fin G.cd.ℓ) (c : G.Idx l → G.E l) :
    algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭) (G.form (SS C G.n 𝔭) l c (G.nu (G.xS C 𝔭))) =
      G.form (LL C G.n 𝔭) l c
        (G.nu (fun i => algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭) (G.xS C 𝔭 i))) :=
  FormalCriterion.map_form_nu G (algebraMap (SS C G.n 𝔭) (LL C G.n 𝔭))
    (fun k => (IsScalarTower.algebraMap_apply Kb (SS C G.n 𝔭) (LL C G.n 𝔭) k).symm) l c _

/-- `ℓ_c ∘ ν` commutes with `C⟦X⟧ → S`. -/
theorem form_nu_mk (C : Type*) [Field C] [Algebra Kb C] (𝔭 : Ideal (MvPowerSeries (Fin G.n) C))
    (l : Fin G.cd.ℓ) (c : G.Idx l → G.E l) :
    Ideal.Quotient.mk 𝔭 (G.form (MvPowerSeries (Fin G.n) C) l c (G.nu MvPowerSeries.X)) =
      G.form (SS C G.n 𝔭) l c (G.nu (G.xS C 𝔭)) :=
  FormalCriterion.map_form_nu G (Ideal.Quotient.mk 𝔭)
    (fun k => by rw [Ideal.Quotient.mk_algebraMap]) l c _

/-- `ℓ_c` is `E_l`-linear in `c`. -/
theorem form_sum_smul {A : Type*} [CommRing A] [Algebra Kb A] (l : Fin G.cd.ℓ) {κ : Type*}
    (s : Finset κ) (a : κ → G.E l) (b : κ → G.Idx l → G.E l) (v : Fin G.n → A) :
    G.form A l (∑ k ∈ s, a k • b k) v = ∑ k ∈ s, algebraMap Kb A (a k : Kb) * G.form A l (b k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ProdModule.form_zero]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ProdModule.form_add, ProdModule.form_smul, ih]

/-- `ℓ_c(ν(X))` has no constant term. -/
theorem constantCoeff_form_nu_X (C : Type*) [Field C] [Algebra Kb C] (l : Fin G.cd.ℓ)
    (c : G.Idx l → G.E l) :
    MvPowerSeries.constantCoeff (G.form (MvPowerSeries (Fin G.n) C) l c (G.nu MvPowerSeries.X)) =
      0 := by
  rw [ProdModule.form_apply]
  simp [map_sum, ProdModule.nu, FormalCriterion.m_ne_zero' G]

end UltraHelpers

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`thm:ultraAS`**: the frozen statement `WeakZilberPink.ultraAS` without `hP hT`, from the
frozen `HSAS` and `HSformal_frob`(b) (route in the module docstring). -/
theorem ultraAS_of (hHSAS : HSASProp.{u} Fq Kb) (hfrob : HSformalFrobBProp.{u} Fq Kb)
    (G : ProdModule Fq Kb)
    {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)]
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) [∀ N, (𝔭 N).IsPrime] (h : ℕ)
    (hh : ∀ᶠ N in (𝒰 : Filter ι), (h : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N))) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.honestRelSys 𝒰 C 𝔭).dim ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) G.n (𝔭 N)))).fieldRange
        (fun j : s => Ultraproduct.mk 𝒰 (fun N => LL (C N) G.n (𝔭 N))
          (fun N => G.graphL (C N) (𝔭 N) j.1)) := by
  classical
  obtain ⟨h', D, rmin, hle, hev⟩ := ultra_choice G 𝒰 C 𝔭 h hh
  let LLN : ι → Type u := fun N => LL (C N) G.n (𝔭 N)
  let Dst : HSField Kb (Ultraproduct 𝒰 LLN) h' := Ultraproduct.hsStructure 𝒰 D
  let xN : Fin G.n → ∀ N, LLN N := fun i N =>
    algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (G.xS (C N) (𝔭 N) i)
  let zN : Fin G.n → ∀ N, LLN N := fun i N =>
    algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (G.eS (C N) (𝔭 N) i)
  let xs : Fin G.n → Ultraproduct 𝒰 LLN := fun i => Ultraproduct.mk 𝒰 LLN (xN i)
  let zs : Fin G.n → Ultraproduct 𝒰 LLN := fun i => Ultraproduct.mk 𝒰 LLN (zN i)
  have hQφ : ∀ i, (G.φ i).Q0 = Fintype.card Fq := FormalCriterion.Q0_eq G
  have hQ : ∀ l, (G.cd.ψ l).Q0 = Fintype.card Fq := fun l => by
    rw [DenisAxSchanuel.DrinfeldData.Q0, G.cd.ψ_s l, pow_one]
  -- `(x*, e_G(x*))` is an exponential pair for `D*`
  have hexpN : ∀ N i, (D N).IsExpPair (G.φ i).Q0
      (fun k => algebraMap Kb (LLN N) ((G.φ i).expCoeff k)) (xN i N) (zN i N) := by
    intro N i
    obtain ⟨E', h1, h2⟩ := hfrob (𝔭 N) (D N) (fun k => (G.φ i).expCoeff k)
      (fun k => (G.φ i).expCoeff k) 0 (fun k => by simp) (MvPowerSeries.X i) (by simp)
      (xN i N) (by simp [xN, ProdModule.xS])
    have hE : E' = zN i N := by
      rw [pow_zero, pow_one] at h1
      rw [← h1]
      show _ = algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (G.eS (C N) (𝔭 N) i)
      rw [eS_eq_mk_expSubst, ProdModule.expSubst, hQφ]
      rfl
    unfold HSStructure.IsExpPair
    rw [hQφ, ← hE]
    exact h2
  have hexp : G.IsExpPair Dst xs zs := fun i =>
    Ultraproduct.isExpPair_mk D _ _ (xN i) (zN i) (Filter.Eventually.of_forall fun N => hexpN N i)
  have hjac : h' ≤ Dst.jacRank xs := by
    have := Ultraproduct.le_jacRank_mk D xN rmin id (by
      filter_upwards [hev] with N hN
      exact hN.2)
    simpa using this
  obtain ⟨s1, hs1card, hs1ind⟩ := hHSAS G Dst xs zs hexp
  set R1 := G.relSysModConst Dst xs with hR1
  set Rinf := G.honestRelSys 𝒰 C 𝔭 with hRinf
  have hKb : ∀ k : Kb, algebraMap Kb _ k ∈ Dst.constField := Dst.algebraMap_mem_constField
  have hform : ∀ l (c : G.Idx l → G.E l), G.form (Ultraproduct 𝒰 LLN) l c (G.nu xs) =
      Ultraproduct.mk 𝒰 LLN (fun N => algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N))
        (Ideal.Quotient.mk (𝔭 N) (G.form (MvPowerSeries (Fin G.n) (C N)) l c
          (G.nu MvPowerSeries.X)))) := by
    intro l c
    rw [form_nu_ultra G 𝒰 LLN l c xN]
    congr 1
    funext N
    rw [form_nu_mk, form_nu_SL]
  have hle1 : ∀ l, Rinf.R l ≤ R1.R l := by
    intro l c hc
    rw [mem_honestRelSys_iff] at hc
    rw [mem_relSysModConst_iff _ _ _ _ _ hKb, hform]
    have h0 : Ultraproduct.mk 𝒰 LLN (fun N => algebraMap (SS (C N) G.n (𝔭 N))
        (LL (C N) G.n (𝔭 N)) (Ideal.Quotient.mk (𝔭 N) (G.form (MvPowerSeries (Fin G.n) (C N)) l c
          (G.nu MvPowerSeries.X)))) = 0 := by
      rw [Ultraproduct.mk_eq_zero_iff]
      filter_upwards [hc] with N hN
      rw [form_nu_mk, hN, map_zero]
    rw [h0]
    exact zero_mem _
  -- a complement of `R_∞` in `R_1`, class by class
  let Qt : ∀ l, Submodule (G.E l) (R1.R l) := fun l => (Rinf.R l).comap (R1.R l).subtype
  let rr : Fin G.cd.ℓ → ℕ := fun l => Module.finrank (G.E l) (R1.R l ⧸ Qt l)
  let bQ : ∀ l, Module.Basis (Fin (rr l)) (G.E l) (R1.R l ⧸ Qt l) :=
    fun l => Module.finBasis (G.E l) _
  choose lift hlift using fun l k => Submodule.Quotient.mk_surjective (Qt l) (bQ l k)
  have hrr : ∀ l, rr l + Module.finrank (G.E l) (Rinf.R l) = Module.finrank (G.E l) (R1.R l) := by
    intro l
    have h1 := Submodule.finrank_quotient_add_finrank (Qt l)
    rw [(Submodule.comapSubtypeEquivOfLe (hle1 l)).finrank_eq] at h1
    exact h1
  let J' : Type := Σ l : Fin G.cd.ℓ, Fin (rr l)
  have hJ' : Fintype.card J' = ∑ l, rr l := by simp [J']
  let lam' : J' → Fin G.cd.ℓ := fun q => q.1
  let bq : ∀ q : J', G.Idx q.1 → G.E q.1 := fun q => ((lift q.1 q.2 : R1.R q.1) : _)
  let f' : J' → ∀ N, MvPowerSeries (Fin G.n) (C N) := fun q N =>
    G.form (MvPowerSeries (Fin G.n) (C N)) q.1 (bq q) (G.nu MvPowerSeries.X)
  have hf' : ∀ q N, MvPowerSeries.constantCoeff (f' q N) = 0 := fun q N =>
    constantCoeff_form_nu_X G (C N) q.1 (bq q)
  have hind' : ∀ l : Fin G.cd.ℓ, ∀ c : {q : J' // lam' q = l} → G.E l,
      (∀ᶠ N in (𝒰 : Filter ι), ∑ q, algebraMap Kb (SS (C N) G.n (𝔭 N)) (c q : Kb) *
        Ideal.Quotient.mk (𝔭 N) (f' q.1 N) = 0) → c = 0 := by
    intro l c hc
    let el : Fin (rr l) → {q : J' // lam' q = l} := fun k => ⟨⟨l, k⟩, rfl⟩
    have hel : Function.Bijective el := by
      refine ⟨fun k k' hk => ?_, ?_⟩
      · have h1 := congrArg Subtype.val hk
        exact eq_of_heq (Sigma.mk.inj h1).2
      · rintro ⟨⟨l', k⟩, hl'⟩
        cases hl'
        exact ⟨k, rfl⟩
    let cc : Fin (rr l) → G.E l := fun k => c (el k)
    let d : R1.R l := ∑ k, cc k • lift l k
    have hd : (d : G.Idx l → G.E l) ∈ Rinf.R l := by
      rw [mem_honestRelSys_iff]
      filter_upwards [hc] with N hN
      rw [← hN, ← (Equiv.ofBijective el hel).sum_comp]
      have hdd : (d : G.Idx l → G.E l) = ∑ k, cc k • ((lift l k : R1.R l) : G.Idx l → G.E l) := by
        simp [d]
      rw [hdd, form_sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Equiv.ofBijective_apply, el, f', bq, cc, lam']
      rw [form_nu_mk]
    have hd0 : Submodule.Quotient.mk (p := Qt l) d = 0 :=
      (Submodule.Quotient.mk_eq_zero (Qt l)).2 hd
    have hcc : cc = 0 := by
      have hli := (bQ l).linearIndependent
      rw [Fintype.linearIndependent_iff] at hli
      funext k
      refine hli cc ?_ k
      rw [← hd0]
      show _ = (Qt l).mkQ d
      simp only [d, map_sum, map_smul, Submodule.mkQ_apply, hlift]
    funext q
    obtain ⟨k, rfl⟩ := hel.2 q
    exact congrFun hcc k
  obtain ⟨t', ht'card, ht'ind⟩ :=
    multiscaleConcl_all G 𝒰 C 𝔭 hHSAS hfrob _ J' rfl lam' f' hf' hind'
  -- the tower
  let Cs : Subfield (Ultraproduct 𝒰 LLN) :=
    (ultraMap 𝒰 (fun N => algebraMap (C N) (LLN N))).fieldRange
  let F1 : Subfield (Ultraproduct 𝒰 LLN) := Dst.constField
  let v : Fin G.n ⊕ Fin G.n → Ultraproduct 𝒰 LLN := fun x =>
    Ultraproduct.mk 𝒰 LLN (fun N => G.graphL (C N) (𝔭 N) x)
  let a : t' → Ultraproduct 𝒰 LLN := fun q => Ultraproduct.mk 𝒰 LLN (fun N =>
    algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
      (Sum.elim (fun j => f' j N)
        (fun j => DenisAxSchanuel.addSubst (G.cd.ψ (lam' j)).Q0
          (fun k => algebraMap Kb (C N) ((G.cd.ψ (lam' j)).expCoeff k)) (f' j N)) q.1)))
  have hCF : Cs ≤ F1 := by
    rintro x ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := Ultraproduct.mk_surjective y
    rw [ultraMap_mk]
    refine Ultraproduct.mk_mem_constField D ?_
    filter_upwards [hev] with N hN
    exact hN.1 _
  have hk : ∀ c : Kb, algebraMap Kb (Ultraproduct 𝒰 LLN) c ∈ Cs := fun c =>
    ⟨algebraMap Kb (Ultraproduct 𝒰 C) c, by
      rw [Ultraproduct.algebraMap_eq, ultraMap_mk, Ultraproduct.algebraMap_eq]
      congr 1
      funext N
      exact (IsScalarTower.algebraMap_apply Kb (C N) (LLN N) c).symm⟩
  have hkappaF : ∀ q0 : J', Ultraproduct.mk 𝒰 LLN (fun N =>
      algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (Ideal.Quotient.mk (𝔭 N) (f' q0 N))) ∈
        F1 := by
    intro q0
    have h1 := (G.mem_relSysModConst_iff Dst xs q0.1 _ hKb).1 (lift q0.1 q0.2).2
    rw [hform] at h1
    exact h1
  have haF : ∀ q, a q ∈ F1 := by
    rintro ⟨q0 | q0, hq⟩
    · exact hkappaF q0
    · set l := q0.1 with hl
      have hexN : ∀ N, (D N).IsExpPair (G.cd.ψ l).Q0
          (fun k => algebraMap Kb (LLN N) ((G.cd.ψ l).expCoeff k))
          (algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (Ideal.Quotient.mk (𝔭 N) (f' q0 N)))
          (algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (Ideal.Quotient.mk (𝔭 N)
            (DenisAxSchanuel.addSubst (G.cd.ψ l).Q0
              (fun k => algebraMap Kb (C N) ((G.cd.ψ l).expCoeff k)) (f' q0 N)))) := by
        intro N
        obtain ⟨E', h1, h2⟩ := hfrob (𝔭 N) (D N) (fun k => (G.cd.ψ l).expCoeff k)
          (fun k => (G.cd.ψ l).expCoeff k) 0 (fun k => by simp) (f' q0 N) (hf' q0 N)
          _ (pow_one _).symm
        rw [pow_zero, pow_one] at h1
        unfold HSStructure.IsExpPair
        rw [hQ l, h1]
        exact h2
      exact Dst.mem_constField_of_isExpPair (by rw [hQ l]; exact Fintype.card_pos) _
        (hkappaF q0) (Ultraproduct.isExpPair_mk D _ _ _ _ (Filter.Eventually.of_forall hexN))
  have haI : ∀ q, IsAlgebraic (Algebra.adjoin Cs (Set.range v)) (a q) := by
    rintro ⟨q0 | q0, hq⟩
    · refine isAlgebraic_of_monic_aeval Cs hk v (fun i : Fin G.n => Sum.inl i)
        (Polynomial.X - Polynomial.C (∑ i : G.Idx q0.1,
          MvPolynomial.C ((bq q0 i : Kb) * G.β i.1) * MvPolynomial.X i.1 ^ G.m i.1))
        (Polynomial.monic_X_sub_C _) _ ?_
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero]
      show Ultraproduct.mk 𝒰 LLN (fun N =>
        algebraMap (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N)) (Ideal.Quotient.mk (𝔭 N) (f' q0 N))) = _
      rw [← hform, ProdModule.form_apply]
      simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ProdModule.nu]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc]
      rfl
    · obtain ⟨P, hP, hrel⟩ := eqN_integral G q0.1 (bq q0)
      refine isAlgebraic_of_monic_aeval Cs hk v (fun i : Fin G.n => Sum.inr i) P hP _ ?_
      refine Ultraproduct.eval₂_aeval_mk_eq_zero 𝒰 P _ _ (Filter.Eventually.of_forall fun N => ?_)
      let Ψ : MvPowerSeries (Fin G.n) (C N) →ₐ[Kb] LL (C N) G.n (𝔭 N) :=
        (IsScalarTower.toAlgHom Kb (SS (C N) G.n (𝔭 N)) (LL (C N) G.n (𝔭 N))).comp
          (Ideal.Quotient.mkₐ Kb (𝔭 N))
      have h1 := congrArg Ψ (hrel (C N))
      rw [AlgHom.map_eval₂_aeval, map_zero] at h1
      exact h1
  have htind : AlgebraicIndependent F1 (fun x : s1 => v x) := by
    have hv : (fun x : s1 => v x) = fun j : s1 => Sum.elim xs zs j.1 := by
      funext ⟨x, hx⟩
      rcases x with i | i <;> rfl
    rw [hv]
    exact hs1ind
  obtain ⟨t'', ht''card, ht''ind⟩ :=
    exists_algebraicIndependent_of_tower Cs F1 hCF v a ht'ind haF haI s1 htind
  have hdim1 := R1.dim_add_card
  have hdim2 := Rinf.dim_add_card
  have hsum : ∑ l, rr l + Rinf.card = R1.card := by
    simp only [RelSys.card, ← Finset.sum_add_distrib, hrr]
  have hcard : h + Rinf.dim ≤ t''.card := by
    have h1 := ht''card
    rw [Fintype.card_coe, ht'card, hJ', hs1card] at h1
    omega
  exact exists_algebraicIndependent_card_eq v t'' ht''ind hcard

/-! ### Wiring with the proved inputs -/

/-- Clause (b) of the frozen `HSformal_frob` holds (`HSformal_frob_proof`, `Infra/HSFrob.lean`). -/
theorem hsformalFrobBProp_holds : HSformalFrobBProp.{u} Fq Kb := by
  intro C _ _ _ n h 𝔭 _
  exact (HSformal_frob_proof (Fq := Fq) (Kb := Kb) (h := h) 𝔭).2

end

end WeakZilberPink

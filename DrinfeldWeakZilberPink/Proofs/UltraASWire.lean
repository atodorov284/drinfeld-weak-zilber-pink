module

public import DrinfeldWeakZilberPink.Proofs.UltraAS
public import DrinfeldWeakZilberPink.Proofs.HSAS

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option autoImplicit false
set_option warningAsError false

/-!
# Task A4 wiring: frozen `multiscale` and `ultraAS` from `HSAS_proof`

`multiscale_proof` and `ultraAS_proof` have literally the frozen statements of
`WeakZilberPink.multiscale` and `WeakZilberPink.ultraAS` (checked by
`example : type_of% @WeakZilberPink.multiscale := @multiscale_proof` and likewise for `ultraAS`
in a scratch file importing `StatementAux.lean`). Both are sorry-free with axioms `propext`,
`Classical.choice`, `Quot.sound` (opus-wz-a4b, 2026-12-24).
-/

universe u v

namespace WeakZilberPink

open DenisAxSchanuel ProdModule MvPowerSeries Filter

noncomputable section

variable {Fq : Type*} [Field Fq] [Fintype Fq]
variable {Kb : Type v} [Field Kb] [IsAlgClosed Kb] [Algebra (RatFunc Fq) Kb]
  [Algebra.IsAlgebraic (RatFunc Fq) Kb]

/-- The frozen `thm:HSAS` holds (`HSAS_proof`, `Proofs/HSAS.lean`). -/
theorem hsasProp_holds (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) : HSASProp.{u} Fq Kb := by
  intro G K _ _ h H x z hxz
  exact HSAS_proof hP hT G H x z hxz

/-- **`prop:multiscale`**, literally the frozen statement `WeakZilberPink.multiscale`. -/
theorem multiscale_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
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
  multiscale_of (hsasProp_holds hP hT) hsformalFrobBProp_holds G 𝒰 C 𝔭 lam f hf hind

/-- **`thm:ultraAS`**, literally the frozen statement `WeakZilberPink.ultraAS`. -/
theorem ultraAS_proof (hP : H_Pink.{u} Fq) (hT : H_Tate.{u} Fq) (G : ProdModule Fq Kb)
    {ι : Type u} (𝒰 : Ultrafilter ι) (C : ι → Type u) [∀ N, Field (C N)]
    [∀ N, IsAlgClosed (C N)] [∀ N, Algebra Kb (C N)]
    (𝔭 : ∀ N, Ideal (MvPowerSeries (Fin G.n) (C N))) [∀ N, (𝔭 N).IsPrime] (h : ℕ)
    (hh : ∀ᶠ N in (𝒰 : Filter ι), (h : WithBot ℕ∞) ≤ ringKrullDim (SS (C N) G.n (𝔭 N))) :
    ∃ s : Finset (Fin G.n ⊕ Fin G.n), s.card = h + (G.honestRelSys 𝒰 C 𝔭).dim ∧
      AlgebraicIndependent
        (ultraMap 𝒰 (fun N => algebraMap (C N) (LL (C N) G.n (𝔭 N)))).fieldRange
        (fun j : s => Ultraproduct.mk 𝒰 (fun N => LL (C N) G.n (𝔭 N))
          (fun N => G.graphL (C N) (𝔭 N) j.1)) :=
  ultraAS_of (hsasProp_holds hP hT) hsformalFrobBProp_holds G 𝒰 C 𝔭 h hh

end

end WeakZilberPink

module

public import DrinfeldWeakZilberPink.Unified.CarlitzAxSchanuel.Defs

@[expose] public section

-- Options of the development (the lab library uses these defaults).
set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option warningAsError false

/-!
# Carlitz Ax–Schanuel: frozen statements

Goal document: `goals/carlitz-ax-schanuel/README.md`, steps S0 (Chebotarev hypothesis H1) and
S0 (Theorem A). Theorem A itself is stated and proved in `Main.lean` (moved there on
2026-12-17 to break an import cycle; the statement text is unchanged). Theorem B (mixed ranks and coefficient hyperderivatives) is frozen in step S0b.
Do not change anything in this file without a review entry in that document.
-/

namespace CarlitzAxSchanuel

open Polynomial

variable (Fq : Type*) [Field Fq] [Fintype Fq]

/-- H1. **Chebotarev density theorem for `𝔽_q(θ)`**, in the lower-bound form the proof uses.

For every finite Galois extension `K/k` and every `σ ∈ Gal(K/k)` there are `c > 0` and `N₀`
with the following property. For every `N ≥ N₀` such that `σ` acts on the constants of `K`
(the elements with `y^{q^m} = y` for some `m ≥ 1`, i.e. those algebraic over `𝔽_q`) as `x ↦ x^{q^N}`, at least `c·q^N/N` monic irreducible
`π ∈ 𝔽_q[θ]` of degree `N` have a prime `P` of the integral closure `O_K` above `π` at which
`σ` is a Frobenius: `σ(y) ≡ y^{q^N} (mod P)` for all `y ∈ O_K`.

This is a theorem: Rosen, *Number Theory in Function Fields*, Thm 9.13B, or
Bary-Soroker–Gorodetsky–Karidi–Sawin, arXiv:1810.06201, §1.2 formula (5). It is carried as an
explicit hypothesis and is the only unproved input of Theorem A. -/
def FFChebotarev : Prop :=
  ∀ (K : Type) [Field K] [Algebra (RatFunc Fq) K] [FiniteDimensional (RatFunc Fq) K]
    [IsGalois (RatFunc Fq) K] [Algebra Fq[X] K] [IsScalarTower Fq[X] (RatFunc Fq) K]
    (σ : K ≃ₐ[RatFunc Fq] K),
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ y : K, (∃ m ≥ 1, y ^ (Fintype.card Fq ^ m) = y) → σ y = y ^ (Fintype.card Fq ^ N)) →
      c * (Fintype.card Fq : ℝ) ^ N / N ≤
        (({π : Fq[X] | π.Monic ∧ Irreducible π ∧ π.natDegree = N ∧
          ∃ P : Ideal (integralClosure Fq[X] K), P.IsPrime ∧
            P.comap (algebraMap Fq[X] (integralClosure Fq[X] K)) = Ideal.span {π} ∧
            ∀ y : integralClosure Fq[X] K, ∃ z : integralClosure Fq[X] K,
              (z : K) = σ (y : K) ∧ z - y ^ (Fintype.card Fq ^ N) ∈ P} : Set Fq[X]).ncard : ℝ)

end CarlitzAxSchanuel

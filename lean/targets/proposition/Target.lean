import Mathlib

open Matrix
open scoped ComplexOrder

/-- A POVM on `ℂ^d` with outcome set `ι`: positive semidefinite effects summing to `I`. -/
def IsPOVM {d ι : Type} [Fintype d] [DecidableEq d] [Fintype ι]
    (M : ι → Matrix d d ℂ) : Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- `⟨v| A |v⟩` (real part; real anyway for positive semidefinite `A`). -/
noncomputable def expect {d : Type} [Fintype d] (v : d → ℂ) (A : Matrix d d ℂ) : ℝ :=
  (star v ⬝ᵥ (A *ᵥ v)).re

/-- Success probability `∑_i η_i ⟨φ_i|M_i|φ_i⟩`. -/
noncomputable def succProb {m : ℕ} {d : Type} [Fintype d] (η : Fin m → ℝ)
    (φ : Fin m → d → ℂ) (M : Fin m → Matrix d d ℂ) : ℝ :=
  ∑ i, η i * expect (φ i) (M i)

/-- Optimal minimum-error success: the maximum over all POVMs. -/
noncomputable def optSucc {m : ℕ} {d : Type} [Fintype d] [DecidableEq d] (η : Fin m → ℝ)
    (φ : Fin m → d → ℂ) : ℝ :=
  sSup {s | ∃ M : Fin m → Matrix d d ℂ, IsPOVM M ∧ s = succProb η φ M}

/-- Lemma (Gram): labelled pure-state ensembles `φ` (in `ℂ^{d₁}`) and `ψ` (in `ℂ^{d₂}`)
with identical Gram matrices have the same attainable measurement probabilities, and the
same optimal minimum-error success for any fixed priors. -/
def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (d₁ d₂ : Type) [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (φ : Fin m → d₁ → ℂ) (ψ : Fin m → d₂ → ℂ),
    (∀ i, star (φ i) ⬝ᵥ φ i = 1) →
    (∀ i j, star (φ i) ⬝ᵥ φ j = star (ψ i) ⬝ᵥ ψ j) →
    (∀ r : ℕ, 0 < r → ∀ M : Fin r → Matrix d₁ d₁ ℂ, IsPOVM M →
      ∃ N : Fin r → Matrix d₂ d₂ ℂ, IsPOVM N ∧
        ∀ i o, expect (ψ i) (N o) = expect (φ i) (M o)) ∧
    (∀ η : Fin m → ℝ, (∀ i, 0 ≤ η i) → ∑ i, η i = 1 → optSucc η φ = optSucc η ψ)

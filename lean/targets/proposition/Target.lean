import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

/-- A complex density matrix of size `d`. -/
def kvDensityState (d : ℕ) :=
  {A : CStarMatrix (Fin d) (Fin d) ℂ // 0 ≤ A ∧ Matrix.trace A = 1}

def kvIsPure {d : ℕ} (ρ : kvDensityState d) : Prop :=
  ∃ v : Fin d → ℂ, ρ.1 = CStarMatrix.ofMatrix (Matrix.vecMulVec v (star v))

/-- The tensor power in the basis of `k`-tuples of indices. -/
noncomputable def kvTensorPow {d : ℕ} (k : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d ^ k)) (Fin (d ^ k)) ℂ :=
  fun i j => ∏ t : Fin k, A (finFunctionFinEquiv.symm i t) (finFunctionFinEquiv.symm j t)

noncomputable def kvPermOp (d k : ℕ) (σ : Equiv.Perm (Fin k)) :
    Matrix (Fin (d ^ k)) (Fin (d ^ k)) ℂ := by
  classical
  exact fun i j => if finFunctionFinEquiv.symm i = finFunctionFinEquiv.symm j ∘ σ then 1 else 0

/-- Averaging over permutations gives the projector onto the symmetric subspace. -/
noncomputable def kvPiSym (d k : ℕ) : Matrix (Fin (d ^ k)) (Fin (d ^ k)) ℂ :=
  (k.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin k), kvPermOp d k σ

noncomputable def kvIsWeightedDesign {d N : ℕ} (k : ℕ) (ρ : Fin N → kvDensityState d)
    (p : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 < p i → kvIsPure (ρ i)) ∧
    ∑ i, (p i : ℂ) • kvTensorPow k (ρ i).1 = (trace (kvPiSym d k))⁻¹ • kvPiSym d k

def kvDesignExists (d k N : ℕ) : Prop :=
  ∃ ρ : Fin N → kvDensityState d, ∃ p : Fin N → ℝ, kvIsWeightedDesign k ρ p

/-- The minimum size of a weighted state design. -/
noncomputable def kvNprime (d k : ℕ) : ℕ :=
  sInf {N : ℕ | kvDesignExists d k N}

noncomputable def kvAppendMixed {d N : ℕ} (ρ : Fin N → kvDensityState d) :
    Fin (N + 1) → Matrix (Fin d) (Fin d) ℂ :=
  Fin.lastCases ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) (fun i => (ρ i).1)

def kvIsPOVM {D N : ℕ} (M : Fin N → Matrix (Fin D) (Fin D) ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

/-- Optimal uniform-prior success using joint measurements on all copies. -/
noncomputable def kvDiscr {d N : ℕ} (k : ℕ) (ρ : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ M : Fin N → Matrix (Fin (d ^ k)) (Fin (d ^ k)) ℂ,
    kvIsPOVM M ∧ r = ∑ i, (trace ((1 / (N : ℂ)) • kvTensorPow k (ρ i) * M i)).re}

/-- Kvashchuk et al., arXiv:2604.26927v3, §12, Question 4. -/
def wishpool_target_prop : Prop :=
  ∀ d k : ℕ, 0 < d → 0 < k →
    ∀ (ρ : Fin (kvNprime d k) → kvDensityState d) (p : Fin (kvNprime d k) → ℝ),
      kvIsWeightedDesign k ρ p →
        ∀ σ : Fin (kvNprime d k + 1) → kvDensityState d,
          kvDiscr k (fun i => (σ i).1) ≤ kvDiscr k (kvAppendMixed ρ)

-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Quantum.Measurement.KvashchukMulticopyDesignRefutation

open scoped ComplexOrder MatrixOrder
open D5.S3.Quantum.Measurement.KvashchukMulticopyDesignRefutation (adjoin claim maxMixed result)
open D5.S3.Quantum.Divergence.GibbsVariationalIdentity (gibbsState gibbs_state_zero)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  refine result (show claim from ?_)
  intro d k hd hk ρ p hρ σ
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hmixed : (maxMixed d hd).1 =
      (d : ℝ)⁻¹ • (1 : CStarMatrix (Fin d) (Fin d) ℂ) := by
    change (gibbsState (0 : CStarMatrix (Fin d) (Fin d) ℂ) (IsSelfAdjoint.zero _)).1 = _
    simpa only [Fintype.card_fin] using (gibbs_state_zero (n := Fin d))
  have hmixedMatrix : ((maxMixed d hd).1 : Matrix (Fin d) (Fin d) ℂ) =
      (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) :=
    congrArg CStarMatrix.ofMatrix.symm hmixed
  have happend : (fun i => ((adjoin ρ hd i).1 : Matrix (Fin d) (Fin d) ℂ)) =
      kvAppendMixed ρ := by
    funext i
    refine Fin.lastCases (motive := fun j =>
      ((adjoin ρ hd j).1 : Matrix (Fin d) (Fin d) ℂ) = kvAppendMixed ρ j)
      ?_ (fun j => ?_) i
    · rw [adjoin, Fin.lastCases_last]
      delta kvAppendMixed
      exact hmixedMatrix.trans
        (Fin.lastCases_last (motive := fun _ => Matrix (Fin d) (Fin d) ℂ)).symm
    · rw [adjoin, Fin.lastCases_castSucc]
      delta kvAppendMixed
      exact (Fin.lastCases_castSucc (motive := fun _ => Matrix (Fin d) (Fin d) ℂ)
        (last := (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))
        (cast := fun i => ((ρ i).1 : Matrix (Fin d) (Fin d) ℂ)) j).symm
  change kvDiscr k (fun i => (σ i).1) ≤ kvDiscr k (fun i => (adjoin ρ hd i).1)
  rw [happend]
  exact h d k hd hk ρ p hρ σ

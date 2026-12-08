-- trureturing-ref: 6a75e45ffa17e072af804ba14016546336421869
import Target
import D5.S0.Certificates.Algebra.BergmanQuestion23Refutation

open D5.S0.Certificates.Algebra

private theorem mixedPower_eq {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (μ : R →ₗ[F] R →ₗ[F] R) (V : Submodule F R) (k : ℕ) :
    BergmanQ23.mixedPower μ V k = BergmanQuestion23Refutation.mixedPower μ V k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [BergmanQ23.mixedPower, BergmanQuestion23Refutation.mixedPower, ih]

private theorem relativeAnnihilator_eq {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (μ : R →ₗ[F] R →ₗ[F] R) (V W : Submodule F R) :
    BergmanQ23.relativeAnnihilator μ V W =
      BergmanQuestion23Refutation.relativeAnnihilator μ V W := by
  ext x
  rfl

private theorem target_eq : wishpool_target_prop = BergmanQuestion23Refutation.claim := by
  apply propext
  constructor
  · intro h F R _ _ _ μ ha hc V hV k
    have hBound := h F R μ ha hc V hV k
    rw [mixedPower_eq μ V k, relativeAnnihilator_eq μ V] at hBound
    exact hBound
  · intro h F R _ _ _ μ ha hc V hV k
    rw [mixedPower_eq μ V k, relativeAnnihilator_eq μ V]
    exact h F R μ ha hc V hV k

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rw [target_eq]
  exact BergmanQuestion23Refutation.result

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Bilinear

/-- The span of products of exactly `k + 1` elements of `V`. -/
def BergmanQ23.mixedPower {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (μ : R →ₗ[F] R →ₗ[F] R) (V : Submodule F R) : ℕ → Submodule F R
  | 0 => V
  | k + 1 => Submodule.map₂ μ V (BergmanQ23.mixedPower μ V k)

/-- The subspace of `V` consisting of vectors whose product with every vector of `W` is zero. -/
def BergmanQ23.relativeAnnihilator {F R : Type*} [Field F] [AddCommGroup R] [Module F R]
    (μ : R →ₗ[F] R →ₗ[F] R) (V W : Submodule F R) : Submodule F V where
  carrier := {x | ∀ w ∈ W, μ x.val w = 0}
  zero_mem' := by intro w hw; simp
  add_mem' hx hy := by intro w hw; simp [map_add, hx w hw, hy w hw]
  smul_mem' a x hx := by intro w hw; simp [map_smul, hx w hw]

/-- George M. Bergman, Thoughts on Eggert's Conjecture, §6, Question 23, (22).
The exponent is `k + 1`, so `k = 0` gives the case `n = 1`. -/
def wishpool_target_prop : Prop :=
  ∀ (F R : Type) [Field F] [AddCommGroup R] [Module F R]
    (μ : R →ₗ[F] R →ₗ[F] R),
    (∀ x y z, μ (μ x y) z = μ x (μ y z)) →
    (∀ x y, μ x y = μ y x) →
    ∀ (V : Submodule F R), FiniteDimensional F V → ∀ k : ℕ,
      Module.finrank F (V ⧸ BergmanQ23.relativeAnnihilator μ V (BergmanQ23.mixedPower μ V k)) ≤
        Module.finrank F (BergmanQ23.mixedPower μ V k)

module

import HigherToposTheory.Chapter5.AmbientTowerHomotopyEqualizer
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Functor.OfSequence

/-! A tower with genuinely moving arrows: the generic comparison uses the original
ambient tower product, and the two square coordinates are interchanged at every step.
The square and swap construction follow `Examples.FixedShapeTowerColimits`. -/

open CategoryTheory Limits Opposite SSet MorphismProperty HigherToposTheory
open scoped Simplicial

noncomputable section

private abbrev Square := Fin 2 × Fin 2
private abbrev squareNerve := nerve Square

private def swapFunctor : Square ⥤ Square where
  obj x := x.swap
  map f := (f.2, f.1)

private def swapAxes : squareNerve ⟶ squareNerve := nerveMap swapFunctor

private theorem swapAxes_twice : swapAxes ≫ swapAxes = 𝟙 squareNerve := by
  have h : swapFunctor ⋙ swapFunctor = 𝟭 _ :=
    CategoryTheory.Functor.ext (fun x ↦ by cases x; rfl) (fun _ _ _ ↦
      Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  change nerveFunctor.map (swapFunctor.toCatHom ≫ swapFunctor.toCatHom) =
    𝟙 (nerveFunctor.obj (Cat.of Square))
  rw [show swapFunctor.toCatHom ≫ swapFunctor.toCatHom = 𝟙 (Cat.of Square) from Cat.Hom.ext h,
    CategoryTheory.Functor.map_id]

private abbrev tower : ℕᵒᵖ ⥤ SSet.{0} := Functor.ofOpSequence (X := fun _ ↦ squareNerve) (fun _ ↦ swapAxes)

private def verticalArrow : ((0, 0) : Square) ⟶ (0, 1) :=
  (𝟙 (0 : Fin 2), homOfLE (show (0 : Fin 2) ≤ 1 from by decide))

private def vertical : (Δ[1] : SSet.{0}) ⟶ squareNerve :=
  SSet.yonedaEquiv.symm (nerve.edgeMk verticalArrow).edge

private def endpoint (p : (Δ[1] : SSet.{0}) ⟶ squareNerve) : Square :=
  nerveEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ p))

private theorem towerFibrations (n : ℕ) :
    categoricalFibrations (tower.map (homOfLE (Nat.le_succ n)).op) := by
  rw [Functor.ofOpSequence_map_homOfLE_succ]
  let : IsIso swapAxes := ⟨⟨swapAxes, swapAxes_twice, swapAxes_twice⟩⟩
  exact categoricalFibrations.of_isIso swapAxes

private theorem hProduct :
    HasProduct (fun n : ULift.{0} ℕ ↦ tower.obj (op n.down)) := inferInstance

example :
    categoricalEquivalences
      (TowerHomotopyEqualizerAt.towerToHomotopyEqualizer (hP := hProduct) tower) ∧
      TowerHomotopyEqualizerAt.towerToHomotopyEqualizer (hP := hProduct) tower =
        AmbientTower.towerToHomotopyEqualizer tower ∧
      endpoint (vertical ≫ swapAxes) ≠ endpoint vertical := by
  let : ∀ n, (tower.obj (op n)).Quasicategory :=
    fun _ ↦ inferInstanceAs squareNerve.Quasicategory
  refine ⟨TowerHomotopyEqualizerAt.exists_categoricalEquivalence_towerLimit_homotopyEqualizer
    (hP := hProduct) tower towerFibrations, rfl, ?_⟩
  have h₀ : endpoint vertical = (0, 1) := by
    rw [endpoint, stdSimplex.yonedaEquiv_δ_comp, vertical, Equiv.apply_symm_apply]
    rfl
  have h₁ : endpoint (vertical ≫ swapAxes) = (1, 0) := by
    rw [endpoint, ← Category.assoc, SSet.yonedaEquiv_comp, stdSimplex.yonedaEquiv_δ_comp,
      vertical, Equiv.apply_symm_apply]
    rfl
  rw [h₀, h₁]
  decide

end

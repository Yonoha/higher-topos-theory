module

public import HigherToposTheory.Chapter6.ToposSectionLimits
import all HigherToposTheory.Chapter6.ToposSectionLimits

/-!
# The Joyal homotopy equalizer of a tower, in every universe

`ToposSectionLimits` identifies the strict limit of a tower `Y : ℕᵒᵖ ⥤ SSet.{u + 1}` of
categorical fibrations between quasicategories with the Joyal homotopy equalizer of the identity
and the shift map on `∏ₙ Yₙ` (`exists_categoricalEquivalence_towerLimit_homotopyEqualizer`).
This is the strict model of the statement that the limit of a tower of categorical fibrations is
a homotopy limit in the Joyal model structure (HTT Theorem 4.2.4.1 and Corollary 4.2.4.8 for
`ℕᵒᵖ`).

The argument uses no smallness, so it holds for towers in `SSet.{v}` for every universe `v`.
This module retains the construction in that generality, in the namespace
`HigherToposTheory.AmbientTower`, using the common proof with its original product indices.
It is used for towers of accessible ∞-categories in `SSet.{max (u + 1) w}` (the tower case of
HTT Proposition 5.4.7.3 at an ambient universe).

## Main results

* `AmbientTower.towerHomotopyEqualizer`, `AmbientTower.towerToHomotopyEqualizer`;
* `AmbientTower.exists_categoricalEquivalence_towerLimit_homotopyEqualizer`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v

namespace HigherToposTheory

namespace AmbientTower

noncomputable section

/-- The product `∏_{n : ℕ} Y_n` associated to a tower `Y : ℕᵒᵖ ⥤ SSet.{v}`. -/
abbrev towerProduct (Y : ℕᵒᵖ ⥤ SSet.{v}) : SSet.{v} :=
  ∏ᶜ (fun n : ULift.{v} ℕ ↦ Y.obj (op n.down))

/-- The shift endomorphism on `towerProduct Y` sending coordinate `n` to the
transition map `Y_{n + 1} ⟶ Y_n`. -/
def towerShift (Y : ℕᵒᵖ ⥤ SSet.{v}) : towerProduct Y ⟶ towerProduct Y :=
  Pi.lift fun n : ULift.{v} ℕ ↦
    Pi.π (fun m : ULift.{v} ℕ ↦ Y.obj (op m.down)) ⟨n.down + 1⟩ ≫
      Y.map (homOfLE (Nat.le_succ n.down)).op

/-- The diagonal-shift map `⟨𝟙, shift⟩ : P ⟶ P ⊗ P`. -/
def towerDiagShift (Y : ℕᵒᵖ ⥤ SSet.{v}) :
    towerProduct Y ⟶ towerProduct Y ⊗ towerProduct Y :=
  lift (𝟙 (towerProduct Y)) (towerShift Y)

/-- The endpoint evaluation map `(ev_{x₀}, ev_{x₁}) : Fun(J, P) ⟶ P ⊗ P`,
where `J = SSet.coherentIso.{v}`. -/
def towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{v}) :
    (ihom SSet.coherentIso.{v}).obj (towerProduct Y) ⟶
      towerProduct Y ⊗ towerProduct Y :=
  lift (evalAtVertex SSet.coherentIso.x₀ (towerProduct Y))
    (evalAtVertex SSet.coherentIso.x₁ (towerProduct Y))

/-- The Joyal homotopy equalizer of `𝟙` and `towerShift Y`. -/
abbrev towerHomotopyEqualizer (Y : ℕᵒᵖ ⥤ SSet.{v}) : SSet.{v} :=
  pullback (towerDiagShift Y) (towerCoherentEval Y)

/-- The canonical comparison map from the strict tower limit `limit Y` into
`towerHomotopyEqualizer Y`. -/
def towerToHomotopyEqualizer (Y : ℕᵒᵖ ⥤ SSet.{v}) :
    limit Y ⟶ towerHomotopyEqualizer Y :=
  pullback.lift
    (Pi.lift fun n : ULift.{v} ℕ ↦ limit.π Y (op n.down))
    ((Pi.lift fun n : ULift.{v} ℕ ↦ limit.π Y (op n.down)) ≫
      curry (snd SSet.coherentIso.{v} (towerProduct Y)))
    (by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
          lift_fst, lift_fst, Category.comp_id, comp_evalAtVertex,
          uncurry_natural_left, uncurry_curry, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
      · rw [Category.assoc, Category.assoc, towerDiagShift, towerCoherentEval,
          lift_snd, lift_snd, comp_evalAtVertex, uncurry_natural_left, uncurry_curry,
          whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
        apply Limits.Pi.hom_ext; intro ⟨n⟩
        rw [Category.assoc, towerShift, Pi.lift_comp_π, Pi.lift_comp_π_assoc, Pi.lift_comp_π]
        exact limit.w Y (homOfLE (Nat.le_succ n)).op)

/-- The endpoint evaluation `Fun(J, P) ⟶ P ⊗ P` of a tower of quasicategories is a categorical
fibration. -/
theorem categoricalFibrations_towerCoherentEval (Y : ℕᵒᵖ ⥤ SSet.{v})
    [∀ n, (Y.obj (op n)).Quasicategory] :
    categoricalFibrations (towerCoherentEval Y) := by
  have : (towerProduct Y).Quasicategory := quasicategory_pi_of_factors_poly (fun _ ↦ inferInstance)
  exact categoricalFibrations_coherentEval

/-- **Joyal tower homotopy equalizer theorem.** For a tower `Y : ℕᵒᵖ ⥤ SSet.{v}`
of quasicategories whose transition maps `Y_{n + 1} ⟶ Y_n` are categorical fibrations,
the canonical map `limit Y ⟶ towerHomotopyEqualizer Y` is a categorical equivalence. -/
theorem exists_categoricalEquivalence_towerLimit_homotopyEqualizer
    (Y : ℕᵒᵖ ⥤ SSet.{v}) [∀ n, (Y.obj (op n)).Quasicategory]
    (hf : ∀ n, categoricalFibrations (Y.map (homOfLE (Nat.le_succ n)).op)) :
    categoricalEquivalences (towerToHomotopyEqualizer Y) := by
  let hP : HasProduct (fun n : ULift.{v} ℕ ↦ Y.obj (op n.down)) := inferInstance
  change categoricalEquivalences
    (TowerHomotopyEqualizerAt.towerToHomotopyEqualizer (hP := hP) Y)
  exact TowerHomotopyEqualizerAt.exists_categoricalEquivalence_towerLimit_homotopyEqualizer
    (hP := hP) Y hf

end

end AmbientTower

end HigherToposTheory

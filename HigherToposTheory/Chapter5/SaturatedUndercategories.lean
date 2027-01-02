module

public import HigherToposTheory.Chapter5.SaturatedArrowRetracts
public import HigherToposTheory.Chapter5.StronglySaturatedUndercategories
public import HigherToposTheory.Chapter5.YonedaColimitGeneration

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.UndercategoryFilteredColimits
import HigherToposTheory.Chapter6.FiniteLimitStableSubcategories

/-!
# Small colimits in saturated undercategories

[HTT Lemma 5.5.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=507)
(April 9, 2017, printed p. 489).

The source uses the fat undercategory `C^{c/}`; the statement is for `C_{c/}`, which is equivalent
to it by Proposition 4.2.1.5 (`categoricalEquivalences_fatUndercategoryComparison`).

Let `C` be a quasicategory, `S` a saturated collection of morphisms in `C`
(`IsSaturated.{u, w} S`, HTT Definition 5.5.5.1), and `c : C _⦋0⦌` an object of `C`.
We show that the full subcategory inside `C_{c/}` on arrows in `S`
is closed under `w`-small colimits in `C_{c/}` (`IsSaturated.undercategory_colimit`,
`IsSaturated.undercategoryOfEdges_colimit`,
`IsSaturated.undercategoryFullSubcategory_colimit_range`,
`IsSaturated.isStableUnderSmallColimits_undercategoryEdgeProp`): adjoining the identity
edge of `c` turns any `w`-small diagram `K ⟶ C_{c/}` into a diagram on the weakly
contractible `w`-small shape `Δ[0] ⋆ K`, whose arrow-category colimit lands in `S`
since `S` contains equivalences and is closed under `w`-small colimits in `Fun(Δ[1], C)`.

Moreover, whenever `C` has `w`-small colimits (in particular whenever `C` is
presentable), both `C_{c/}` (`admitsSmallColimits_simplicialUndercategory`) and the
full subcategory on `S` (`IsSaturated.admitsSmallColimits_undercategoryFullSubcategory`)
have all `w`-small colimits, and the inclusion preserves and reflects all `w`-small
colimits (`IsSaturated.isColimitDiagram_undercategoryFullSubcategory_iff`,
`IsSaturated.preservesSmallColimits_undercategoryFullSubcategory_ι`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences (undercategoryEdge undercategoryOfEdges
  mem_undercategoryOfEdges_vertex)
open scoped CategoryTheory.Prod Simplicial

namespace HigherToposTheory

universe u w

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "join" => LeanFormalizations.Quasicategories.simplicialJoin
local notation "joinInl" => LeanFormalizations.Quasicategories.simplicialJoinInl
local notation "joinInr" => LeanFormalizations.Quasicategories.simplicialJoinInr
local notation "joinMap" => LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map

private abbrev Point := (Δ[0] : SSet.{u})
private abbrev UnderPoint {C : SSet.{u}} (c : C _⦋0⦌) :=
  simplicialUndercategory (SSet.const (X := Point) c)

/-- The object property on the homotopy category of `C_{c/}` selecting those arrows
whose underlying edge belongs to `S`. -/
@[expose] def undercategoryEdgeProp {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (c : C _⦋0⦌) :
    ObjectProperty (simplicialUndercategory (SSet.const (X := Δ[0]) c)).HomotopyCategory :=
  fun x ↦ undercategoryEdge (SSet.HomotopyCategory.objEquiv x) ∈ S

/-- The full subcategory inside `C_{c/}` on arrows belonging to `S`, expressed directly
as `fullSubcategory _ (undercategoryEdgeProp S c)`. -/
abbrev undercategoryFullSubcategory {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C))
    (c : C _⦋0⦌) :
    (simplicialUndercategory (SSet.const (X := Δ[0]) c)).Subcomplex :=
  fullSubcategory _ (undercategoryEdgeProp S c)

@[simp]
theorem mem_undercategoryFullSubcategory_vertex {C : SSet.{u}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {c : C _⦋0⦌}
    (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)) _⦋0⦌) :
    x ∈ (undercategoryFullSubcategory S c).obj (op ⦋0⦌) ↔ undercategoryEdge x ∈ S := by
  rw [undercategoryFullSubcategory, mem_fullSubcategory_obj_zero, undercategoryEdgeProp]
  change undercategoryEdge (SSet.HomotopyCategory.objEquiv
    (SSet.HomotopyCategory.objEquiv.symm x)) ∈ S ↔ _
  rw [Equiv.apply_symm_apply]

private theorem smallTerminalAugmentation {A : SSet.{u}} (h : FunctorToTypes.Small.{w} A)
    (d : AugmentedSimplexCategoryᵒᵖ) :
    Small.{w} ((terminalAugmentation.obj A).obj d) := by
  rcases d with ⟨d⟩
  induction d using WithInitial.rec with
  | star =>
    rw [terminalAugmentation_empty]
    infer_instance
  | of s =>
    rw [terminalAugmentation_obj_of]
    exact h (op s)

private theorem smallStdSimplex (n : ℕ) : FunctorToTypes.Small.{w} (Δ[n] : SSet.{u}) := by
  intro d
  let : Finite ((Δ[n] : SSet.{u}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

private theorem smallLeftCone {K : SSet.{u}} (hK : FunctorToTypes.Small.{w} K) :
    FunctorToTypes.Small.{w} (join Point K) := by
  intro d
  let (j : Fin (augmentedOrdinalSize (WithInitial.of d.unop) + 1)) :
      Small.{w} (simplicialJoinCutTerms Point K d j) := by
    change Small.{w} ((terminalAugmentation.obj Point).obj _ × (terminalAugmentation.obj K).obj _)
    exact @small_prod.{w, u, u} _ _
      (smallTerminalAugmentation (smallStdSimplex 0) _) (smallTerminalAugmentation hK _)
  exact small_of_surjective (simplicialJoinDegreeEquiv Point K d).surjective

/-! ### HTT Lemma 5.5.5.11: closure under small colimits -/

/-- **HTT Lemma 5.5.5.11 (colimit apex):** in the undercategory `C_{c/}`, the apex of any
`w`-small colimit cocone whose base vertices all belong to a saturated class `S` again
belongs to `S`. No ambient colimit or presentability hypothesis on `C` is required. -/
theorem IsSaturated.undercategory_colimit {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hVert : ∀ x : K _⦋0⦌,
      undercategoryEdge ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x) ∈ S) :
    undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S := by
  exact LocalEquivalences.undercategory_colimit_of_identity_and_colimit (S := S) (c := c)
    hS.colimit (hS.equivalence (isEquivalenceEdge_const c)) hK q hq hVert

/-- **HTT Lemma 5.5.5.11 (vertex closure on `undercategoryOfEdges`):** the full subcategory
`undercategoryOfEdges S c ⊆ C_{c/}` contains the apex of every `w`-small ambient colimit
cocone whose base diagram lands in it. -/
theorem IsSaturated.undercategoryOfEdges_colimit {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤ undercategoryOfEdges S c) :
    q.app (op ⦋0⦌) (simplicialRightConeVertex K) ∈ (undercategoryOfEdges S c).obj (op ⦋0⦌) := by
  apply (mem_undercategoryOfEdges_vertex _).2
  exact hS.undercategory_colimit hK q hq
    (fun x ↦ (mem_undercategoryOfEdges_vertex _).1 (hBase _ ⟨x, rfl⟩))

/-- **HTT Lemma 5.5.5.11 (range closure on `undercategoryFullSubcategory`):** the entire
colimit cocone `q` factors through `undercategoryFullSubcategory S c`. -/
theorem IsSaturated.undercategoryFullSubcategory_colimit_range {C K : SSet.{u}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S) {c : C _⦋0⦌}
    (hK : FunctorToTypes.Small.{w} K)
    (q : simplicialRightCone K ⟶ simplicialUndercategory (SSet.const (X := Δ[0]) c))
    (hq : IsColimitDiagram q)
    (hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      undercategoryFullSubcategory S c) :
    Subcomplex.range q ≤ undercategoryFullSubcategory S c := by
  have hApex : undercategoryEdge (q.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S :=
    hS.undercategory_colimit hK q hq
      (fun x ↦ (mem_undercategoryFullSubcategory_vertex _).1 (hBase _ ⟨x, rfl⟩))
  apply simplicialJoin_range_le_fullSubcategory _ _ hBase
  apply range_le_fullSubcategory_of_vertices
  intro x
  have hx : x = SSet.yonedaEquiv (𝟙 Point.{u}) :=
    stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
  rw [hx]
  have hVertex :
      ((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌)) (SSet.yonedaEquiv (𝟙 Point)) =
      (q.app (op ⦋0⦌)) (simplicialRightConeVertex K) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp]
    rfl
  change undercategoryEdge (SSet.HomotopyCategory.objEquiv
    (SSet.HomotopyCategory.mk (((simplicialRightConePoint.app K ≫ q).app (op ⦋0⦌))
      (SSet.yonedaEquiv (𝟙 Point))))) ∈ S
  rw [show SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk _) = _ from
    Equiv.apply_symm_apply _ _, hVertex]
  exact hApex

/-- **HTT Lemma 5.5.5.11 (stability under small colimits, HTT Definition 5.1.5.7):**
`undercategoryEdgeProp S c` is stable under `w`-small colimits in `C_{c/}`. -/
theorem IsSaturated.isStableUnderSmallColimits_undercategoryEdgeProp {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (c : C _⦋0⦌) :
    IsStableUnderSmallColimits.{w} (undercategoryEdgeProp S c) := by
  intro K hK p q hqp hq
  have hBase : Subcomplex.range (simplicialRightConeDiagram.app K ≫ q) ≤
      undercategoryFullSubcategory S c := by
    rw [hqp]
    intro d y hy
    rcases hy with ⟨z, rfl⟩
    exact (p.app d z).property
  have hRange := hS.undercategoryFullSubcategory_colimit_range hK q hq hBase
  refine ⟨Subcomplex.lift q hRange, ?_, Subcomplex.lift_ι q hRange⟩
  apply (cancel_mono (undercategoryFullSubcategory S c).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hqp]

/-! ### Existence, preservation, and reflection of small colimits in `C_{c/}` and `D` -/

/-- Whenever a quasicategory `C` has `w`-small colimits, every point undercategory
`C_{c/}` has `w`-small colimits. -/
theorem admitsSmallColimits_simplicialUndercategory {C : SSet.{u}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.AdmitsSmallColimits.{w, u}
      (simplicialUndercategory (SSet.const (X := Δ[0]) c)) := by
  intro K hK p
  let f₀ : join Point K ⟶ C := (simplicialUndercategoryHomEquiv (SSet.const c) K p).val
  have hf₀_left : joinInl Point K ≫ f₀ = SSet.const c :=
    (simplicialUndercategoryHomEquiv (SSet.const c) K p).property
  let : FunctorToTypes.Small.{w} (join Point K) := smallLeftCone hK
  obtain ⟨c₀, hc₀_base, hc₀⟩ := hC f₀
  let f : join Point (join K Point) ⟶ C :=
    (simplicialJoinAssociator Point K Point).inv ≫ c₀
  have hf_left : joinInl Point (join K Point) ≫ f = SSet.const c := by
    have hAssoc : joinInl Point (join K Point) ≫
        (simplicialJoinAssociator Point K Point).inv =
        joinInl Point K ≫ joinInl (join Point K) Point := by
      symm
      apply (Iso.eq_comp_inv _).2
      rw [Category.assoc, simplicialJoinInl_comp_associator,
        LeanFormalizations.Quasicategories.simplicialJoinInl_naturality, Category.id_comp]
    change joinInl Point (join K Point) ≫
      (simplicialJoinAssociator Point K Point).inv ≫ c₀ = SSet.const c
    rw [← Category.assoc, hAssoc, Category.assoc]
    change joinInl Point K ≫ simplicialRightConeDiagram.app (join Point K) ≫ c₀ = SSet.const c
    rw [hc₀_base, hf₀_left]
  let q : join K Point ⟶ UnderPoint c :=
    (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point)).symm ⟨f, hf_left⟩
  have hqp : simplicialRightConeDiagram.app K ≫ q = p := by
    apply (simplicialUndercategoryHomEquiv (SSet.const c) K).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    change joinMap (𝟙 Point ×ₘ joinInl K Point) ≫
      (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val = f₀
    rw [show (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val = f from
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)]
    have hMap : joinMap (𝟙 Point ×ₘ joinInl K Point) ≫
        (simplicialJoinAssociator Point K Point).inv =
        joinInl (join Point K) Point := by
      symm
      apply (Iso.eq_comp_inv _).2
      exact simplicialJoinInl_comp_associator Point K Point
    change joinMap (𝟙 Point ×ₘ joinInl K Point) ≫
      (simplicialJoinAssociator Point K Point).inv ≫ c₀ = f₀
    rw [← Category.assoc, hMap]
    exact hc₀_base
  have hq : IsColimitDiagram q := by
    apply (isColimitDiagram_iff_isColimitDiagram_joinTranspose q).2
    have hval : (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val = f :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    change IsColimitDiagram ((simplicialJoinAssociator Point K Point).hom ≫
      (simplicialUndercategoryHomEquiv (SSet.const c) (join K Point) q).val)
    rw [hval]
    change IsColimitDiagram ((simplicialJoinAssociator Point K Point).hom ≫
      ((simplicialJoinAssociator Point K Point).inv ≫ c₀))
    rw [Iso.hom_inv_id_assoc]
    exact hc₀
  exact ⟨q, hqp, hq⟩

/-- **HTT Lemma 5.5.5.11 (preservation and reflection):** whenever `C` has `w`-small
colimits, a `w`-small cocone in `undercategoryFullSubcategory S c` is a colimit diagram
there precisely when its composite into `C_{c/}` is a colimit diagram. -/
theorem IsSaturated.isColimitDiagram_undercategoryFullSubcategory_iff {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (q : simplicialRightCone K ⟶ (undercategoryFullSubcategory S c : SSet.{u})) :
    IsColimitDiagram (q ≫ (undercategoryFullSubcategory S c).ι) ↔ IsColimitDiagram q := by
  let : (UnderPoint c).Quasicategory := quasicategory_simplicialUndercategory (SSet.const c)
  exact IsStableUnderSmallColimits.isColimitDiagram_comp_ι_iff
    (hS.isStableUnderSmallColimits_undercategoryEdgeProp c)
    (admitsSmallColimits_simplicialUndercategory hC c) q

/-- **HTT Lemma 5.5.5.11 (existence of small colimits in `D`):** whenever `C` has
`w`-small colimits (in particular whenever `C` is presentable), the full subcategory
`undercategoryFullSubcategory S c ⊆ C_{c/}` has `w`-small colimits, and each small
diagram has a colimit cone that is simultaneously a colimit in `C_{c/}`. -/
theorem IsSaturated.exists_colimitDiagram_undercategoryFullSubcategory {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌)
    {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (p : K ⟶ (undercategoryFullSubcategory S c : SSet.{u})) :
    ∃ r : simplicialRightCone K ⟶ (undercategoryFullSubcategory S c : SSet.{u}),
      simplicialRightConeDiagram.app K ≫ r = p ∧
      IsColimitDiagram r ∧
      IsColimitDiagram (r ≫ (undercategoryFullSubcategory S c).ι) := by
  obtain ⟨q, hqp, hq⟩ := admitsSmallColimits_simplicialUndercategory hC c
    (p ≫ (undercategoryFullSubcategory S c).ι)
  obtain ⟨r, hrp, hrι⟩ := hS.isStableUnderSmallColimits_undercategoryEdgeProp c p q hqp hq
  have hrAmb : IsColimitDiagram (r ≫ (undercategoryFullSubcategory S c).ι) := hrι.symm ▸ hq
  exact ⟨r, hrp, (hS.isColimitDiagram_undercategoryFullSubcategory_iff hC c r).1 hrAmb, hrAmb⟩

/-- **HTT Lemma 5.5.5.11:** whenever `C` has `w`-small colimits, the full subcategory
`undercategoryFullSubcategory S c` has `w`-small colimits. -/
theorem IsSaturated.admitsSmallColimits_undercategoryFullSubcategory {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.AdmitsSmallColimits.{w, u} (undercategoryFullSubcategory S c : SSet.{u}) :=
  IsStableUnderSmallColimits.admitsSmallColimits
    (hS.isStableUnderSmallColimits_undercategoryEdgeProp c)
    (admitsSmallColimits_simplicialUndercategory hC c)

/-- **HTT Lemma 5.5.5.11 (colimit preservation of the inclusion):** whenever `C` has
`w`-small colimits, the inclusion `undercategoryFullSubcategory S c ⟶ C_{c/}` preserves
all `w`-small colimits. -/
theorem IsSaturated.preservesSmallColimits_undercategoryFullSubcategory_ι {C : SSet.{u}}
    [C.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hS : IsSaturated.{u, w} S)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (c : C _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{w} (undercategoryFullSubcategory S c).ι :=
  let : (UnderPoint c).Quasicategory := quasicategory_simplicialUndercategory (SSet.const c)
  IsStableUnderSmallColimits.preservesSmallColimits_ι
    (hS.isStableUnderSmallColimits_undercategoryEdgeProp c)
    (admitsSmallColimits_simplicialUndercategory hC c)

end

end HigherToposTheory

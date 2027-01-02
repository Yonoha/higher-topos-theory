module

public import HigherToposTheory.Chapter6.MapsToDiscreteObjects
public import HigherToposTheory.Chapter6.CechMonomorphism
import HigherToposTheory.Chapter2.StrongFinality
import HigherToposTheory.Chapter4.CoproductColimits
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter6.MonomorphismCriteria

/-!
# Maps out of a colimit into a subobject

Let `e : x ⟶ y` be a monomorphism of an ∞-category. A morphism from a colimit to `y` factors through
`e` as soon as its restrictions to the values of the diagram do
(`IsColimitDiagram.exists_factorization_of_isMonomorphism`). In the overcategory of `y` this says
that a colimit of objects that map to a `(-1)`-truncated object maps to it too.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal IsInitial boundaryLastVertex boundaryFirstVertex
  isInitial_iff_boundary rightAnodyneExtensions rightAnodyneExtensions_simplicialJoinInr_point
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A morphism of `C_{/x}` from `m : a ⟶ x` to `n : b ⟶ x` gives a factorization of `m` through `n`.
Use the public factorization theorem reviewed in Hub #3138. -/
private theorem exists_factorization_of_edge_overcategoryVertex {C : SSet.{u}} {x a b : C _⦋0⦌}
    {m : SSet.Edge a x} {n : SSet.Edge b x}
    (e : SSet.Edge (overcategoryVertex m) (overcategoryVertex n)) :
    ∃ h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b, h ≫ homMk n = homMk m :=
  HigherToposTheory.exists_comp_eq_of_edge_overcategoryVertex e

/-- A factorization of `m : a ⟶ x` through `n : b ⟶ x` gives a morphism `m ⟶ n` of `C_{/x}`.
Use the converse of the public factorization theorem. -/
private theorem nonempty_edge_overcategoryVertex_of_factorization {C : SSet.{u}} [C.Quasicategory]
    {x a b : C _⦋0⦌} {m : SSet.Edge a x} {n : SSet.Edge b x}
    (h : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) (hh : h ≫ homMk n = homMk m) :
    Nonempty (SSet.Edge (overcategoryVertex m) (overcategoryVertex n)) :=
  HigherToposTheory.nonempty_edge_overcategoryVertex_of_comp_eq h hh

variable {K D : SSet.{u}} [D.Quasicategory]

private theorem factorization_aux {x y : D _⦋0⦌} (e : Edge x y) (he : IsTruncatedMorphism (-1) e)
    (q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶
      simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
    (hq : IsColimitDiagram (q ≫ simplicialOvercategoryProjection _))
    (h : ∀ k : K _⦋0⦌, ∃ g : HomotopyCategory.mk
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) ((colimitConeDiagram q).app _ k)) ⟶
        HomotopyCategory.mk x,
      g ≫ homMk e = homMk (overVertexEdgeStruct y ((colimitConeDiagram q).app _ k))) :
    ∃ g : HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (colimitConeApex q)) ⟶ HomotopyCategory.mk x,
      g ≫ homMk e = homMk (overVertexEdgeStruct y (colimitConeApex q)) := by
  have := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hq' := isColimitDiagram_of_isColimitDiagram_comp_projection _ q hq
  obtain ⟨g⟩ := (nonempty_rightMappingSpace_iff_nonempty_edge _ _).1
    (nonempty_rightMappingSpace_apex_of_isColimitDiagram hq'
      ((isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) e).1 he) fun k ↦ by
        obtain ⟨g, hg⟩ := h k
        obtain ⟨t⟩ := nonempty_edge_overcategoryVertex_of_factorization g hg
        exact (nonempty_rightMappingSpace_iff_nonempty_edge _ _).2
          ⟨t.ofEq (overcategoryVertex_overVertexEdgeStruct _ _) rfl⟩)
  exact exists_factorization_of_edge_overcategoryVertex
    (g.ofEq (overcategoryVertex_overVertexEdgeStruct _ _).symm rfl)

/-- **Factorization of a map out of a colimit.** Let `q` be a colimit cone in an ∞-category,
`σ : colim q ⟶ y` a morphism and `e : x ⟶ y` a monomorphism. If the restriction of `σ` to every
value of the diagram factors through `e` in the homotopy category, then so does `σ`. -/
theorem IsColimitDiagram.exists_factorization_of_isMonomorphism
    {q : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D} (hq : IsColimitDiagram q) {x y : D _⦋0⦌}
    (e : Edge x y) (he : IsTruncatedMorphism (-1) e) (σ : Edge (colimitConeApex q) y)
    (h : ∀ k : K _⦋0⦌, ∃ g : HomotopyCategory.mk ((colimitConeDiagram q).app _ k) ⟶
      HomotopyCategory.mk x, g ≫ homMk e = homMk (colimitConeLeg q k) ≫ homMk σ) :
    ∃ g : HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk x,
      g ≫ homMk e = homMk σ := by
  let π := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)
  have hπ := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))
  have sq : CommSq (SSet.const (overcategoryVertex σ)) (simplicialJoinInr K (Δ[0] : SSet.{u})) π
      q := by
    refine ⟨?_⟩
    rw [SSet.const_comp, simplicialOvercategoryProjection_overcategoryVertex]
    exact colimitConeApex_const q
  have : HasLiftingProperty (simplicialJoinInr K (Δ[0] : SSet.{u})) π :=
    rightAnodyneExtensions_simplicialJoinInr_point K _ hπ
  obtain ⟨q', hq', hσ⟩ : ∃ q', q' ≫ π = q ∧ colimitConeApex q' = overcategoryVertex σ :=
    ⟨sq.lift, sq.fac_right, (congrArg SSet.yonedaEquiv sq.fac_left).trans
      (SSet.yonedaEquiv_const _)⟩
  subst hq'
  have hσ' : homMk (overVertexEdgeStruct y (colimitConeApex q')) = homMk σ := by
    have key (v) (hv : v = overcategoryVertex σ) :
        (overVertexEdgeStruct y v).edge = σ.edge := by
      rw [hv, overVertexEdgeStruct_overcategoryVertex]
    exact congrArg homMk (Edge.ext (key _ hσ))
  obtain ⟨g, hg⟩ := factorization_aux e he q' hq fun k ↦ by
    obtain ⟨g, hg⟩ := h k
    refine ⟨g, hg.trans ?_⟩
    rw [← hσ']
    have hk : colimitConeLeg (q' ≫ π) k = (colimitConeLeg q' k).map π := by
      apply Edge.ext
      refine (colimitConeLeg_edge _ k).trans (Eq.trans ?_
        (congrArg (π.app (op ⦋1⦌)) (colimitConeLeg_edge q' k)).symm)
      rw [← SSet.yonedaEquiv_comp]
      simp only [Category.assoc]
    rw [hk]
    exact overEdge_comp_homMk y (colimitConeLeg q' k)
  exact ⟨g, hg.trans hσ'⟩

end

end HigherToposTheory

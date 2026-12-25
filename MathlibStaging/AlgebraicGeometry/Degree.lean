/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import MathlibStaging.AlgebraicGeometry.Dimension
public import MathlibStaging.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import MathlibStaging.FieldTheory.FinTrdeg

/-!
# The degree of a dominant morphism

For a dominant morphism `f : X ⟶ Y` of integral schemes, the function field of `X` is an algebra
over the function field of `Y` (`Scheme.Hom.functionFieldMap`), and we define the degree of `f`
as the degree `[k(X) : k(Y)]` of this field extension (`0` if the extension is infinite).

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.degree f`: the degree of a dominant morphism `f` of integral
  schemes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.degree_comp`: the degree is multiplicative.
* `AlgebraicGeometry.Scheme.Hom.degree_pos`: a dominant morphism of integral schemes locally of
  finite type over a field, whose source has at most the dimension of its target, has positive
  degree: the extension of function fields has transcendence degree `0` and is finitely
  generated, hence finite.
* `AlgebraicGeometry.Scheme.Hom.exists_degree_le`: for a dominant morphism `f : X ⟶ Y` of integral
  schemes over a field with `X` locally of finite type, the degrees of the dominant `h : Z ⟶ Y`
  through which `f` factors are bounded.
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

/-- The function field of `X` as an algebra over the function field of `Y`, for a dominant
morphism `f : X ⟶ Y` of integral schemes. This is not an instance, since it depends on `f`. -/
noncomputable abbrev Scheme.Hom.functionFieldMapAlgebra (f : X ⟶ Y) [IsDominant f] :
    Algebra Y.functionField X.functionField :=
  f.functionFieldMap.hom.toAlgebra

/-- The degree of a dominant morphism `f : X ⟶ Y` of integral schemes: the degree of the extension
of function fields `k(X) / k(Y)`, or `0` if this extension is infinite. -/
noncomputable def Scheme.Hom.degree (f : X ⟶ Y) [IsDominant f] : ℕ :=
  letI := f.functionFieldMapAlgebra
  Module.finrank Y.functionField X.functionField

@[simp]
lemma Scheme.Hom.degree_id : (𝟙 X : X ⟶ X).degree = 1 := by
  rw [Scheme.Hom.degree, Scheme.Hom.functionFieldMapAlgebra, Scheme.Hom.functionFieldMap_id]
  exact Module.finrank_self _

/-- The degree is multiplicative. -/
lemma Scheme.Hom.degree_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsDominant f] [IsDominant g] :
    (f ≫ g).degree = g.degree * f.degree := by
  let := f.functionFieldMapAlgebra
  let := g.functionFieldMapAlgebra
  let := (f ≫ g).functionFieldMapAlgebra
  have : IsScalarTower Z.functionField Y.functionField X.functionField :=
    .of_algebraMap_eq fun x ↦ by
      simp only [RingHom.algebraMap_toAlgebra, Scheme.Hom.functionFieldMap_comp,
        CommRingCat.hom_comp, RingHom.comp_apply]
  exact (Module.finrank_mul_finrank Z.functionField Y.functionField X.functionField).symm

/-- The degree of a dominant morphism is `1` if and only if it induces an isomorphism of function
fields. -/
lemma Scheme.Hom.degree_eq_one_iff (f : X ⟶ Y) [IsDominant f] :
    f.degree = 1 ↔ Function.Bijective f.functionFieldMap := by
  let := f.functionFieldMapAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap

lemma Scheme.Hom.germToFunctionField_top_functionFieldMap (f : X ⟶ Y) [IsDominant f] :
    Y.germToFunctionField ⊤ ≫ f.functionFieldMap = f.appTop ≫ X.germToFunctionField ⊤ := by
  rw [f.germToFunctionField_functionFieldMap (U := ⊤) (V := ⊤) le_top]
  simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, Category.assoc, Scheme.germToFunctionField,
    TopCat.Presheaf.germ_res]
  rfl

variable {k : Type u} [Field k]

/-- The function field of an integral scheme locally of finite type over a field `k` is essentially
of finite type over `k`. -/
lemma Scheme.Hom.essFiniteType_functionFieldAlgebra (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] :
    letI := p.functionFieldAlgebra
    Algebra.EssFiniteType k X.functionField := by
  let := p.functionFieldAlgebra
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let := p.sectionsAlgebra U
  have := p.finiteType_sectionsAlgebra hU
  have := p.isScalarTower_sectionsAlgebra U
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have : Algebra.EssFiniteType Γ(X, U) X.functionField :=
    .of_isLocalization _ (nonZeroDivisors Γ(X, U))
  exact .comp k Γ(X, U) _

/-- The maps of function fields induced by a dominant morphism over `k` are `k`-linear. -/
lemma Scheme.Hom.isScalarTower_functionFieldMapAlgebra (p : X ⟶ Spec (.of k))
    (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f] (hf : f ≫ q = p) :
    letI := p.functionFieldAlgebra
    letI := q.functionFieldAlgebra
    letI := f.functionFieldMapAlgebra
    IsScalarTower k Y.functionField X.functionField := by
  let := p.functionFieldAlgebra
  let := q.functionFieldAlgebra
  let := f.functionFieldMapAlgebra
  refine .of_algebraMap_eq fun x ↦ ?_
  simp only [RingHom.algebraMap_toAlgebra, ← hf, Scheme.Hom.comp_appTop, Category.assoc,
    ← f.germToFunctionField_top_functionFieldMap]
  rfl

/-- A dominant morphism `f : X ⟶ Y` of integral schemes locally of finite type over a field with
`dim X ≤ dim Y` has positive degree: the extension of function fields is finite. -/
theorem Scheme.Hom.degree_pos (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    [IsDominant f] (hf : f ≫ q = p) [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (h : topologicalKrullDim X ≤ topologicalKrullDim Y) : 0 < f.degree := by
  let := p.functionFieldAlgebra
  let := q.functionFieldAlgebra
  let := f.functionFieldMapAlgebra
  have := Scheme.Hom.isScalarTower_functionFieldMapAlgebra p q f hf
  have hX := topologicalKrullDim_eq_trdeg p
  have hY := topologicalKrullDim_eq_trdeg q
  have hYfin := topologicalKrullDim_ne_top q
  have : FaithfulSMul k Y.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  have : FaithfulSMul Y.functionField X.functionField :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap Y.functionField _).injective
  have htr := trdeg_add_eq k Y.functionField (A := X.functionField)
  rw [hX, hY, ← htr, map_add] at h
  rw [hY] at hYfin
  have h0 : Cardinal.toENat (Algebra.trdeg Y.functionField X.functionField) = 0 := by
    have hYfin' : Cardinal.toENat (Algebra.trdeg k Y.functionField) ≠ ⊤ := fun e ↦ hYfin (by
      rw [e]; rfl)
    have h' := WithBot.coe_le_coe.mp h
    rw [← add_zero (Cardinal.toENat (Algebra.trdeg k Y.functionField)) , add_assoc, zero_add,
      ENat.add_le_add_iff_left hYfin'] at h'
    exact le_antisymm h' bot_le
  have : Algebra.IsAlgebraic Y.functionField X.functionField := by
    rw [← trdeg_eq_zero_iff]
    simpa using h0
  have := p.essFiniteType_functionFieldAlgebra
  have : Algebra.EssFiniteType Y.functionField X.functionField := .of_comp k _ _
  have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := Y.functionField)
    (E := X.functionField)
  exact Module.finrank_pos

/-- **Bounded degrees of intermediate factors.** Let `f : X ⟶ Y` be a dominant morphism of
integral schemes over a field `k`, with `X` locally of finite type over `k`. Then the degrees of
the dominant morphisms `h : Z ⟶ Y` through which `f` factors by a dominant morphism `X ⟶ Z` are
bounded: `k(Z)` is an algebraic extension of `k(Y)` inside the finitely generated extension
`k(X)` whenever `deg h ≠ 0`. -/
theorem Scheme.Hom.exists_degree_le (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) (f : X ⟶ Y)
    [IsDominant f] (hf : f ≫ q = p) [LocallyOfFiniteType p] :
    ∃ d : ℕ, ∀ (Z : Scheme.{u}) [IsIntegral Z] (g : X ⟶ Z) (h : Z ⟶ Y) [IsDominant g]
      [IsDominant h], g ≫ h = f → h.degree ≤ d := by
  let := p.functionFieldAlgebra
  let := q.functionFieldAlgebra
  let := f.functionFieldMapAlgebra
  have := Scheme.Hom.isScalarTower_functionFieldMapAlgebra p q f hf
  have := p.essFiniteType_functionFieldAlgebra
  have : Algebra.EssFiniteType Y.functionField X.functionField := .of_comp k _ _
  obtain ⟨d, hd⟩ := Algebra.EssFiniteType.exists_finrank_le.{u} (F := Y.functionField)
    (M := X.functionField)
  refine ⟨d, fun Z _ g h _ _ hgh ↦ ?_⟩
  let := h.functionFieldMapAlgebra
  let := g.functionFieldMapAlgebra
  have : IsScalarTower Y.functionField Z.functionField X.functionField :=
    .of_algebraMap_eq fun x ↦ by
      simp only [RingHom.algebraMap_toAlgebra, ← hgh, Scheme.Hom.functionFieldMap_comp,
        CommRingCat.hom_comp, RingHom.comp_apply]
  exact hd Z.functionField

end AlgebraicGeometry

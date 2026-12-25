/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.Init
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.MvPolynomial.Tower

/-!
-/

@[expose] public section

open IntermediateField

universe v

variable {F M : Type*} [Field F] [Field M] [Algebra F M]

open IntermediateField.algebraAdjoinAdjoin in
/-- Let `L` be an algebraic extension of `F` inside `M` and let `y` be algebraically independent
over `F` in `M`. Then elements of `L` that are linearly independent over `F` stay linearly
independent over `F(y)`. -/
theorem AlgebraicIndependent.linearIndependent_adjoin {ι σ L : Type*} [Field L] [Algebra F L]
    [Algebra L M] [IsScalarTower F L M] [Algebra.IsAlgebraic F L] {y : σ → M}
    (hy : AlgebraicIndependent F y) {b : ι → L} (hb : LinearIndependent F b) :
    LinearIndependent (adjoin F (Set.range y)) (fun i ↦ algebraMap L M (b i)) := by
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin F (Set.range y))
    (adjoin F (Set.range y)), linearIndependent_iff']
  intro s g hg i hi
  have hg' (j : ι) : ∃ p : MvPolynomial σ F, MvPolynomial.aeval y p = (g j : M) := by
    obtain ⟨x, hx⟩ := g j
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    exact hx
  choose p hp using hg'
  let P : MvPolynomial σ L :=
    ∑ j ∈ s, MvPolynomial.C (b j) * MvPolynomial.map (algebraMap F L) (p j)
  have hP : P = 0 := by
    refine (algebraicIndependent_iff_injective_aeval.mp (hy.extendScalars L)) ?_
    simp only [P, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hp,
      map_zero]
    simpa only [Subalgebra.smul_def, smul_eq_mul, mul_comm] using hg
  have hcoeff (m : σ →₀ ℕ) (j : ι) (hj : j ∈ s) : (p j).coeff m = 0 := by
    have h := congrArg (fun P : MvPolynomial σ L ↦ P.coeff m) hP
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at h
    exact linearIndependent_iff'.mp hb s (fun j ↦ (p j).coeff m)
      (by simpa only [Algebra.smul_def, mul_comm] using h) j hj
  have hpi : p i = 0 := MvPolynomial.ext _ _ fun m ↦ hcoeff m i hi
  exact Subtype.ext (by rw [← hp, hpi, map_zero, ZeroMemClass.coe_zero])

/-- Let `L` be an algebraic extension of `F` inside `M` and let `y` be algebraically independent
over `F` in `M`. Then `F(y)` and `L` are linearly disjoint over `F`. -/
theorem AlgebraicIndependent.linearDisjoint_adjoin {σ L : Type*} [Field L] [Algebra F L]
    [Algebra L M] [IsScalarTower F L M] [Algebra.IsAlgebraic F L] {y : σ → M}
    (hy : AlgebraicIndependent F y) : (adjoin F (Set.range y)).LinearDisjoint L :=
  .of_basis_right' (Module.Basis.ofVectorSpace F L)
    (hy.linearIndependent_adjoin (Module.Basis.ofVectorSpace F L).linearIndependent)

/-- In a finitely generated field extension `M / F`, the degrees of the finite extensions of `F`
contained in `M` are bounded (infinite extensions have `finrank` zero). Indeed, for a
transcendence basis `y` of `M / F`, such an extension `L` is linearly disjoint from `F(y)`, so
`[L : F] ≤ [M : F(y)]`, and `M / F(y)` is finite. -/
theorem Algebra.EssFiniteType.exists_finrank_le [Algebra.EssFiniteType F M] :
    ∃ d : ℕ, ∀ (L : Type v) [Field L] [Algebra F L] [Algebra L M] [IsScalarTower F L M],
      Module.finrank F L ≤ d := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F M
  have := hs.isAlgebraic_field
  set K := IntermediateField.adjoin F (Set.range ((↑) : s → M))
  have : Algebra.EssFiniteType K M := .of_comp F _ M
  have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := K) (E := M)
  refine ⟨Module.finrank K M, fun L _ _ _ _ ↦ ?_⟩
  by_cases h : Module.Finite F L
  · have : Algebra.IsAlgebraic F L := .of_finite F L
    have hli := hs.1.linearIndependent_adjoin (L := L) (Module.finBasis F L).linearIndependent
    simpa using hli.fintype_card_le_finrank
  · rw [Module.finrank_of_not_finite h]
    exact Nat.zero_le _

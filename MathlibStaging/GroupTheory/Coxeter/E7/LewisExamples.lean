/-
Copyright (c) 2027 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.GroupTheory.Coxeter.E7.Lewis

/-!
# Examples: Lewis's conjecture for E₇

Usage examples (tests) for `MathlibStaging.GroupTheory.Coxeter.E7.Lewis`.
-/

open Hurwitz

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.E₇ W)

/-- Lewis's conjecture for the Coxeter group `CoxeterMatrix.E₇.Group` given by the Coxeter
presentation. -/
example {l l' : List CoxeterMatrix.E₇.Group}
    (hl : ∀ t ∈ l, CoxeterMatrix.E₇.toCoxeterSystem.IsReflection t)
    (hl' : ∀ t ∈ l', CoxeterMatrix.E₇.toCoxeterSystem.IsReflection t) :
    Hurwitz.HurwitzEquiv l l' ↔ l.prod = l'.prod ∧ closure l = closure l' ∧
      classes (closure l) l = classes (closure l) l' :=
  CoxeterMatrix.E₇.hurwitzEquiv_iff _ hl hl'

/-- Two reflection factorizations of the same element, generating the same subgroup `H`, with the
same multiset of `H`-classes, can be transformed into each other by Hurwitz moves. -/
example {l l' : List W} (hl : ∀ t ∈ l, cs.IsReflection t) (hl' : ∀ t ∈ l', cs.IsReflection t)
    (hprod : l.prod = l'.prod) (hcl : closure l = closure l')
    (hclasses : classes (closure l) l = classes (closure l) l') : Hurwitz.HurwitzEquiv l l' :=
  (CoxeterMatrix.E₇.lewisConjecture cs l l' hl hl').2 ⟨hprod, hcl, hclasses⟩

/-- A Coxeter group of type E₇ has at most 2903040 elements. -/
example : Nat.card W ≤ 2903040 := CoxeterMatrix.E₇.card_le cs

/-- A Coxeter group of type E₇ acts faithfully on the 126 roots. -/
example : Function.Injective (CoxeterMatrix.E₇.perm cs) := CoxeterMatrix.E₇.perm_injective cs

/-- A Coxeter group of type E₇ has 63 reflections. -/
example (t : W) : cs.IsReflection t ↔ t ∈ Set.range (CoxeterMatrix.E₇.refl cs) :=
  CoxeterMatrix.E₇.isReflection_iff cs t

/--
info: 'CoxeterMatrix.E₇.lewisConjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoxeterMatrix.E₇.lewisConjecture

/--
info: 'CoxeterMatrix.E₇.hurwitzEquiv_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoxeterMatrix.E₇.hurwitzEquiv_iff

/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import MathlibStaging.AlgebraicGeometry.Kaehler
public import MathlibStaging.AlgebraicGeometry.AlgClosed.Basic
public import MathlibStaging.AlgebraicGeometry.Group.Abelian
public import MathlibStaging.AlgebraicGeometry.Dimension
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Invariant differentials of abelian varieties

Let `G` be an abelian variety over an algebraically closed field `k`, with generic point `ξ` and
function field `K = 𝒪_{G,ξ}`. A Kähler differential `ω ∈ Ω[K⁄k]` is *translation-invariant* if
`τ_g^* ω = ω` for the translations `τ_g : x ↦ x * g` by all `k`-points `g` of `G`. We show that the
translation-invariant differentials form a `k`-vector space of dimension `dim G`, and that a
`k`-basis of it is a `K`-basis of `Ω[K⁄k]`.

## Construction

Let `ι₂ : G ⟶ G × G` be `x ↦ (1, x)` and let `z₀ = ι₂ ξ` be the generic point of `{1} × G`. The
differentials at `z₀` have a basis consisting of pullbacks along the first projection of a basis
of the differentials at the point `1 = pr₁ z₀`, and pullbacks along the second projection of a
basis of `Ω[K⁄k]` (`InvariantDifferential.basis₀`): they span by
`AlgebraicGeometry.Scheme.Hom.span_kaehlerStalkMap_eq_top`, and their number is `2 dim G`, the
rank of the differentials of `G × G`.

For `ω ∈ Ω[K⁄k]`, the coordinates of `μ^* ω` at `z₀` along the first factor, reduced along
`ι₂`, give an element `θ ω ∈ Kⁿ`, `n = dim G` ("the translate of `ω` to the origin"). The map
`θ : Ω[K⁄k] → Kⁿ` is `K`-linear, and it is bijective: via the shear isomorphism
`(x, y) ↦ (x * y, y)` the pullbacks `μ^* ω` and `pr₂^* ω` span the differentials at `z₀`. Since
`μ ∘ (1 × τ_g) = τ_g ∘ μ`, the map `θ` intertwines `τ_g^*` with the action of `τ_g` on the
coordinates, and the rational functions invariant under all translations are constant. Hence the
translation-invariant differentials are exactly `θ⁻¹ (kⁿ)`.

## Main results

* `AlgebraicGeometry.InvariantDifferential.finrank_invariant`: the translation-invariant
  differentials form a `k`-vector space of dimension `dim G`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

namespace AlgebraicGeometry

universe u

variable {k : Type u} [Field k]

section Over

variable {A B C : Over (Spec (.of k))}

/-- The pullback of differentials of stalks along a morphism over `k`. -/
noncomputable abbrev Over.kaehlerStalkMap (φ : A ⟶ B) {x : A.left} {y : B.left}
    (h : φ.left x ⤳ y) : B.hom.KaehlerStalk y →ₛₗ[(φ.left.stalkMapOfSpecializes h).hom]
      A.hom.KaehlerStalk x :=
  Scheme.Hom.kaehlerStalkMap A.hom B.hom φ.left (Over.w φ) h

lemma Over.kaehlerStalkMap_comp_of_eq (φ : A ⟶ B) (ψ : B ⟶ C) (χ : A ⟶ C) (e : φ ≫ ψ = χ)
    {x : A.left} {y : B.left} {z : C.left} (h₁ : φ.left x ⤳ y) (h₂ : ψ.left y ⤳ z)
    (h : χ.left x ⤳ z) (ω : C.hom.KaehlerStalk z) :
    Over.kaehlerStalkMap χ h ω = Over.kaehlerStalkMap φ h₁ (Over.kaehlerStalkMap ψ h₂ ω) :=
  Scheme.Hom.kaehlerStalkMap_comp_of_eq _ _ _ φ.left ψ.left χ.left (by rw [← e]; rfl) _ _ _ h₁
    h₂ h ω

end Over

namespace InvariantDifferential

variable (G : Over (Spec (.of k))) [GrpObj G]

/-- The morphism `x ↦ (1, x)`. -/
noncomputable def ι₂ : G ⟶ G ⊗ G := lift 1 (𝟙 G)

/-- The shear morphism `(x, y) ↦ (x * y, y)`. -/
noncomputable def shear : G ⊗ G ⟶ G ⊗ G := lift (fst G G * snd G G) (snd G G)

lemma ι₂_fst : ι₂ G ≫ fst G G = 1 := lift_fst _ _

lemma ι₂_snd : ι₂ G ≫ snd G G = 𝟙 G := lift_snd _ _

lemma ι₂_mul : ι₂ G ≫ (fst G G * snd G G) = 𝟙 G := by
  rw [comp_mul, ι₂_fst, ι₂_snd, _root_.one_mul]

lemma ι₂_shear : ι₂ G ≫ shear G = lift (𝟙 G) (𝟙 G) := by
  rw [shear, comp_lift, ι₂_mul, ι₂_snd]

lemma shear_fst : shear G ≫ fst G G = fst G G * snd G G := lift_fst _ _

lemma shear_snd : shear G ≫ snd G G = snd G G := lift_snd _ _

instance : IsIso (shear G) :=
  ⟨lift (fst G G * (snd G G)⁻¹) (snd G G), by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, comp_mul, shear_fst, comp_inv, shear_snd, _root_.mul_assoc,
        _root_.mul_inv_cancel, _root_.mul_one, Category.id_comp]
    · rw [Category.assoc, lift_snd, shear_snd, Category.id_comp], by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, shear_fst, comp_mul, lift_fst, lift_snd, _root_.mul_assoc,
        _root_.inv_mul_cancel, _root_.mul_one, Category.id_comp]
    · rw [Category.assoc, shear_snd, lift_snd, Category.id_comp]⟩

lemma left_comp_eq_id {X Y : Over (Spec (.of k))} {f : X ⟶ Y} {g : Y ⟶ X} (e : f ≫ g = 𝟙 X) :
    f.left ≫ g.left = 𝟙 X.left := by
  rw [← Over.comp_left, e]; rfl

variable [IsAbelianVariety G]

/-- The generic point `(1, ξ)` of `{1} × G`. -/
noncomputable abbrev z₀ : (G ⊗ G).left := (ι₂ G).left (genericPoint G.left)

lemma left_apply_of_comp_eq {X Y Z : Over (Spec (.of k))} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) (x : X.left) : g.left (f.left x) = h.left x := by
  rw [← e]; rfl

lemma snd_z₀ : (snd G G).left (z₀ G) = genericPoint G.left :=
  left_apply_of_comp_eq (ι₂_snd G) _

lemma mul_z₀ : (fst G G * snd G G).left (z₀ G) = genericPoint G.left :=
  left_apply_of_comp_eq (ι₂_mul G) _

variable [IsAlgClosed k]

/-- The dimension of `G`, as the rank of the differentials of its function field. -/
noncomputable def n : ℕ :=
  Module.finrank (G.left.presheaf.stalk (genericPoint G.left))
    (G.hom.KaehlerStalk (genericPoint G.left))

lemma finrank_eq (x : G.left) :
    Module.finrank (G.left.presheaf.stalk x) (G.hom.KaehlerStalk x) = n G := by
  have h1 := (G.hom.free_finrank_kaehlerStalk x).2.2
  have h2 := (G.hom.free_finrank_kaehlerStalk (genericPoint G.left)).2.2
  exact_mod_cast h1.trans h2.symm

lemma n_eq : (n G : WithBot ℕ∞) = topologicalKrullDim G.left :=
  (G.hom.free_finrank_kaehlerStalk (genericPoint G.left)).2.2

lemma finrank_eq₂ (z : (G ⊗ G).left) :
    Module.finrank ((G ⊗ G).left.presheaf.stalk z) ((G ⊗ G).hom.KaehlerStalk z) = n G + n G := by
  have h1 := ((G ⊗ G).hom.free_finrank_kaehlerStalk z).2.2
  have hd : topologicalKrullDim (G ⊗ G).left =
      topologicalKrullDim G.left + topologicalKrullDim G.left :=
    topologicalKrullDim_pullback G.hom G.hom
  rw [hd, ← n_eq] at h1
  exact_mod_cast h1

/-- A basis of the differentials of a stalk of `G`. -/
noncomputable def basisAt (x : G.left) :
    Module.Basis (Fin (n G)) (G.left.presheaf.stalk x) (G.hom.KaehlerStalk x) :=
  haveI := (G.hom.free_finrank_kaehlerStalk x).1
  haveI := (G.hom.free_finrank_kaehlerStalk x).2.1
  Module.finBasisOfFinrankEq _ _ (finrank_eq G x)

/-- The family of pullbacks of bases along the two projections at `z₀`. -/
noncomputable def family₀ : Fin (n G) ⊕ Fin (n G) → (G ⊗ G).hom.KaehlerStalk (z₀ G) :=
  Sum.elim (Over.kaehlerStalkMap (fst G G) (specializes_refl _) ∘ basisAt G _)
    (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) ∘
      basisAt G (genericPoint G.left))

lemma top_le_span_family₀ :
    ⊤ ≤ Submodule.span ((G ⊗ G).left.presheaf.stalk (z₀ G)) (Set.range (family₀ G)) :=
  Scheme.Hom.top_le_span_kaehlerStalkMap G.hom G.hom (G ⊗ G).hom (fst G G).left (snd G G).left
    (Over.w _) (Over.w _) (z₀ G) (essGenerates_stalkMap_pullback G.hom G.hom (z₀ G))
    (specializes_refl _) (specializes_refl _) (specializes_of_eq (snd_z₀ G))
    (specializes_of_eq (snd_z₀ G).symm) _ _

/-- The basis of the differentials at `z₀` given by pullbacks along the two projections. -/
noncomputable def basis₀ :
    Module.Basis (Fin (n G) ⊕ Fin (n G)) ((G ⊗ G).left.presheaf.stalk (z₀ G))
      ((G ⊗ G).hom.KaehlerStalk (z₀ G)) :=
  basisOfTopLeSpanOfCardEqFinrank (family₀ G) (top_le_span_family₀ G)
    (by rw [finrank_eq₂, Fintype.card_sum, Fintype.card_fin])

lemma basis₀_apply (i : Fin (n G) ⊕ Fin (n G)) : basis₀ G i = family₀ G i :=
  congrFun (coe_basisOfTopLeSpanOfCardEqFinrank (family₀ G) _ _) i

omit [IsAlgClosed k] in
lemma ι₂_stalkMap_mul (f : G.left.presheaf.stalk (genericPoint G.left)) :
    ((ι₂ G).left.stalkMap (genericPoint G.left)).hom
      (((fst G G * snd G G).left.stalkMapOfSpecializes (specializes_of_eq (mul_z₀ G))).hom f) =
      f :=
  Scheme.Hom.stalkMap_stalkMapOfSpecializes_of_comp_eq_id _ _ (left_comp_eq_id (ι₂_mul G)) _ f

/-- The translate of a differential `ω` of the function field to the origin, in coordinates:
the coordinates of `μ^* ω` at `z₀` along the first factor, reduced along `ι₂`. -/
noncomputable def θ : G.hom.KaehlerStalk (genericPoint G.left) →ₗ[G.left.presheaf.stalk
    (genericPoint G.left)] (Fin (n G) → G.left.presheaf.stalk (genericPoint G.left)) where
  toFun ω l := ((ι₂ G).left.stalkMap (genericPoint G.left)).hom ((basis₀ G).repr
    (Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ω) (Sum.inl l))
  map_add' ω ω' := by
    ext l
    simp only [map_add, FunLike.coe_add, Pi.add_apply]
  map_smul' f ω := by
    ext l
    simp only [LinearMap.map_smulₛₗ, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      map_mul, ι₂_stalkMap_mul, RingHom.id_apply]

/-- The coordinates along the first factor at `z₀`, reduced along `ι₂`. -/
noncomputable def red (v : (G ⊗ G).hom.KaehlerStalk (z₀ G)) :
    Fin (n G) → G.left.presheaf.stalk (genericPoint G.left) :=
  fun l ↦ ((ι₂ G).left.stalkMap (genericPoint G.left)).hom ((basis₀ G).repr v (Sum.inl l))

lemma θ_apply (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    θ G ω = red G (Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ω) :=
  rfl

lemma red_add (v w) : red G (v + w) = red G v + red G w := by
  ext l; simp [red]

lemma red_smul (c : (G ⊗ G).left.presheaf.stalk (z₀ G)) (v) :
    red G (c • v) = ((ι₂ G).left.stalkMap (genericPoint G.left)).hom c • red G v := by
  ext l; simp [red]

lemma red_zero : red G 0 = 0 := by
  ext l; simp [red]

lemma red_basis₀_inr (i : Fin (n G)) : red G (basis₀ G (Sum.inr i)) = 0 := by
  ext l; simp [red]

lemma red_basis₀_inl (i : Fin (n G)) : red G (basis₀ G (Sum.inl i)) = Pi.single i 1 := by
  ext l; simp [red, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- The diagonal point `(ξ, ξ)`. -/
noncomputable abbrev zΔ : (G ⊗ G).left := (lift (𝟙 G) (𝟙 G)).left (genericPoint G.left)

omit [IsAlgClosed k] in
lemma fst_zΔ : (fst G G).left (zΔ G) = genericPoint G.left := left_apply_of_comp_eq (lift_fst _ _) _

omit [IsAlgClosed k] in
lemma snd_zΔ : (snd G G).left (zΔ G) = genericPoint G.left := left_apply_of_comp_eq (lift_snd _ _) _

omit [IsAlgClosed k] in
lemma shear_z₀ : (shear G).left (z₀ G) = zΔ G := left_apply_of_comp_eq (ι₂_shear G) _

omit [IsAlgClosed k] in
lemma shear_pull_fst (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    Over.kaehlerStalkMap (shear G) (specializes_of_eq (shear_z₀ G))
      (Over.kaehlerStalkMap (fst G G) (specializes_of_eq (fst_zΔ G)) ω) =
      Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ω :=
  (Over.kaehlerStalkMap_comp_of_eq (shear G) (fst G G) _ (shear_fst G) _ _ _ ω).symm

omit [IsAlgClosed k] in
lemma shear_pull_snd (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    Over.kaehlerStalkMap (shear G) (specializes_of_eq (shear_z₀ G))
      (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_zΔ G)) ω) =
      Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) ω :=
  (Over.kaehlerStalkMap_comp_of_eq (shear G) (snd G G) _ (shear_snd G) _ _ _ ω).symm

lemma top_le_span_shear :
    ⊤ ≤ Submodule.span ((G ⊗ G).left.presheaf.stalk (z₀ G)) (Set.range (Sum.elim
      (Over.kaehlerStalkMap (fst G G * snd G G) (specializes_of_eq (mul_z₀ G)) ∘
        basisAt G (genericPoint G.left))
      (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) ∘
        basisAt G (genericPoint G.left)))) := by
  have hΔ := Scheme.Hom.top_le_span_kaehlerStalkMap G.hom G.hom (G ⊗ G).hom (fst G G).left
    (snd G G).left (Over.w _) (Over.w _) (zΔ G)
    (essGenerates_stalkMap_pullback G.hom G.hom (zΔ G))
    (specializes_of_eq (fst_zΔ G)) (specializes_of_eq (fst_zΔ G).symm)
    (specializes_of_eq (snd_zΔ G)) (specializes_of_eq (snd_zΔ G).symm)
    (basisAt G (genericPoint G.left)) (basisAt G (genericPoint G.left))
  have : IsIso (shear G).left := (Over.forget _).map_isIso (shear G)
  have hs := Scheme.Hom.kaehlerStalkMap_surjective _ _ (shear G).left (Over.w _)
    (specializes_of_eq (shear_z₀ G))
    (Scheme.Hom.surjective_stalkMapOfSpecializes _ _ (specializes_of_eq (shear_z₀ G).symm))
  rintro v -
  obtain ⟨w, rfl⟩ := hs v
  have hw : w ∈ Submodule.span _ _ := hΔ trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i | i, rfl⟩
    · refine Submodule.subset_span ⟨Sum.inl i, ?_⟩
      simp only [Sum.elim_inl, Function.comp_apply]
      exact (shear_pull_fst G _).symm
    · refine Submodule.subset_span ⟨Sum.inr i, ?_⟩
      simp only [Sum.elim_inr, Function.comp_apply]
      exact (shear_pull_snd G _).symm
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

lemma θ_surjective : Function.Surjective (θ G) := by
  have key : ∀ v, red G v ∈ LinearMap.range (θ G) := by
    intro v
    have hv : v ∈ Submodule.span _ _ := top_le_span_shear G trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i | i, rfl⟩
      · exact ⟨_, (θ_apply G _).symm⟩
      · have := basis₀_apply G (Sum.inr i)
        simp only [family₀, Sum.elim_inr] at this
        rw [Sum.elim_inr, ← this, red_basis₀_inr]
        exact zero_mem _
    | zero => exact ⟨0, by rw [map_zero]; ext l; simp [red]⟩
    | add x y _ _ hx hy => rw [red_add]; exact add_mem hx hy
    | smul c x _ hx => rw [red_smul]; exact Submodule.smul_mem _ _ hx
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun _ (Fin (n G))).span_eq,
    Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  rw [Pi.basisFun_apply, ← red_basis₀_inl]
  exact key _

lemma θ_bijective : Function.Bijective (θ G) := by
  refine ⟨?_, θ_surjective G⟩
  have := (G.hom.free_finrank_kaehlerStalk (genericPoint G.left)).2.1
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_fin_fun]; rfl)).mpr
    (θ_surjective G)

section translation

variable {G} (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)

/-- The translation `x ↦ x * g`. -/
noncomputable abbrev τ : G ⟶ G := (translationIso g).hom

/-- The morphism `(x, y) ↦ (x, y * g)`. -/
noncomputable def T : G ⊗ G ⟶ G ⊗ G := lift (fst G G) (snd G G * (toUnit _ ≫ g))

omit [IsAlgClosed k] [IsAbelianVariety G] in
lemma T_fst : T g ≫ fst G G = fst G G := lift_fst _ _

omit [IsAlgClosed k] [IsAbelianVariety G] in
lemma T_snd : T g ≫ snd G G = snd G G ≫ τ g := by
  rw [T, lift_snd, τ, translationIso_hom, comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (snd G G ≫ toUnit G)]

omit [IsAlgClosed k] [IsAbelianVariety G] in
lemma T_mul : T g ≫ (fst G G * snd G G) = (fst G G * snd G G) ≫ τ g := by
  rw [comp_mul, T, lift_fst, lift_snd, τ, translationIso_hom, comp_mul, Category.comp_id,
    ← Category.assoc, toUnit_unique ((fst G G * snd G G) ≫ toUnit G), _root_.mul_assoc]

omit [IsAlgClosed k] in
lemma ι₂_T : ι₂ G ≫ T g = τ g ≫ ι₂ G := by
  rw [T, comp_lift, ι₂_fst, comp_mul, ι₂_snd, ι₂, comp_lift, τ, translationIso_hom, comp_one,
    Category.comp_id, ← Category.assoc, toUnit_unique (lift 1 (𝟙 G) ≫ toUnit (G ⊗ G))]

omit [IsAlgClosed k] in
lemma τ_ξ : (τ g).left (genericPoint G.left) = genericPoint G.left := by
  have : IsIso (τ g).left := (Over.forget _).map_isIso (τ g)
  exact (τ g).left.genericPoint_eq_of_isDominant

omit [IsAlgClosed k] in
lemma T_z₀ : (T g).left (z₀ G) = z₀ G := by
  rw [z₀, left_apply_of_comp_eq (ι₂_T g), ← left_apply_of_comp_eq (f := τ g) (g := ι₂ G) rfl,
    τ_ξ]

/-- The action of the translation by `g` on rational functions. -/
noncomputable abbrev τfun : G.left.presheaf.stalk (genericPoint G.left) →+*
    G.left.presheaf.stalk (genericPoint G.left) :=
  ((τ g).left.stalkMapOfSpecializes (specializes_of_eq (τ_ξ g))).hom

/-- The pullback of differentials of the function field along the translation by `g`. -/
noncomputable abbrev ρ : G.hom.KaehlerStalk (genericPoint G.left) →ₛₗ[τfun g]
    G.hom.KaehlerStalk (genericPoint G.left) :=
  Over.kaehlerStalkMap (τ g) (specializes_of_eq (τ_ξ g))

omit [IsAlgClosed k] in
lemma ι₂_stalkMap_T (c : (G ⊗ G).left.presheaf.stalk (z₀ G)) :
    ((ι₂ G).left.stalkMap (genericPoint G.left)).hom
      (((T g).left.stalkMapOfSpecializes (specializes_of_eq (T_z₀ g))).hom c) =
      τfun g (((ι₂ G).left.stalkMap (genericPoint G.left)).hom c) := by
  have e : (ι₂ G).left ≫ (T g).left = (τ g).left ≫ (ι₂ G).left := by
    rw [← Over.comp_left, ι₂_T, Over.comp_left]
  have h : ((ι₂ G).left ≫ (T g).left) (genericPoint G.left) ⤳ z₀ G :=
    specializes_of_eq (T_z₀ g)
  have e1 := Scheme.Hom.stalkMapOfSpecializes_comp (ι₂ G).left (T g).left (specializes_refl _)
    (specializes_of_eq (T_z₀ g)) h
  have e2 := Scheme.Hom.stalkMapOfSpecializes_comp (τ g).left (ι₂ G).left
    (specializes_of_eq (τ_ξ g)) (specializes_refl _) (e ▸ h)
  have e3 := Scheme.Hom.stalkMapOfSpecializes_congr e h
  rw [Scheme.Hom.stalkMapOfSpecializes_refl] at e1 e2
  rw [← CommRingCat.comp_apply, ← e1, e3, e2, CommRingCat.comp_apply]

lemma T_basis₀_inl (l : Fin (n G)) :
    Over.kaehlerStalkMap (T g) (specializes_of_eq (T_z₀ g)) (basis₀ G (Sum.inl l)) =
      basis₀ G (Sum.inl l) := by
  rw [basis₀_apply]
  exact (Over.kaehlerStalkMap_comp_of_eq (T g) (fst G G) (fst G G) (T_fst g) _ _ _ _).symm

lemma red_snd (w : G.hom.KaehlerStalk (genericPoint G.left)) :
    red G (Over.kaehlerStalkMap (snd G G) (specializes_of_eq (snd_z₀ G)) w) = 0 := by
  have hw : w ∈ Submodule.span _ _ := (basisAt G (genericPoint G.left)).mem_span w
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have := basis₀_apply G (Sum.inr i)
    simp only [family₀, Sum.elim_inr, Function.comp_apply] at this
    rw [← this, red_basis₀_inr]
  | zero => rw [map_zero, red_zero]
  | add x y _ _ hx hy => rw [map_add, red_add, hx, hy, add_zero]
  | smul c x _ hx => rw [LinearMap.map_smulₛₗ, red_smul, hx, smul_zero]

lemma red_T_basis₀_inr (i : Fin (n G)) :
    red G (Over.kaehlerStalkMap (T g) (specializes_of_eq (T_z₀ g)) (basis₀ G (Sum.inr i))) = 0 := by
  have hc : (T g ≫ snd G G).left (z₀ G) = genericPoint G.left := by
    rw [Over.comp_left, Scheme.Hom.comp_apply, T_z₀, snd_z₀]
  rw [basis₀_apply]
  have A := Over.kaehlerStalkMap_comp_of_eq (T g) (snd G G) (T g ≫ snd G G) rfl
    (specializes_of_eq (T_z₀ g)) (specializes_of_eq (snd_z₀ G)) (specializes_of_eq hc)
    (basisAt G (genericPoint G.left) i)
  have B := Over.kaehlerStalkMap_comp_of_eq (snd G G) (τ g) (T g ≫ snd G G) (T_snd g).symm
    (specializes_of_eq (snd_z₀ G)) (specializes_of_eq (τ_ξ g)) (specializes_of_eq hc)
    (basisAt G (genericPoint G.left) i)
  simp only [family₀, Sum.elim_inr, Function.comp_apply]
  rw [← A, B, red_snd]

lemma red_T (v : (G ⊗ G).hom.KaehlerStalk (z₀ G)) :
    red G (Over.kaehlerStalkMap (T g) (specializes_of_eq (T_z₀ g)) v) =
      fun l ↦ τfun g (red G v l) := by
  have hv : v ∈ Submodule.span _ _ := (basis₀ G).mem_span v
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i | i, rfl⟩ := hx
    · rw [T_basis₀_inl, red_basis₀_inl]
      ext l
      by_cases h : l = i
      · subst h; simp
      · simp [h]
    · rw [red_T_basis₀_inr, red_basis₀_inr]
      ext l
      simp
  | zero =>
    rw [map_zero, red_zero]
    ext l
    simp
  | add x y _ _ hx hy =>
    rw [map_add, red_add, hx, hy, red_add]
    ext l
    simp
  | smul c x _ hx =>
    rw [LinearMap.map_smulₛₗ, red_smul, hx, red_smul, ι₂_stalkMap_T]
    ext l
    simp

/-- `θ` intertwines the pullback along a translation with its action on coordinates. -/
lemma θ_ρ (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    θ G (ρ g ω) = fun l ↦ τfun g (θ G ω l) := by
  have hc : (T g ≫ (fst G G * snd G G)).left (z₀ G) = genericPoint G.left := by
    rw [Over.comp_left, Scheme.Hom.comp_apply, T_z₀, mul_z₀]
  have A := Over.kaehlerStalkMap_comp_of_eq (fst G G * snd G G) (τ g)
    (T g ≫ (fst G G * snd G G)) (T_mul g).symm (specializes_of_eq (mul_z₀ G))
    (specializes_of_eq (τ_ξ g)) (specializes_of_eq hc) ω
  have B := Over.kaehlerStalkMap_comp_of_eq (T g) (fst G G * snd G G)
    (T g ≫ (fst G G * snd G G)) rfl (specializes_of_eq (T_z₀ g)) (specializes_of_eq (mul_z₀ G))
    (specializes_of_eq hc) ω
  rw [θ_apply, θ_apply, ← A, B, red_T]

end translation

/-- A rational function on an abelian variety over an algebraically closed field that is
invariant under all translations is constant. -/
lemma exists_algebraMap_eq_of_forall_τfun_eq (f : G.left.presheaf.stalk (genericPoint G.left))
    (hf : ∀ g, τfun g f = f) :
    ∃ c : k, @algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) c = f := by
  have := LocallyOfFiniteType.jacobsonSpace G.hom
  obtain ⟨U, hξU, s, rfl⟩ := G.left.presheaf.exists_germ_eq f
  let V : (𝟙_ (Over (Spec (.of k))) ⟶ G) → G.left.Opens := fun g ↦ (τ g).left ⁻¹ᵁ U
  have hξV (g) : genericPoint G.left ∈ V g := by
    rw [Scheme.Hom.mem_preimage, τ_ξ]; exact hξU
  have hgerm (g) : G.left.presheaf.germ (V g) _ (hξV g) ((τ g).left.app U s) =
      G.left.presheaf.germ U _ hξU s := by
    have e := congrArg (fun φ ↦ φ.hom s)
      ((τ g).left.germ_stalkMapOfSpecializes (specializes_of_eq (τ_ξ g)) U hξU)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
    exact e.symm.trans (hf g)
  have hcover : ⊤ ≤ iSup V := by
    by_contra hne
    obtain ⟨x, -, hx⟩ := not_le_iff_exists_mem_notMem.mp hne
    obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (Z := ((iSup V : G.left.Opens) : Set _)ᶜ)
      ⟨x, hx⟩ (iSup V).isOpen.isClosed_compl.isLocallyClosed
    obtain ⟨u, hu, huc⟩ := nonempty_inter_closedPoints (Z := (U : Set G.left)) ⟨_, hξU⟩
      U.isOpen.isLocallyClosed
    replace hyc : IsClosed {y} := hyc
    replace huc : IsClosed {u} := huc
    let a : Spec (.of k) := IsLocalRing.closedPoint k
    let Py := Over.pointOfClosedPoint y hyc
    let Pu := Over.pointOfClosedPoint u huc
    have e : Py ≫ τ (Py⁻¹ * Pu) = Pu := by
      rw [τ, comp_translationIso_hom, mul_inv_cancel_left]
    have hyu : (τ (Py⁻¹ * Pu)).left y = u := by
      have := congrArg (fun φ ↦ φ.left a) e
      simp only [Over.comp_left, Scheme.Hom.comp_apply, Py, Pu,
        Over.pointOfClosedPoint_left_apply] at this
      exact this
    refine hy (TopologicalSpace.Opens.mem_iSup.mpr ⟨Py⁻¹ * Pu, ?_⟩)
    rw [Scheme.Hom.mem_preimage, hyu]; exact hu
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' G.left.sheaf V ⊤
    (fun g ↦ homOfLE le_top) hcover (fun g ↦ (τ g).left.app U s) (fun g h ↦ by
      refine germ_injective_of_isIntegral G.left (genericPoint G.left) (U := V g ⊓ V h)
        ⟨hξV g, hξV h⟩ ?_
      exact (TopCat.Presheaf.germ_res_apply G.left.presheaf _ _ _ _).trans ((hgerm g).trans
        ((hgerm h).symm.trans (TopCat.Presheaf.germ_res_apply G.left.presheaf _ _ _ _).symm)))
  have ht' : G.left.presheaf.germ ⊤ (genericPoint G.left) trivial t =
      G.left.presheaf.germ U _ hξU s := by
    rw [← hgerm 1, ← ht 1]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).symm
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom ((inv G.hom.appTop).hom t), ?_⟩
  have e : inv G.hom.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom ≫ (Scheme.ΓSpecIso (.of k)).inv ≫
      G.hom.appTop ≫ G.left.presheaf.germ ⊤ (genericPoint G.left) trivial =
      G.left.presheaf.germ ⊤ (genericPoint G.left) trivial := by
    simp
  exact (congrArg (fun φ ↦ φ.hom t) e).trans ht'

omit [IsAlgClosed k] in
lemma τfun_algebraMap (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (c : k) :
    τfun g (@algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) c) =
      @algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) c := by
  let := G.hom.stalkAlgebra (genericPoint G.left)
  let := (τfun g).toAlgebra
  have := G.hom.isScalarTower_stalkMapOfSpecializes G.hom (τ g).left (Over.w _)
    (specializes_of_eq (τ_ξ g))
  exact (IsScalarTower.algebraMap_apply k (G.left.presheaf.stalk (genericPoint G.left))
    (G.left.presheaf.stalk (genericPoint G.left)) c).symm

/-- The translation-invariant differentials of the function field of `G`: those `ω` with
`τ_g^* ω = ω` for all `k`-points `g`. -/
noncomputable def invariant : Submodule k (G.hom.KaehlerStalk (genericPoint G.left)) where
  carrier := {ω | ∀ g, ρ g ω = ω}
  add_mem' {a b} ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c ω hω g := by
    rw [Scheme.Hom.kaehlerStalk_smul_def, LinearMap.map_smulₛₗ, hω g, τfun_algebraMap]

/-- The `K`-linear isomorphism `θ : Ω[K⁄k] ≃ Kⁿ`. -/
noncomputable def θEquiv : G.hom.KaehlerStalk (genericPoint G.left) ≃ₗ[G.left.presheaf.stalk
    (genericPoint G.left)] (Fin (n G) → G.left.presheaf.stalk (genericPoint G.left)) :=
  LinearEquiv.ofBijective (θ G) (θ_bijective G)

lemma mem_invariant_iff (ω : G.hom.KaehlerStalk (genericPoint G.left)) :
    ω ∈ invariant G ↔ ∀ l, ∃ c : k,
      @algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) c = θ G ω l := by
  refine ⟨fun hω l ↦ exists_algebraMap_eq_of_forall_τfun_eq G _ fun g ↦ ?_, fun h g ↦ ?_⟩
  · have := congrFun (θ_ρ g ω) l
    rw [show ρ g ω = ω from hω g] at this
    exact this.symm
  · refine (θ_bijective G).1 ((θ_ρ g ω).trans (funext fun l ↦ ?_))
    obtain ⟨c, hc⟩ := h l
    rw [← hc, τfun_algebraMap]

/-- The `k`-linear map `kⁿ → Ω[K⁄k]`, `c ↦ θ⁻¹ c`. -/
noncomputable def ofConstants :
    (Fin (n G) → k) →ₗ[k] G.hom.KaehlerStalk (genericPoint G.left) where
  toFun c := (θEquiv G).symm fun l ↦
    @algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) (c l)
  map_add' a b := by
    rw [← map_add]; congr 1; ext l; simp
  map_smul' a c := by
    rw [RingHom.id_apply, Scheme.Hom.kaehlerStalk_smul_def, ← LinearEquiv.map_smul]
    congr 1; ext l; simp [map_mul]

lemma θ_ofConstants (c : Fin (n G) → k) (l : Fin (n G)) :
    θ G (ofConstants G c) l =
      @algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) (c l) := by
  exact congrFun ((θEquiv G).apply_symm_apply fun l ↦
    @algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left)) (c l)) l

lemma ofConstants_injective : Function.Injective (ofConstants G) := by
  intro a b h
  ext l
  have := congrFun (congrArg (θ G) h) l
  rw [θ_ofConstants, θ_ofConstants] at this
  exact (@algebraMap k _ _ _ (G.hom.stalkAlgebra (genericPoint G.left))).injective this

lemma range_ofConstants : LinearMap.range (ofConstants G) = invariant G := by
  ext ω
  rw [LinearMap.mem_range, mem_invariant_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, rfl⟩ l
    exact ⟨c l, (θ_ofConstants G c l).symm⟩
  · choose c hc using h
    refine ⟨c, (θ_bijective G).1 (funext fun l ↦ ?_)⟩
    rw [θ_ofConstants, hc]

/-- **Invariant differentials.** The translation-invariant differentials of the function field of
an abelian variety `G` over an algebraically closed field form a `k`-vector space of dimension
`dim G`. -/
theorem finrank_invariant :
    (Module.finrank k (invariant G) : WithBot ℕ∞) = topologicalKrullDim G.left := by
  rw [← range_ofConstants G, LinearMap.finrank_range_of_inj (ofConstants_injective G),
    Module.finrank_fin_fun, n_eq]

/-- The translation-invariant differentials contain a basis of `Ω[K⁄k]` over the function field
`K`. -/
theorem exists_basis_mem_invariant :
    ∃ b : Module.Basis (Fin (n G)) (G.left.presheaf.stalk (genericPoint G.left))
      (G.hom.KaehlerStalk (genericPoint G.left)), ∀ i, b i ∈ invariant G := by
  refine ⟨(Pi.basisFun _ _).map (θEquiv G).symm, fun i ↦ ?_⟩
  rw [← range_ofConstants G]
  refine ⟨Pi.single i 1, ?_⟩
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  refine congrArg (θEquiv G).symm (funext fun l ↦ ?_)
  by_cases h : l = i
  · subst h; simp
  · simp [h]

end InvariantDifferential

end AlgebraicGeometry

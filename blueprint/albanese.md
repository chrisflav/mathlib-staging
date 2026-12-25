# Blueprint: existence of the Albanese variety (after Serre)

Goal: a formal proof of the existence of the Albanese variety of a variety over an algebraically
closed field, following

> J.-P. Serre, *Morphismes universels et variétés d'Albanese*, Séminaire Claude Chevalley 4
> (1958–59), *Variétés de Picard*, exposé 10. Also exposé 11 (*Morphismes universels et
> différentielles de troisième espèce*) for the generalized version.

Refs: taxis #734.

**About the references.** The sandbox this blueprint was written in could not reach Numdam, so
Serre's text could not be checked line by line. References are given as exposé and section
(`E10 §n`) for the arguments as they are usually cited, and every one of them is marked
*(check)*. Page numbers are left out on purpose; Serre's exposés are paginated `10-01`, `10-02`,
…, and the pages should be filled in by someone with the text in front of them. The mathematics
in the dependency graph below does not depend on the exact numbering. Where the plan uses a proof
that differs from Serre's, or where Serre's proof is not certain, the entry says so.

Status legend: **mathlib** (with the declaration name), **staging** (in this repository),
**partly** (the main ingredients exist; a short corollary is missing), **missing**.
Size estimates are lines of Lean for the missing part, assuming current mathlib (Dec 2026).

---

## 0. Serre's setting and how it maps to mathlib

Serre works with varieties in Weil's sense (as in FAC: irreducible, reduced, separated
algebraic varieties over an algebraically closed field `k`, with the Zariski topology on
closed points), with *rational maps* between them and with algebraic groups in the sense of
Chevalley and Rosenlicht. In scheme language (which is what mathlib has):

| Serre | here |
|---|---|
| variety over `k` | `X : Over (Spec (.of k))` with `IsIntegral X.left`, `IsSeparated X.hom`, `LocallyOfFiniteType X.hom` (see below for `QuasiCompact`). No bundled `Variety` in mathlib. Over an algebraically closed field "integral" and "geometrically integral" agree. |
| point of `X` | `k`-point `Spec k ⟶ X` over `k`; equivalently a closed point: `AlgebraicGeometry.pointEquivClosedPoint` (mathlib). |
| rational map `X → Y` | `Scheme.RationalMap X.left Y.left` (`X ⤏ Y`) with `RationalMap.IsOver X.hom Y.hom` (mathlib). |
| domain of definition | `Scheme.RationalMap.domain` (mathlib); for reduced source and separated target a rational map is represented on it, `Scheme.RationalMap.toPartialMap` (mathlib, Stacks 0A1Y). |
| algebraic group | `G : Over (Spec (.of k))` with `GrpObj G` (internal group object; mathlib). |
| abelian variety | `IsAbelianVariety G` (staging): proper and geometrically integral. |

The choice `GrpObj` on `Over (Spec k)` is the one mathlib already uses for group schemes
(`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`,
`AlgebraicGeometry.smooth_of_grpObj`, `AlgebraicGeometry.hopfSpec`), so the plan reuses it.

Serre's varieties are also quasi-compact, but T below leaves `QuasiCompact` out: a rational map
only depends on its restriction to a dense (affine) open, so the statement for arbitrary `X`
follows from the quasi-compact case.

---

## 1. Definitions

**D1. Variety.** As in §0. *Status:* the predicates are in mathlib (`IsIntegral`,
`IsSeparated`, `LocallyOfFiniteType`, `GeometricallyIntegral`); no bundled structure. A bundled
`Variety k` is not needed for the main theorem and is deliberately not introduced yet.
*Ref:* E10 §1 (check); FAC for the notion.

**D2. Rational map over `k`.** *Status:* **mathlib** — `AlgebraicGeometry.Scheme.RationalMap`,
`Scheme.RationalMap.IsOver`, `Scheme.RationalMap.compHom`, `Scheme.RationalMap.comp`
(dominant first argument), `Scheme.RationalMap.domain`.

**D3. Group variety, abelian variety.** An abelian variety is a group variety that is complete
(proper). *Status:* **staging** — `AlgebraicGeometry.IsAbelianVariety`, on top of
mathlib's `GrpObj`. *Ref:* E10 §1 (check).

**D4. Translated homomorphism.** A morphism `h : A ⟶ B` of group varieties of the form
`h = φ + b` with `φ` a homomorphism and `b` a point of `B` (Serre's maps are "homomorphisms
up to translation"). *Status:* **staging** — `AlgebraicGeometry.IsTranslatedHom`,
using the group structure `CategoryTheory.Hom.monoid`/`CategoryTheory.Hom.group` on `A ⟶ B` and
`IsMonHom`. *Ref:* E10 §1 (check).

**D5. Universal morphism / Albanese map.** For a variety `X`, a rational map `α : X ⤏ A` to an
abelian variety is *universal* if every rational map `g : X ⤏ B` to an abelian variety factors
uniquely as `g = h ∘ α` with `h` a translated homomorphism. *Status:* **staging** —
`AlgebraicGeometry.IsAlbaneseMap`. *Ref:* E10 §1, general notion of "morphisme
universel" for a family of maps into commutative algebraic groups (check). Serre also defines
the variant with a base point (`α(x₀) = 0`, `h` a homomorphism); the two are equivalent once
every morphism of abelian varieties is known to be a translated homomorphism (L5), and this is
recorded as L13. D5 is only the right notion over an algebraically closed field, or when `X` has
a `k`-point: over a general field the universal object is a torsor under the Albanese variety
(`Alb¹`), e.g. for a genus one curve without rational points. This is why T assumes
`IsAlgClosed k`; the docstring of `IsAlbaneseMap` says so.

**D6. Abelian subvariety generated by a map.** For `f : X ⤏ A`, the smallest abelian
subvariety `⟨f(X) − f(X)⟩ ⊆ A` containing all differences `f(x) − f(y)`; `f` *generates* `A`
if it is all of `A`. *Status:* **staging** (L7c): `AlgebraicGeometry.Over.generated g` for a
morphism `g : U ⟶ A` from a geometrically integral scheme of finite type, and
`generated (Over.partialMapHom φ)` for a partial `k`-map `φ`, which only depends on the rational
map (`Over.range_generatedι_partialMapHom_eq`). "`g` generates `A`" is `Over.IsGenerating g`
(**staging**, stage 9). *Ref:* E10 §2 (check).

**D7. Picard variety and dual abelian variety.** Only needed on the Picard route (§4).
*Status:* **missing**. mathlib has the Picard group of a ring (`CommRing.Pic`,
`Mathlib/RingTheory/PicardGroup.lean`) and sheaves of modules on schemes
(`Mathlib/AlgebraicGeometry/Modules/`), but no invertible sheaves on schemes, no `Pic` of a
scheme, no Picard functor or scheme, no dual abelian variety.

---

## 2. Main theorem

**T (Serre, Albanese).** Let `k` be algebraically closed and `X` a variety over `k`. Then there is
an abelian variety `A` and a rational map `α : X ⤏ A` over `k` with `IsAlbaneseMap X A α`.
It is unique up to unique isomorphism (L12, **staging**: `IsAlbaneseMap.iso`,
`IsAlbaneseMap.existsUnique_iso`).

Precise Lean statement (all names exist in the staging library; the statement is not in the
library since it has no proof yet):

```lean
theorem AlgebraicGeometry.exists_isAlbaneseMap {k : Type u} [Field k] [IsAlgClosed k]
    (X : Over (Spec (.of k))) [IsIntegral X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType X.hom] :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (α : X.left.RationalMap A.left),
      IsAlbaneseMap X A α
```

*Ref:* E10 §3, "Théorème" on the existence of the Albanese variety (check numbering).

---

## 3. Lemmas and dependency graph

Each entry: statement — reference — dependencies — status — size of the missing part.

**L0. Smooth locus is dense.** `X` a variety over a perfect field: the smooth locus is a
dense open. — classical — — **mathlib**:
`AlgebraicGeometry.Scheme.Hom.dense_smoothLocus_of_perfectField`. Lets us replace `X` by a
smooth dense open `U`, since rational maps out of `X` and out of `U` are the same
(`Scheme.Opens.birational_of_dense` and the `PartialIso` API in
`Mathlib/AlgebraicGeometry/Birational/`). Glue lemma "rational maps from `X` = rational maps from
a dense open `U`, over `k`": **partly**, ~150.

**L1. Abelian varieties are commutative.** — E10 §1 (check); Mumford §4 — — **mathlib**:
`AlgebraicGeometry.isCommMonObj_of_isProper_of_geometricallyIntegral`; instance
`IsAbelianVariety.isCommMonObj` (**staging**).

**L2. Abelian varieties are smooth, integral and separated.** — **mathlib** +
**staging**: `AlgebraicGeometry.smooth_of_grpObj`; instances `IsAbelianVariety.smooth`,
`IsAbelianVariety.isIntegral`, `IsAbelianVariety.isSeparated`.

**L2'. Base change, products.** Base change of an abelian variety along `Spec L ⟶ Spec K` is
one: `IsAbelianVariety.pullback` (**staging**). The product `A ⊗ B` of two abelian varieties,
with mathlib's product group structure `GrpObj.tensorObj.instTensorObj`, is one: **staging** —
instance `IsAbelianVariety.tensorObj`, using `GeometricallyReduced.comp` and
`GeometricallyIntegral.comp` (**staging**; composition of geometrically reduced/integral
morphisms, under flatness and finite-type hypotheses that hold over a field). Being an abelian
variety is invariant under isomorphism: `IsAbelianVariety.of_iso` (**staging**).

**L3. Global functions on a proper variety are constant.** `X` proper and integral over `k`
algebraically closed: `Γ(X, 𝒪_X) = k`. — classical — — **staging**:
`AlgebraicGeometry.isIso_appTop_of_universallyClosed` (the structure map `k → Γ(X, ⊤)` is an
isomorphism; only `IsIntegral X` and `UniversallyClosed`, no finiteness, are needed, via mathlib's
`isIntegral_appTop_of_universallyClosed` and `IsAlgClosed.ringHom_bijective_of_isIntegral`), and
the consequence `AlgebraicGeometry.exists_eq_comp_of_universallyClosed_of_isAffine`: a morphism
from such `X` to an affine scheme factors through `X ⟶ Spec k`; the variant
`exists_section_eq_comp_of_universallyClosed_of_isAffine` for `k`-morphisms gives a `k`-point.
The integrality of `k → Γ(X, ⊤)` for universally closed `X` is
`AlgebraicGeometry.isIntegral_ΓSpecIso_inv_comp_appTop` (**staging**, over any base ring).
Not done: the version for geometrically integral `X` over an arbitrary field. There `Γ(X, 𝒪_X)`
is a finite field extension of `k` (mathlib), and showing that it is `k` needs, for example, flat
base change `Γ(X_{k̄}, 𝒪) = Γ(X, 𝒪) ⊗_k k̄`, which mathlib does not seem to have. T assumes `k`
algebraically closed, so it does not need this version.

**L4. Rigidity lemma.** `X` proper variety, `Y`, `Z` varieties, `f : X × Y ⟶ Z` with
`f(X × {y₀})` a point. Then `f` factors through the projection to `Y`. — Mumford, *Abelian
varieties*, §4; Serre uses the corresponding statement from the theory of abelian varieties
(Weil, Lang) (check) — L3, closedness of images of proper maps (mathlib: `IsProper`,
`UniversallyClosed`), points/closed points (mathlib: `pointEquivClosedPoint`,
`ext_of_apply_eq`) — **staging**, in `Over (Spec k)` with `X × Y = X ⊗ Y`, `k` algebraically
closed, `X` proper and geometrically integral, `Y` integral and locally of finite type, `Z`
separated and locally of finite type, and the hypothesis
`lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀` for `k`-points `y₀`, `z₀`:
`AlgebraicGeometry.eq_snd_comp_of_comp_eq_toUnit_comp` (`f(x, y) = f(x₀, y)` for any `k`-point
`x₀` of `X`) and `AlgebraicGeometry.exists_eq_snd_comp_of_comp_eq_toUnit_comp` (`f` factors
through `snd X Y`). Supporting lemma: `range_lift_id_toUnit_comp_left_eq_preimage` (the fibre of
`X ⊗ Y` over an `S`-point `y` is the image of `x ↦ (x, y)`, over any base scheme `S`). These are
exactly the hypotheses L5 needs for `f : A ⊗ A ⟶ B` with `A` an abelian variety and `B` a
separated group scheme locally of finite type.

**L5. Morphisms of abelian varieties are translated homomorphisms.** Every `h : A ⟶ B` is
`IsTranslatedHom h`; in particular a morphism sending `0 ↦ 0` is a homomorphism. — E10 §1
(check); Mumford §4 Cor. 1 — L4 (L1 for `homMulEquiv`) — **staging**, over an algebraically
closed field `k`, for `A` an abelian variety and `B` any separated group scheme locally of finite
type (not necessarily commutative): `AlgebraicGeometry.IsAbelianVariety.isMonHom_of_one_comp`
(rigidity applied to `(x, y) ↦ h(x + y) · h(y)⁻¹ · h(x)⁻¹`, as in Mumford),
`IsAbelianVariety.isMonHom_iff_one_comp`, `IsAbelianVariety.isTranslatedHom`. Consequences: for
commutative `B` the homomorphisms form a commutative group `IsAbelianVariety.homSubgroup A B`
(a subgroup of the commutative group `A ⟶ B`, mathlib's `CategoryTheory.Hom.commGroup`), and for
abelian varieties `A`, `B`, `IsAbelianVariety.homMulEquiv` identifies `A ⟶ B` with
`homSubgroup A B × B(k)`, `h ↦ (h − h(0), h(0))` (**staging**). The formal half does not need L5
and is **staging**: translated homomorphisms contain identities, homomorphisms, constant maps,
the projections of a product and the translations `AlgebraicGeometry.translationIso b`, and are
closed under composition and pairing (`IsTranslatedHom.id`, `.of_isMonHom`, `.const`, `.fst`,
`.snd`, `.translationIso_hom`, `.comp`, `.lift`).

**L6. Weil's extension theorem.** A rational map from a smooth variety to an abelian variety is
a morphism. — E10 §2 (check), citing Weil (*Variétés abéliennes et courbes algébriques*,
§II, Thm. 6) — L0, L7a, L7b — **missing**, ~4000–5000 (revised up, see L6b). Ingredients:
- **L6a.** A rational map from a normal variety to a proper variety is defined at every point
  of codimension 1 (valuative criterion at the DVR `𝒪_{X,x}`). mathlib has the valuative
  criterion (`AlgebraicGeometry.ValuativeCriterion`, `UniversallyClosed.eq_valuativeCriterion`)
  and normality of schemes (`Mathlib/AlgebraicGeometry/Normalization.lean`); missing: codim 1
  points of a normal noetherian scheme have DVR local rings (Serre's criterion R1), ~600.
- **L6b.** For a rational map from a smooth variety to a group variety the locus of
  indeterminacy is empty or of pure codimension 1 (Weil's argument with
  `(x, y) ↦ f(x) − f(y)` and the factoriality of regular local rings). mathlib has
  `IsRegularLocalRing` (`Mathlib/RingTheory/RegularLocalRing/Defs.lean`) but **not**
  "regular local rings are UFDs" (Auslander–Buchsbaum), not even "regular local rings are
  domains", and not Serre's homological characterisation of regularity, which
  Auslander–Buchsbaum needs (mathlib does have projective dimension). Revised estimate:
  ~3000–4000 for L6b together with the divisor argument (Weil divisors exist:
  `AlgebraicGeometry.AlgebraicCycle`, `IsWeilDivisor`); the earlier ~1500 was too optimistic.
- **Open question: is L6b needed for T?** T is stated for rational maps. Steps L7c–L11 can be
  run with rational maps and closures of images of rational maps, and route D (L8) only uses
  the codimension-1 statement L6a. As far as we can see, full Weil extension is needed only
  for statements about morphisms such as L14. If this holds up, T avoids L6b, the second most
  expensive node; this has to be checked against Serre's text before L6b is started.
- **L6c.** Extension from the domain of definition: once the domain is everything, the rational
  map comes from a morphism. — **staging**:
  `Scheme.RationalMap.exists_hom_toRationalMap_eq_iff`, `Scheme.RationalMap.toHom`,
  `Scheme.Hom.toRationalMap_injective` (morphisms from reduced to separated schemes are
  determined by their rational maps), `Scheme.Hom.domain_toRationalMap`.

**L7. Images and abelian subvarieties.**
- **L7a.** Images of morphisms of varieties are constructible (Chevalley) — **mathlib**
  (`Mathlib/RingTheory/Spectrum/Prime/Chevalley.lean`, scheme version in
  `Mathlib/AlgebraicGeometry/Morphisms/FinitePresentation.lean`).
- **L7b.** The image of a homomorphism of abelian varieties is an abelian subvariety (closed,
  since proper; reduced closed subgroup) — **staging**, over an arbitrary field `K`, in the new
  file `MathlibStaging/AlgebraicGeometry/Group/Image.lean`. For `φ : A ⟶ B` over `S`, the
  scheme-theoretic image as a scheme over `S` is `Over.image φ`, with the closed immersion
  `Over.imageι φ` and `Over.toImage φ` composing to `φ`. For a homomorphism `φ` of group schemes
  over `K`, `Over.image.grpObj` restricts the group law of `B` to the image, and `Over.imageι φ`,
  `Over.toImage φ` are homomorphisms. For a homomorphism of abelian varieties,
  `Over.image.isAbelianVariety` says that the image is an abelian variety; in particular it is
  proper and integral. Ingredients:
  1. Factoring through a closed immersion. If `p ≫ f` factors through a closed immersion `i` for
     a scheme-theoretically dominant `p`, then `i.ker ≤ f.ker`
     (`IsClosedImmersion.ker_le_ker_of_comp_eq`), so `f` factors through `i` by
     `IsClosedImmersion.lift`. This is the only factorisation criterion the construction uses.
     `Scheme.Hom.toImage` is scheme-theoretically dominant for quasi-compact morphisms
     (`Scheme.Hom.isSchemeTheoreticallyDominant_toImage`). The library also contains the
     criterion for reduced sources (`IsClosedImmersion.ker_le_ker_of_range_subset`: if the range
     of a quasi-compact morphism from a reduced scheme lies in the range of `i`, then
     `i.ker ≤ f.ker`), but L7b does not use it.
  2. Reducedness of `I ⊗ I` is **not needed**. Over a field every scheme is flat, so the base
     changes `toImage φ ▷ I` and `A ◁ toImage φ` are scheme-theoretically dominant (mathlib:
     `IsSchemeTheoreticallyDominant.of_isPullback`; whiskering in `Over S` is a base change:
     `Over.isPullback_whiskerRight_left`, `Over.isPullback_whiskerLeft_left`), and so is
     `toImage φ ⊗ toImage φ`. Hence the plan's step "reduced and locally of finite type over a
     perfect field implies geometrically reduced" is not used. That statement is still missing in
     mathlib.
  3. The group law: `(ι ⊗ ι) ≫ μ[B]` and `ι ≫ ι[B]` factor through `ι` by (1), as their
     precompositions with `toImage φ ⊗ toImage φ` and `toImage φ` equal `μ[A] ≫ φ` and
     `ι[A] ≫ φ`; the unit is `η[A] ≫ toImage φ`. The axioms hold because `ι` is a monomorphism
     (`GrpObj.ofMono`, mirror of `CategoryTheory/Monoidal/Cartesian/Grp.lean`). For a proper `φ`
     the range is closed, so `toImage φ` is surjective (`Scheme.Hom.surjective_toImage`, via
     `Scheme.Hom.range_imageι_of_isClosed`), and surjectivity is stable under base change, so
     `toImage φ ⊗ toImage φ` is surjective (`Over.surjective_toImage_tensorHom`). With (2) the
     group law needs only dominance, not surjectivity.
  4. `I` is an abelian variety: proper as a closed immersion into the proper `B`, and
     geometrically integral because over a field the target of a quasi-compact
     scheme-theoretically dominant morphism is geometrically reduced, irreducible, or integral if
     the source is (`GeometricallyReduced.of_isSchemeTheoreticallyDominant`,
     `GeometricallyIrreducible.of_isSchemeTheoreticallyDominant`,
     `GeometricallyIntegral.of_isSchemeTheoreticallyDominant`): the base change of
     `toImage φ` to any field is again scheme-theoretically dominant. So the plan's step
     "irreducible over a separably closed field implies geometrically irreducible" is not needed
     either (it is still missing in mathlib), and `K` need not be algebraically closed.
  Earlier ingredients: the image of a quasi-compact morphism from a reduced scheme is reduced
  (`Scheme.Hom.isReduced_image`, via `TopCat.Presheaf.isReduced_stalk` in the mirror of
  `AlgebraicGeometry/Properties.lean`), and its underlying set is the closure of the range
  (`Scheme.Hom.range_imageι`), so the range itself for a proper morphism
  (`Scheme.Hom.range_imageι_of_isClosed`).
- **L7c.** For `f : X ⤏ A`, the subvariety generated (D6) is the closure of the image of the
  rational map `X²ⁿ ⤏ A`, `(x_i, y_i) ↦ Σ f(x_i) − Σ f(y_i)` for `n ≥ dim A`; equivalently, if
  `f(x₀) = 0`, the closure of the image of `(f(X) ∪ −f(X))ⁿ` under addition. Since `f` is only a
  rational map, "image" means the closure of the image of a representative on a dense open. In
  particular it is an abelian subvariety. — E10 §2 (check); Lang, *Abelian varieties*, II §1 —
  L7a, L7b, L7d, L7e — **staging**, sorry-free, over any field, new file
  `AlgebraicGeometry/Group/Generated.lean`. For a morphism `g : U ⟶ A` over `k` from a
  geometrically integral scheme `U` of finite type over `k`:
  1. `Over.diffHom g : U ⊗ U ⟶ A` is `(x, y) ↦ g x − g y`, and `Over.sumDiffHom g n` is the
     morphism `Wₙ = (U ⊗ U)ⁿ⁺¹ ⟶ A`, `(x_i, y_i) ↦ Σ (g x_i − g y_i)`, written
     multiplicatively. The `Wₙ` are geometrically integral of finite type (products of such
     schemes are, over a field).
  2. Let `Zₙ` be the scheme-theoretic image of `sumDiffHom g n`. Its underlying set is an
     irreducible closed subset of `A` (`Over.imageIrreducibleCloseds`), and these increase
     (`Over.monotone_imageIrreducibleCloseds`): `sumDiffHom g n` factors through `Zₙ₊₁`
     because its precomposition with the scheme-theoretically dominant projection
     `Wₙ ⊗ U ⟶ Wₙ` does (diagonal in the last factor). By L7d(4) they stabilise; let
     `N = Over.generatedIndex g` be the first index with `Z_N = Z_{N+1}`. Before `N` the chain
     grows strictly, so its heights grow, and `N + dim Z₀ ≤ dim A`
     (`Over.generatedIndex_add_le`, hence `Over.generatedIndex_le`, via
     `IrreducibleCloseds.topologicalKrullDim_eq_height`, L7d(3)).
  3. `Over.generated g := Z_N`, with the closed immersion `Over.generatedι g`. The group law
     restricts to it (`Over.generated.grpObj`) without any reducedness of `Z_N ⊗ Z_N`, by
     repeated use of L7b(1): `sumDiffHom g (N + 1)` factors through `Z_N` (same underlying set,
     reduced source); so does `(z, x, y) ↦ z + g x − g y` on `Z_N ⊗ U ⊗ U` (precompose with
     the flat base change of `W_N ⟶ Z_N`), hence by induction `(z, w) ↦ z + sumDiffHom g m w` on
     `Z_N ⊗ Wₘ` for every `m`, hence the multiplication on `Z_N ⊗ Z_N` (precompose with
     `Z_N ◁ (W_N ⟶ Z_N)`). The inverse comes from swapping the pairs in `W_N`, the unit from
     the diagonal `U ⟶ W_N` and the scheme-theoretically dominant `U ⟶ Spec k`. `Z_N` is an
     abelian variety (`Over.generated.isAbelianVariety`), contains all `g x − g y`
     (`Over.range_diffHom_subset`), and is contained in every abelian subvariety that does
     (`Over.range_generatedι_subset`, via `Over.range_sumDiffHom_subset`); scheme-theoretically,
     `generatedι g` factors through the closed immersion of such an abelian subvariety
     (`Over.exists_comp_eq_generatedι`, stage 9).
  4. Precomposing `g` with a dominant morphism, e.g. restricting it to a nonempty open
     subscheme, does not change `generated g` (`Over.range_generatedι_comp`: the differences of
     the composite are dense). For a
     partial `k`-map `φ` from a geometrically integral `X` of finite type over `k`,
     `Over.partialMapHom φ` is `φ` as a morphism over `k` from its domain of definition, which
     is geometrically integral (`GeometricallyIntegral.comp_of_isOpenImmersion`, mirror
     `Geometrically/Integral.lean`); so `generated (partialMapHom φ)` is the abelian subvariety
     generated by the rational map of `φ`, and it only depends on that rational map
     (`Over.range_generatedι_partialMapHom_eq`).
  Taking the reduced induced closed subscheme of a closed subset `Z` with `Z + Z ⊆ Z` and
  `−Z ⊆ Z` instead would not work over an imperfect field: if `Z_{k̄}` is an abelian subvariety
  defined only over a purely inseparable extension, then `Z_red` is not geometrically reduced,
  `Z_red ×_k Z_red` is not reduced, and `μ` need not factor through it. Not done: a rational-map
  level definition (choosing a representative, e.g. `RationalMap.representative`), and the
  description of `generated g` as a single closure of an image of `X²ⁿ` for every `n ≥ dim A`
  (only `n = N` is used).
- **L7d. Dimension theory of varieties.** — **staging**, sorry-free. What mathlib has:
  `topologicalKrullDim`, `ringKrullDim`, `PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim`,
  Noether normalisation (`exists_integral_inj_algHom_of_fg`),
  `MvPolynomial.ringKrullDim_of_isNoetherianRing`, transcendence degree (`Algebra.trdeg`,
  `trdeg_add_eq`, `MvPolynomial.trdeg_of_isDomain`), going up and incomparability
  (`Ideal.exists_ltSeries_of_hasGoingUp`, `Ideal.IsIntegral.under_lt_under`). What was
  missing and is now in the staging library:
  1. Integral extensions (new file `RingTheory/KrullDimension/Integral.lean`):
     `ringKrullDim_le_of_isIntegral`; `ringKrullDim_le_of_hasGoingUp` for injective maps with
     going up, which lifts chains of primes by mathlib's `Ideal.exists_ltSeries_of_hasGoingUp`
     starting from a prime over a minimal prime; and so `ringKrullDim_eq_of_isIntegral` for
     injective integral maps (`Algebra.HasGoingUp.of_isIntegral`).
  2. Finitely generated algebras over a field `k` (new file
     `RingTheory/KrullDimension/FiniteType.lean`): universe-polymorphic `dim A = s` for a
     Noether normalisation `k[X₁, …, Xₛ] → A`
     (`Algebra.FiniteType.ringKrullDim_eq_of_injective_of_isIntegral`), so `A` has finite
     dimension (`Algebra.FiniteType.finiteRingKrullDim`); for domains
     `dim A = trdeg_k A` (`Algebra.FiniteType.ringKrullDim_eq_trdeg`); and
     `dim (A ⊗[k] B) = dim A + dim B` (`Algebra.FiniteType.ringKrullDim_tensorProduct`, using
     `Algebra.TensorProduct.isIntegral_map` in the `IntegralClosure/Algebra/Basic` mirror).
  3. Topology (mirror `Topology/KrullDimension.lean`, with helpers in the mirrors
     `Topology/Irreducible.lean` and `Topology/Sets/Closeds.lean`): the dimension of an
     irreducible closed subset is its height among irreducible closed subsets
     (`IrreducibleCloseds.topologicalKrullDim_eq_height`), so it is strictly monotone in finite
     dimension (`IrreducibleCloseds.topologicalKrullDim_lt_of_lt`); nested irreducible closed
     subsets of the same finite dimension are equal
     (`IrreducibleCloseds.eq_of_le_of_topologicalKrullDim_le`,
     `IsIrreducible.eq_univ_of_topologicalKrullDim_le`); ascending chains of irreducible closed
     subsets stabilise in finite dimension
     (`IrreducibleCloseds.wellFoundedGT_of_topologicalKrullDim_ne_top`); the dimension of a
     space is the supremum over an open cover (`topologicalKrullDim_eq_iSup_of_iSup_eq_top`).
  4. Schemes (new file `AlgebraicGeometry/Dimension.lean`), for `X` integral and locally of
     finite type over `k` with structure morphism `p`: an affine open has the dimension of its
     sections (`IsAffineOpen.topologicalKrullDim_eq`, any scheme); `dim X = trdeg_k k(X)`
     (`topologicalKrullDim_eq_trdeg`, and for nonempty affine opens
     `IsAffineOpen.ringKrullDim_eq_trdeg`, `IsAffineOpen.topologicalKrullDim_eq_trdeg`), and
     every nonempty affine open has dimension `dim X` (`topologicalKrullDim_eq_of_isAffineOpen`);
     `dim X` is finite (`topologicalKrullDim_ne_top`);
     an irreducible closed subset of dimension `dim X` is `X`
     (`eq_univ_of_topologicalKrullDim_le`); ascending chains of irreducible closed subsets
     stabilise (`wellFoundedGT_irreducibleCloseds`); a dominant morphism `X ⟶ Y` of such
     schemes over `k` has `dim Y ≤ dim X` (`topologicalKrullDim_le_of_isDominant`; the map
     `Γ(Y, V) ⟶ Γ(X, U)` is injective by `Scheme.Hom.appLE_injective_of_isDominant`, in the
     mirror `Morphisms/SchemeTheoreticallyDominant.lean`).
     The `k`-algebra structures on sections and on the function field are
     `Scheme.Hom.sectionsAlgebra` and `Scheme.Hom.functionFieldAlgebra`.
  5. Products (`AlgebraicGeometry/Dimension.lean`): for `X`, `Y` integral and locally of finite
     type over `k`, `dim (X ×_k Y) = dim X + dim Y` (`topologicalKrullDim_pullback`; the fibre
     product need not be integral). The dimension of a scheme is the supremum over an open cover
     (`Scheme.OpenCover.topologicalKrullDim_eq_iSup`); cover `X ×_k Y` by the fibre products
     `Uᵢ ×_k Vⱼ` of the affine covers (`Scheme.Pullback.openCoverOfLeftRight`); for nonempty
     affine `U`, `V`, `U ×_k V ≅ Spec (Γ(U) ⊗[k] Γ(V))` (`pullbackSpecIso`) has dimension
     `dim U + dim V` by (2) (`topologicalKrullDim_pullback_of_isAffine`), and a nonempty affine
     scheme openly immersed in `X` has dimension `dim X`
     (`topologicalKrullDim_eq_of_isOpenImmersion`). Pieces with an empty factor are empty and
     have dimension `⊥` (`topologicalKrullDim_eq_bot_of_isEmpty`), so they do not contribute.
  Still missing, not needed so far: dimension of fibres, and `dim Z < dim X` for proper closed
  subvarieties phrased via codimension.
- **L7e. Abelian subvarieties.** — **staging**, new file
  `AlgebraicGeometry/Group/AbelianSubvariety.lean`, over any field. Abelian subvarieties of `B`
  are represented by homomorphisms `φ : A ⟶ B` of abelian varieties, via their images (L7b).
  The range as an irreducible closed subset (`IsAbelianVariety.rangeIrreducibleCloseds`), with
  the dimension of the image (`IsAbelianVariety.topologicalKrullDim_image_eq`); the image of a
  homomorphism has at most the dimension of the source
  (`IsAbelianVariety.topologicalKrullDim_image_le`) and of the target
  (`IsAbelianVariety.topologicalKrullDim_image_le_target`); products have the sum of the
  dimensions (`IsAbelianVariety.topologicalKrullDim_tensorObj`, from L7d(5)); nested abelian
  subvarieties of the same
  dimension are equal (`IsAbelianVariety.range_eq_of_range_subset`); ascending chains stabilise
  (`IsAbelianVariety.exists_range_eq_of_monotone`). Sums: for homomorphisms `φᵢ : Aᵢ ⟶ B` to a
  commutative `B`, `IsAbelianVariety.sumHom φ₁ φ₂ : A₁ ⊗ A₂ ⟶ B`, `(x, y) ↦ φ₁ x * φ₂ y` (that is,
  `fst ≫ φ₁ * snd ≫ φ₂` in the monoid `A₁ ⊗ A₂ ⟶ B`, `IsAbelianVariety.sumHom_eq_mul`), is a
  homomorphism; its image is an abelian variety (L2', L7b) containing both ranges
  (`IsAbelianVariety.range_subset_range_sumHom_left`, `_right`), and it is the smallest such:
  if both ranges lie in the range of a homomorphism `ψ`, so does the range of the sum
  (`IsAbelianVariety.range_sumHom_subset`; each `φᵢ` factors through the image of `ψ` by
  `IsClosedImmersion.ker_le_ker_of_range_subset` and `Over.imageLift`, and the group law of the
  image is compatible with `Over.imageι ψ`).

**L8. Bound on dimensions.** There is `N(X)` such that `dim A ≤ N(X)` for every abelian variety
`A` generated by a rational map `X ⤏ A`. — E10 §3 (check). This is the heart of Serre's
existence proof and the step whose proof decides the route. Since stage 10 it is the **only**
geometric input still missing for morphisms: `Over.exists_isAlbaneseHom_iff` (**staging**) says
that `X` has an Albanese morphism exactly when this bound holds for morphisms `X ⟶ A`.
- **Route D (differentials).** Pull back invariant 1-forms: if `f` generates `A` and is
  separable, `f^* : H⁰(A, Ω¹) → Ω¹_{k(X)/k}` is injective. The image consists of
  differentials of the first kind (regular at every divisorial valuation of `k(X)/k`, because
  `f` is defined in codimension 1 on every normal model, L6a), and these form a
  finite-dimensional `k`-space depending only on `k(X)`; its dimension bounds `dim A`. In
  characteristic `p` an extra separability reduction is needed (e.g. Verschiebung on a
  supersingular elliptic curve is purely inseparable and kills the invariant differential),
  which Serre handles (check). The bound itself, `dim Alb(X) ≤ h⁰(Ω¹)`, holds in every
  characteristic (Igusa, *A fundamental inequality in the theory of Picard varieties*,
  Proc. Nat. Acad. Sci. USA 41 (1955), 317–320; TODO: check the precise reference), so route D
  is not limited to characteristic 0; only the separability step of the proof needs care.
  The detailed plan is below; total ~2900 lines plus the finiteness node D4.
- **Route P (Picard).** `f` generating `A` gives `Â = Pic⁰(A) → Pic(X̄)` with finite kernel
  for a normal projective model `X̄`, so `dim A ≤ dim Pic⁰(X̄)`. Needs D7, the theorem of the
  cube/square, duality — **missing**, well over 15000.
- **Route C (curves).** Bound by the genus of a curve `C ⊆ X` through general points, using
  Jacobians of curves. Needs Jacobians — **missing**, comparable to route P.

Route D is the one closest to what can be built on mathlib; it is still the largest single
step of the project.

*Route D in characteristic 0, for morphisms (the setting of T₀).* Let `k` be algebraically
closed of characteristic 0 and `g : X ⟶ B` generating, `d = dim B`. The argument:
1. `B` has `d` invariant 1-forms `ω₁, …, ω_d ∈ Ω¹(B)`, i.e. `μ^*ω = pr₁^*ω + pr₂^*ω`, whose
   values at the generic point form a `k(B)`-basis of `Ω[k(B)⁄k]`.
2. Pull them back to `X` and look at the generic point: `g^*ωᵢ ∈ Ω[k(X)⁄k]`. The map `g` is not
   dominant, so this needs forms on `B`, not only on `k(B)`: `g^*ω` is the image of `ω` in
   `Ω[𝒪_{B,g(ξ)}⁄k] → Ω[k(X)⁄k]`, `ξ` the generic point of `X`.
3. If `Σ cᵢ g^*ωᵢ = 0`, put `ω = Σ cᵢ ωᵢ`. Invariance gives
   `(sumDiffHom g N)^*ω = Σ (prᵢ^* g^*ω − prᵢ'^* g^*ω)` on `W = (X ⊗ X)ᴺ⁺¹`; the projections
   are dominant, so this vanishes at the generic point of `W`. `sumDiffHom g N` is dominant
   (`Over.IsGenerating.isDominant_sumDiffHom`, **staging**), and in characteristic 0 dominant
   morphisms pull back differentials of function fields injectively (D7 below, **staging**), so
   `ω` vanishes at the generic point of `B`, hence `c = 0`.
4. So `d ≤ dim_k V_X`, where `V_X ⊆ Ω[k(X)⁄k]` is the `k`-span of all `g^*ω`. For a morphism
   `g` defined on all of `X`, `g^*ω` comes from the global form `g^*ω ∈ Ω¹(X)`, so
   `V_X ⊆ image(Ω¹(X) → Ω[k(X)⁄k])`. If `X` is proper, `Ω¹(X)` is finite-dimensional (D4) and
   `N(X) = dim_k Ω¹(X)` works. For non-proper `X` one needs Serre's differentials of the first
   kind on a normal compactification, together with L6a; this is not part of the plan below.

Nodes, with what mathlib has (checked against mathlib master of 2026-12-21) and estimates for
the missing part:
- **D1. Global 1-forms `Ω¹(X) = Γ(X, Ω¹_{X/k})`.** *mathlib:* ring-level `KaehlerDifferential`
  (`Ω[S⁄R]`), `KaehlerDifferential.map`, localization (`KaehlerDifferential.isLocalizedModule`,
  `isLocalizedModule_map` in `RingTheory/Etale/Kaehler.lean`), base change
  (`tensorKaehlerEquiv`, `tensorKaehlerEquivOfFormallyEtale`), finiteness
  (`KaehlerDifferential.finite` for essentially finite type); sheaves of modules on schemes
  (`Scheme.Modules`, `tilde`, `SheafOfModules.IsQuasicoherent`, `IsFiniteType`,
  `IsLocallyFree`); the presheaf construction
  `PresheafOfModules.DifferentialsConstruction.relativeDifferentials'`. **Missing:** the sheaf
  `Ω¹_{X/S}` itself (nothing in `AlgebraicGeometry` uses Kähler differentials). Two designs:
  (a) the quasi-coherent sheaf `Ω_{X/S} : X.Modules`, glued from `tilde Ω[Γ(U)⁄Γ(V)]` or
  sheafified from `relativeDifferentials'`, ~800–1200, with coherence (finite type, from
  `KaehlerDifferential.finite`) another ~150; (b) a light version enough for L8: `Ω¹(X)` as
  compatible families `(ω_U ∈ Ω[Γ(X, U)⁄k])` over the affine opens, ~400. Recommended: (b)
  first, (a) when D4 needs the sheaf. *Staging (stage 11):* the stalk-level layer that both
  designs build on: `Ω[𝒪_{X,x}⁄k]` as `Scheme.Hom.KaehlerStalk` (with its `𝒪_{X,x}`- and
  `k`-module structures and universal derivation `Scheme.Hom.kaehlerStalkD`), the `k`-algebra
  structure `Scheme.Hom.stalkAlgebra` on stalks, and formal smoothness and essential finite type
  of stalks of smooth (resp. locally of finite type) schemes
  (`Scheme.Hom.formallySmooth_stalkAlgebra`, `Scheme.Hom.essFiniteType_stalkAlgebra`), all in
  `AlgebraicGeometry/Kaehler.lean`. The global forms themselves (D1(b)) are still **missing**; the
  natural light definition is the `k`-subspace of `Ω[k(X)⁄k]` of forms lying in the image of
  `Ω[𝒪_{X,x}⁄k]` for every `x`, which for smooth `X` is `Γ(X, Ω¹_{X/k})`.
- **D2. Pullback.** `g^* : Ω¹(Y) → Ω¹(X)` for `g` over `k`, functorial, and the map to the generic
  point `Ω¹(X) → Ω[k(X)⁄k]` through `Ω[𝒪_{X,x}⁄k]`, compatible with
  `Scheme.Hom.functionFieldMap` for dominant `g`. *mathlib:* only the ring-level maps.
  **Missing**, ~300 on top of D1(b). *Staging (stage 11):* the stalk-level pullback
  `Scheme.Hom.kaehlerStalkMap : Ω[𝒪_{Y,y}⁄k] → Ω[𝒪_{X,x}⁄k]` for `f : X ⟶ Y` over `k` and a
  specialization `f x ⤳ y` (semilinear over `Scheme.Hom.stalkMapOfSpecializes`, functorial:
  `kaehlerStalkMap_comp`, `kaehlerStalkMap_comp_of_eq`, `kaehlerStalkMap_id_apply`). Taking `x`
  generic and `y = f x` this is exactly the generic pullback `g^*` of step 2 for non-dominant `g`,
  on forms that are regular at `g(ξ)`.
- **D3. Products.** `Ω¹` of `X ⊗ Y` at the generic point is `pr₁^*Ω ⊕ pr₂^*Ω`, so that
  `μ^*ω = pr₁^*ω + pr₂^*ω` makes sense and can be pulled back along `lift`. *mathlib:* only base
  change; `Ω[A ⊗[k] B⁄k] ≅ (A ⊗ B) ⊗_A Ω[A⁄k] ⊕ (A ⊗ B) ⊗_B Ω[B⁄k]` is **missing** (~250);
  scheme level ~150. *Staging (stage 11), at the level of stalks and without the tensor product
  formula:* at every point `z` of a fibre product `X ×_k Y`, the stalk is generated up to
  localization by the two stalks it lies over (`essGenerates_stalkMap_pullback`, via the affine
  cover and `pullbackSpecIso`), hence `Ω[𝒪_z⁄k]` is spanned by pullbacks along the two
  projections (`Scheme.Hom.span_kaehlerStalkMap_eq_top`, and for bases at points inseparable
  from the projections of `z`, `Scheme.Hom.top_le_span_kaehlerStalkMap`). For smooth integral
  factors with integral product, counting ranks (D5 and `topologicalKrullDim_pullback`) turns
  these pullbacks into a basis.
- **D4. Finiteness.** `Γ(X, F)` is finite-dimensional for `F` coherent on `X` proper over `k`;
  only `F = Ω¹_{X/k}` is needed. *mathlib:* only `F = 𝒪_X`
  (`AlgebraicGeometry.finite_appTop_of_universallyClosed`, via the valuative criterion and
  integrality); coherent sheaves, sheaf cohomology of `Scheme.Modules` and Chow's lemma are
  absent. For `H⁰` only left exactness is used, so a dévissage needs no higher cohomology, but its
  base case (rank-one torsion-free sheaves on integral proper schemes) is a Riemann–Roch-type
  finiteness that is not available either; the standard proofs go through Čech cohomology of
  `𝒪(n)` on `ℙⁿ` and Chow's lemma. **Missing**, ~2500–4000; the largest node of route D, and
  of independent interest.
- **D5. Smooth group schemes: the cotangent space.** For `G` smooth over `k`, `e^*Ω_{G/k}` has
  dimension `dim G`. *mathlib:* `smooth_of_grpObj`, `SmoothOfRelativeDimension`,
  `IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential`,
  `Smooth.exists_span_eq_top_isStandardSmooth`; *staging (stage 10):* the generic version
  `dim_{k(X)} Ω[k(X)⁄k] = dim X` (`Scheme.Hom.finrank_kaehlerDifferential_functionField`).
  *Staging (stage 11):* at every point. For `X` integral and smooth over a perfect field,
  `Ω[𝒪_{X,x}⁄k]` is free of rank `dim X` for every `x`
  (`Scheme.Hom.free_kaehlerDifferential_stalk`, `Scheme.Hom.finrank_kaehlerDifferential_stalk`:
  the stalk is formally smooth and essentially of finite type, so `Ω` is finite projective over a
  local ring, hence free, and its rank is read off at the generic point), so its fibre
  `κ(x) ⊗ Ω[𝒪_{X,x}⁄k]` has dimension `dim X`
  (`Scheme.Hom.finrank_residueField_tensor_kaehlerDifferential_stalk`); at a `k`-point this is
  the cotangent space `e^*Ω_{G/k}`.
- **D6. Invariant differentials.** For a commutative smooth group scheme `G` over `k`, the
  invariant forms (`μ^*ω = pr₁^*ω + pr₂^*ω`) form a `k`-space of dimension `dim G` whose generic
  values are a `k(G)`-basis of `Ω[k(G)⁄k]`; via the shear isomorphism `(x, y) ↦ (x, xy)`,
  `Ω_{G/k} ≅ 𝒪_G ⊗ e^*Ω_{G/k}`. *mathlib:* nothing (Lie theory exists only for manifolds).
  *Staging (stage 11), for an abelian variety `G` over an algebraically closed field, with
  translation invariance by `k`-points* (new file `AlgebraicGeometry/Group/InvariantDifferential.lean`):
  the differentials `ω ∈ Ω[k(G)⁄k]` with `τ_g^*ω = ω` for every translation `τ_g : x ↦ x * g`
  (`InvariantDifferential.invariant`) form a `k`-space of dimension `dim G`
  (`InvariantDifferential.finrank_invariant`) containing a `k(G)`-basis of `Ω[k(G)⁄k]`
  (`InvariantDifferential.exists_basis_mem_invariant`). The proof avoids the sheaf `Ω_{G/k}` and
  works with stalks only. At `z₀ = (1, ξ)` (`ξ` the generic point), pullbacks of bases along the
  two projections form a basis of `Ω[𝒪_{G×G,z₀}⁄k]` (D3 and D5 above). The coordinates of
  `μ^*ω` along the first factor, reduced along `x ↦ (1, x)`, give a `k(G)`-linear map
  `θ : Ω[k(G)⁄k] → k(G)ⁿ`, "`ω` translated to the origin". It is bijective because the shear
  isomorphism `(x, y) ↦ (x * y, y)` maps `(ξ, ξ)` to `z₀` and turns the pullbacks along the two
  projections at `(ξ, ξ)` into `μ^*` and `pr₂^*`. It intertwines `τ_g^*` with `τ_g` acting on
  coordinates, because `μ ∘ (1 × τ_g) = τ_g ∘ μ`. Rational functions invariant under all
  translations are constant: they are regular on a translation-stable open, which contains every
  closed point, hence is everything, and `Γ(G, 𝒪) = k`. So the invariant differentials are
  `θ⁻¹(kⁿ)`. **Missing for L8:** (a) invariant differentials are regular at every point. They
  are regular on a dense open, and translation-stable, so this follows from the stalk API
  (~150). (b) The additive form `μ^*ω = pr₁^*ω + pr₂^*ω` at the generic point of `G × G`. It
  follows from (a) by restricting `μ^*ω − pr₁^*ω − pr₂^*ω` to the slices `{g} × G` and
  `G × {g}` and using D3 at the generic point (~250).
- **D7. Pullback along dominant morphisms in characteristic 0.** For a dominant `f : X ⟶ Y` of
  integral schemes locally of finite type over `k`, `Ω[k(Y)⁄k] → Ω[k(X)⁄k]` is injective. —
  **staging** (stage 10): `Scheme.Hom.functionField_kaehlerMap_injective` (new file
  `AlgebraicGeometry/Kaehler.lean`), from `KaehlerDifferential.map_injective_of_formallySmooth`
  and `KaehlerDifferential.mapBaseChange_injective_of_formallySmooth` (mirror
  `RingTheory/Kaehler/JacobiZariski.lean`; the Jacobi–Zariski sequence
  `H₁(L_{T/S}) → T ⊗ Ω[S⁄R] → Ω[T⁄R]`, mathlib's `Algebra.H1Cotangent.exact_δ_mapBaseChange`)
  and mathlib's `Algebra.FormallySmooth.of_perfectField`. Also staging: `Ω[L⁄k]` has a basis
  indexed by a separating transcendence basis
  (`AlgebraicIndependent.nonempty_basis_kaehlerDifferential`), so
  `dim_L Ω[L⁄k] = trdeg_k L` over a perfect field (`KaehlerDifferential.finrank_eq_trdeg`, mirror
  `RingTheory/Smooth/Field.lean`). In characteristic `p` this is where separability enters.
- **D8. Assembly.** Steps 1–4 above: `dim B ≤ dim_k V_X`, and for `X` proper
  `dim B ≤ dim_k Ω¹(X)`; then `Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le`.
  **Missing**, ~300 on top of D6 (a), (b).

*Smallest meaningful sub-targets.* (i) D5 + D6 alone: "the invariant 1-forms of a smooth
commutative group scheme over `k` form a space of dimension `dim G`", a classical theorem in its
own right. **Staging (stage 11)** for abelian varieties over an algebraically closed field (any
characteristic), as rational differentials invariant under translations by `k`-points; see D6.
(ii) L8 without D4, in the sharper form with `V_X`. The hypothesis "`Ω¹(X)` finite-dimensional"
of the first version of this plan only holds for proper `X` (already `Ω¹(𝔸¹) = k[x] dx`), so
the statement is phrased with the span of pulled-back invariant forms instead. Precisely: let
`k` be algebraically closed of characteristic 0, `X` an integral scheme locally of finite type
over `k`, and for a morphism `g : X ⟶ B` over `k` to an abelian variety let
`V(g) ⊆ Ω[k(X)⁄k]` be the `k`-span of the `g^*ω` (D2: pullback through `Ω[𝒪_{B,g(ξ)}⁄k]`,
which needs D6 (a)), `ω` invariant. Then

> if `g` generates `B`, `dim B ≤ dim_k V(g)`;

and with `V_X` the sum of the `V(g)` over all `g`, `dim B ≤ dim_k V_X` for all generating `g`.
Proof: steps 1–3 above, with step 1 from D6 (`exists_basis_mem_invariant` and (b)), step 3
from D7 (`Scheme.Hom.functionField_kaehlerMap_injective`) along the dominant
`sumDiffHom g N` (`Over.IsGenerating.isDominant_sumDiffHom`). No finiteness of `Ω¹(X)` is
used, so D4 is not needed. **Missing**: D6 (a), (b), the definition of `g^*` on invariant
forms, and D8 (~700 in total). (iii) *(ii) plus D4 gives L8 for proper `X`.* For `X` proper,
each `g^*ω` is the generic value of the global form `g^*ω ∈ Ω¹(X)`, so `V_X` lies in the image
of `Ω¹(X) → Ω[k(X)⁄k]`, which is finite-dimensional by D4. Hence `dim B ≤ dim_k Ω¹(X)` for every
generating `g`, which is L8 for morphisms. `Over.exists_isAlbaneseHom_iff` (**staging**) then
gives T for morphisms out of proper varieties in characteristic 0. For non-proper `X`, one needs
the finiteness of `V_X` itself, via differentials of the first kind on a normal compactification
together with L6a (step 4).

**L9. Products of universal candidates.** Given generating `fᵢ : X ⤏ Aᵢ` (`i = 1, 2`), the map
`(f₁, f₂) : X ⤏ A₁ × A₂` generates an abelian subvariety `B` projecting onto both. —
E10 §3 (check) — L2', L7c — **staging** (stage 9), over any field, for morphisms
`gᵢ : X ⟶ Aᵢ`, in `AlgebraicGeometry/Group/Generated.lean`:
- functoriality of generated subvarieties: for a homomorphism `φ : B ⟶ B'`, the subvariety
  generated by `g ≫ φ` is the image under `φ` of the one generated by `g`
  (`Over.range_generatedι_comp_hom`; `Over.sumDiffHom_comp`; `⊆` by minimality, `⊇` because `φ`
  maps the closure of the image of `sumDiffHom g N` into the closure of the image of
  `sumDiffHom (g ≫ φ) N`); in particular, if `g ≫ φ` generates `B'` then `φ` is surjective
  (`Over.IsGenerating.surjective_of_comp`);
- applied to the projections `A₁ × A₂ ⟶ Aᵢ`, the subvariety generated by `lift g₁ g₂` maps onto
  `A₁` if `g₁` generates `A₁` (`Over.IsGenerating.surjective_generatedι_lift_fst`, `_snd`);
- for a `k`-point `x₀` of `X`, `x ↦ g x − g x₀` is a morphism `Over.toGenerated g x₀` into the
  subvariety generated by `g`, and it generates it (`Over.isGenerating_toGenerated`).

**L10. Stabilisation.** Choose a generating `(A, α)` with `dim A` maximal (L8). For any other
generating `(A', f')`, the subvariety `B ⊆ A × A'` of L9 has `B → A` an isogeny; bounding the
degree of these isogenies (Serre: by a second maximality argument on the degree, using the
finiteness of kernels) and taking a maximal one gives `B ≅ A`, i.e. `f'` factors through `α`.
A concrete way to bound the degree: factor `Xⁿ ⤏ B → A` with `Xⁿ ⤏ A` dominant (L7c). Then
`k(B)` lies in the algebraic closure of `k(A)` inside `k(Xⁿ)`, which is a finite extension of
`k(A)` because `k(Xⁿ)` is finitely generated; its degree bounds `[k(B) : k(A)]` independently of
`B`. To be compared with Serre's text. —
E10 §3 (check) — L8, L9, isogenies (finite surjective homomorphisms, degree, kernel) —
**staging** (stage 10), conditional only on L8. The degree bound is the function-field argument
above, and it needs no separability, so it holds in every characteristic:
- *field theory* (mirror `FieldTheory/FinTrdeg.lean`): in a finitely generated extension `M / F`,
  the algebraic subextensions `L` have `[L : F] ≤ [M : F(y)]` for a transcendence basis `y`
  (`Algebra.EssFiniteType.exists_finrank_le`; any `L` with `[L : F]` finite is algebraic, and
  infinite extensions have `finrank` zero), because `F`-linearly independent elements of `L` stay
  linearly independent over `F(y)` (`AlgebraicIndependent.linearIndependent_adjoin`; this is the
  linear disjointness of `L` and `F(y)`, stated as such in
  `AlgebraicIndependent.linearDisjoint_adjoin`, proved by clearing denominators in `F[y]` and using
  that `y` stays algebraically independent over `L`, mathlib's
  `AlgebraicIndependent.extendScalars`);
- *schemes* (`AlgebraicGeometry/Degree.lean`): for a dominant `f : X ⟶ Y` of integral schemes
  over `k` with `X` locally of finite type, the degrees of the dominant `h : Z ⟶ Y` through
  which `f` factors by a dominant `X ⟶ Z` are bounded (`Scheme.Hom.exists_degree_le`);
- *abelian varieties* (`AlgClosed/Albanese.lean`): if the generated abelian varieties have
  dimension `≤ N`, then for generating `γ : X ⟶ C` and `q : C ⟶ A` with `γ ≫ q = α`, the
  morphism `sumDiffHom γ N` is dominant (`Over.IsGenerating.isDominant_sumDiffHom_of_le`, since
  `generatedIndex γ ≤ dim C ≤ N`) and `sumDiffHom γ N ≫ q = sumDiffHom α N`, so `deg q` is
  bounded in terms of `α` alone (`Over.exists_degree_le_of_forall_topologicalKrullDim_le`).
The second hypothesis of T₀ is therefore redundant. Characteristic `p` needs care in L10 only
for the comparison with Serre's argument, not for the bound.

*Isogeny facts needed by L10 (and T₀).* Working through the argument below, the kernel of an
isogeny is never used; only the degree is. With `deg f = [k(X) : k(Y)]` for a dominant morphism
`f : X ⟶ Y` of integral schemes (`Module.finrank`, so `0` for an infinite extension), the facts
used are:
- **I1.** Function fields are functorial for dominant morphisms (`f` maps the generic point to
  the generic point), compatibly with composition and with the `k`-algebra structures. —
  **staging**, mirror `AlgebraicGeometry/FunctionField.lean`:
  `Scheme.Hom.genericPoint_eq_of_isDominant`, `Scheme.Hom.functionFieldMap`,
  `Scheme.Hom.functionFieldMap_id`, `Scheme.Hom.functionFieldMap_comp`,
  `Scheme.Hom.germToFunctionField_functionFieldMap`.
- **I2.** Multiplicativity: `deg (f ≫ g) = deg f · deg g` (tower law), and `deg (𝟙 X) = 1`. —
  **staging**, new file `AlgebraicGeometry/Degree.lean`: `Scheme.Hom.degree`,
  `Scheme.Hom.degree_comp`, `Scheme.Hom.degree_id`, and `Scheme.Hom.degree_eq_one_iff` (degree
  one means the function field map is bijective).
- **I3.** Finiteness: a dominant morphism of integral schemes of finite type over `k` with
  `dim X ≤ dim Y` has `0 < deg f` (`k(X)/k(Y)` has transcendence degree `0`, so it is algebraic,
  and it is essentially of finite type, so it is finite). — **staging**:
  `Scheme.Hom.degree_pos`.
- **I4.** Degree one: over an algebraically closed field, a surjective homomorphism of abelian
  varieties of degree `1` is an isomorphism. Proof: an isomorphism of function fields spreads
  out to an inverse over a nonempty open `V ⊆ A`; the translates of `V` by `q(c)`, `c ∈ C(k)`,
  cover all closed points of `A` (since `q` is surjective on `k`-points), hence cover `A`
  (Jacobson), and `q` is an isomorphism over each of them because `q` commutes with the
  translations. Being an isomorphism is local on the target. — **staging**:
  `IsAbelianVariety.isIso_of_degree_eq_one` (new file `AlgebraicGeometry/AlgClosed/Isogeny.lean`);
  the spreading out is `Scheme.Hom.exists_isIso_morphismRestrict_of_bijective` (mirror
  `AlgebraicGeometry/SpreadingOut.lean`, for dominant morphisms of integral separated schemes
  locally of finite type over a base), surjectivity on `k`-points is
  `Over.exists_comp_eq_of_surjective` (mirror `AlgebraicGeometry/AlgClosed/Basic.lean`), and the
  translations are `translationIso_hom_comp`, `comp_translationIso_hom`.
"Isogeny" itself (surjective homomorphism of abelian varieties of the same dimension) does not
need to be a separate definition for T₀, and neither does the kernel.

The bounded-case argument (T₀), for morphisms `X ⟶ A` over an algebraically closed field and with
a base point `x₀ ∈ X(k)` (it exists since `X` is nonempty of finite type):
1. Among the generating morphisms `α : X ⟶ A` with `α(x₀) = 0` choose one with `dim A` maximal
   (bounded by hypothesis; the trivial abelian variety gives one generating morphism).
2. Fix such `(A₀, α₀)`. Among generating `α : X ⟶ A` with `α(x₀) = 0` and homomorphisms
   `p : A ⟶ A₀` with `α ≫ p = α₀`, choose one with `deg p` maximal (bounded by hypothesis;
   `(A₀, α₀, 𝟙)` has degree `1`, so the maximum is at least `1`).
3. Given `g : X ⟶ B` with `g(x₀) = 0`, let `C` be generated by `lift α g` (L9) and `γ : X ⟶ C` the
   induced map, which generates `C`; `q : C ⟶ A` the projection, so `γ ≫ q = α`. By L9 `q` and
   `p` are surjective, so `dim A₀ ≤ dim A ≤ dim C ≤ dim A₀` (the last by step 1), and
   `0 < deg q` (I3). By step 2, `deg q · deg p = deg (q ≫ p) ≤ deg p` (I2), so `deg q = 1` and
   `q` is an isomorphism (I4). Then `h = q⁻¹ ≫ (C ⟶ B)` is a homomorphism with `α ≫ h = g`.
4. For arbitrary `g`, apply 3 to `g - g(x₀)` and add the constant `g(x₀)`; uniqueness of the
   translated homomorphism `h` holds because `α` generates `A` (L7c): a homomorphism that is
   constant on `α(X)` kills `sumDiffHom α N`, whose image is dense in `A`.

**L11. Existence (T).** Combine L0, L6 (reduce to morphisms from the smooth locus), L5
(factorisations are translated homomorphisms), L10 (existence of the factorisation) and
L7c/L5 (uniqueness: two translated homomorphisms agreeing on a generating `α(X)` are equal). —
E10 §3 (check) — **missing** as stated (needs L6 and L8). The formal part is **staging** (stage 9)
as the bounded-case theorem T₀ for morphisms: `Over.exists_isAlbaneseHom` (new file
`AlgebraicGeometry/AlgClosed/Albanese.lean`), following the argument above, with uniqueness
`Over.IsGenerating.hom_ext` (`Generated.lean`; it does not need L5) and existence of a base point
`Over.nonempty_point`. Since stage 10 it needs only the bound on dimensions
(`Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le`), and that bound is necessary
(`Over.exists_isAlbaneseHom_iff`).

**L12. Uniqueness of the Albanese map.** Two Albanese maps `α : X ⤏ A`, `α' : X ⤏ A'` differ by
a unique isomorphism `A ≅ A'` which is a translated homomorphism. — E10 §1, generalities on
universal morphisms (check) — needs only: identities and compositions of translated
homomorphisms are translated homomorphisms, and `RationalMap.compHom` is compatible with
composition (mathlib: `Scheme.RationalMap.compHom`, `Scheme.Hom.toPartialMap_compHom` and related
lemmas) — **staging**: `IsAlbaneseMap.iso` (the isomorphism), `IsAlbaneseMap.existsUnique_iso`
(its uniqueness), `IsAlbaneseMap.isTranslatedHom_iso_hom`/`_inv`, `IsAlbaneseMap.compHom_iso_hom`,
and conversely `IsAlbaneseMap.of_iso` (composing with an isomorphism that is a translated
homomorphism in both directions gives an Albanese map). Supporting API: `IsAlbaneseMap.desc`
(the factorisation), `IsAlbaneseMap.eq_desc`, `IsAlbaneseMap.hom_ext`, and
`Scheme.RationalMap.compHom_id`, `Scheme.RationalMap.compHom_compHom` (**staging**). Purely
formal: **no geometric input**.

**L13. Pointed version.** With a base point `x₀ ∈ dom α`, normalising `α(x₀) = 0`, the
factorisations become homomorphisms. — E10 §1 (check) — L5, L12 — **staging**:
`AlgebraicGeometry.IsAlbaneseMap.isMonHom_desc` and `IsAlbaneseMap.existsUnique_isMonHom` (if
`α(x₀) = 0` then every `g : X ⤏ B` with `x₀ ∈ dom g` and `g(x₀) = 0` is `h ∘ α` for a unique
homomorphism `h`), and `IsAlbaneseMap.translate` (composing `α` with the translation by
`α(x₀)⁻¹` gives an Albanese map with `α(x₀) = 0`). Values of rational maps at points of the
domain: `Scheme.RationalMap.eval` with `Scheme.RationalMap.eval_compHom`,
`Scheme.PartialMap.eval_toRationalMap`, `Scheme.Hom.eval_toRationalMap` (**staging**; `X`
reduced and `Y` separated). Not done: the converse, that `α(x₀) = 0` together with the pointed
property makes `α` an Albanese map. It needs `x₀ ∈ dom g` for every `g : X ⤏ B`, which holds
when `X` is smooth by Weil's extension theorem (L6) but not in general.

**L14. Functoriality, Albanese of an abelian variety.** `Alb(A) = A` with `α = id`;
`X ↦ Alb(X)` is functorial for dominant rational maps. — E10 §3/§4 (check) — L5, L6, L12 —
**missing**, ~400. The statement for *morphisms* `A ⟶ B` in place of rational maps only needs
L5, not L6, and is T₁ below (**staging**).

**L15 (E10 §4, E11; not needed for T).** Duality `Alb(X) = Pic⁰(X̄)^∨` for normal projective
`X̄` (E10, check), generalized Albanese for commutative algebraic groups and differentials of
the third kind (E11). Out of scope for this project's first milestone.

---

## 4. Size and route

Rough total for T along route D: **15 000 – 25 000 lines** of new Lean on top of current
mathlib; along route P considerably more. The largest missing foundations, in order of size:

1. Kähler differentials on schemes, invariant differentials on group schemes and finiteness of
   `H⁰` of coherent sheaves on proper schemes (route D, nodes D1–D8 under L8, ~2900 plus
   ~2500–4000 for D4) — or the Picard scheme and duality (route P).
2. Weil's extension theorem, including "regular local rings are UFDs" (possibly avoidable for
   T, see the open question under L6).
3. Dimension theory of varieties and abelian subvarieties: **staging** (L7c, L7d, L7e) except
   for the dimension of fibres.
4. Isogenies and their degrees: the facts used by T₀ (I1–I4 under L10) and the bound on the
   degrees are **staging**.
5. Rigidity and its corollaries (comparatively small, mostly on top of existing mathlib).

**Shorter, formalisable intermediate targets** (each meaningful on its own):

- **T₀ (morphisms, smooth projective `X`, bounded case).** "If the abelian varieties generated
  by morphisms `X ⟶ A` have bounded dimension and the relevant isogeny degrees are bounded,
  then an Albanese map exists": isolates the formal and group-theoretic part (L9, L10, L11)
  from L8. Avoids both L6 and L8. **staging**: `AlgebraicGeometry.Over.exists_isAlbaneseHom`,
  over an algebraically closed field, for `X` geometrically integral of finite type (no
  smoothness or properness needed), with the hypotheses: (a) every `B` generated by a morphism
  `X ⟶ B` has `dim B ≤ n`; (b) for every generating `α : X ⟶ A` there is `d` with `deg q ≤ d`
  for all homomorphisms `q : C ⟶ A` with `γ ≫ q = α`, `γ : X ⟶ C` generating. The conclusion is
  `IsAlbaneseHom α` for some `α : X ⟶ A`. **T₀ is sharp** (stage 10, **staging**): (a) implies
  (b) (`Over.exists_degree_le_of_forall_topologicalKrullDim_le`, see L10), so
  `Over.exists_isAlbaneseHom_of_forall_topologicalKrullDim_le` needs only (a); and (a) holds
  whenever an Albanese morphism `a : X ⟶ Alb` exists (`IsAlbaneseHom.topologicalKrullDim_le`:
  a generating `g` factors as `a ≫ t` with `t` a surjective translated homomorphism,
  `IsAlbaneseHom.exists_surjective`), giving `Over.exists_isAlbaneseHom_iff`. The converse
  direction does not use that `K` is algebraically closed. A direct proof of (b) from an
  Albanese morphism, writing `γ = a ≫ t_γ` and comparing `deg q · deg t_γ = deg t_α`, does not
  work on its own: `t_γ : Alb ⟶ C` has degree `0` (an infinite extension) when
  `dim C < dim Alb`.
- **T₁ (Albanese of an abelian variety).** `IsAlbaneseMap` for `id : A ⟶ A` restricted to
  morphisms: needs only L3–L5, L12. First real theorem about the universal property.
  **staging**: `AlgebraicGeometry.IsAlbaneseHom` is the universal property of `IsAlbaneseMap`
  with morphisms in place of rational maps, and `AlgebraicGeometry.IsAlbaneseHom.id` says that
  `𝟙 A` has it, over an algebraically closed field. The rational-map version
  `IsAlbaneseMap A A (𝟙 A.left).toRationalMap` needs Weil's extension theorem L6.
- **T₂ (characteristic 0).** T for `char k = 0` along route D, where the separability issues of
  L8 and L10 disappear.

## 5. Proposed stages (each ends in sorry-free code)

1. **Foundations of abelian varieties and rational maps (done).** `IsAbelianVariety`
   with commutativity, smoothness, integrality, separatedness, base change;
   `IsTranslatedHom`, `IsAlbaneseMap`; morphisms are determined by and recovered from rational
   maps defined everywhere (L6c). Mirror files
   `MathlibStaging/AlgebraicGeometry/Group/Abelian.lean`,
   `MathlibStaging/AlgebraicGeometry/Birational/RationalMap.lean`.
2. **Formal universal property (L12, L2' products, formal half of L5) (done).** Translated
   homomorphisms are closed under composition and contain identities and homomorphisms;
   products of abelian varieties; uniqueness of Albanese maps up to unique isomorphism. No
   geometric input; new code in the mirror files above and in
   `MathlibStaging/AlgebraicGeometry/Geometrically/Reduced.lean`,
   `MathlibStaging/AlgebraicGeometry/Geometrically/Integral.lean`.
3. **Constant functions and rigidity (L3, L4) (done).** `Γ(X, 𝒪) = k` for proper varieties over
   an algebraically closed field, morphisms from proper varieties to affine ones are constant,
   rigidity lemma. New code in the mirror file
   `MathlibStaging/AlgebraicGeometry/AlgClosed/Basic.lean` and in the new file
   `MathlibStaging/AlgebraicGeometry/AlgClosed/Rigidity.lean`.
4. **Morphisms of abelian varieties (L5, T₁) (done).** Every morphism is a translated
   homomorphism; `Hom(A, B)` is an abelian group; the Albanese property of `id_A` for morphisms.
   New file `MathlibStaging/AlgebraicGeometry/AlgClosed/AbelianVariety.lean`; `IsAlbaneseHom` in
   `MathlibStaging/AlgebraicGeometry/Group/Abelian.lean`.
5. **Pointed universal property (L13) (done).** Evaluation of rational maps at points of their
   domain, translations of group schemes, and the pointed Albanese property; L5 for targets that
   are separated group schemes locally of finite type. Code in the mirror file
   `MathlibStaging/AlgebraicGeometry/Birational/RationalMap.lean`,
   `MathlibStaging/AlgebraicGeometry/Group/Abelian.lean` and
   `MathlibStaging/AlgebraicGeometry/AlgClosed/AbelianVariety.lean`.

   First ingredients of L7b in the mirror file
   `MathlibStaging/AlgebraicGeometry/IdealSheaf/Subscheme.lean`: reducedness and the underlying
   set of scheme-theoretic images.

6. **Images of homomorphisms (L7b) (done).** The image of a homomorphism of abelian varieties
   is an abelian variety, over any field. New file
   `MathlibStaging/AlgebraicGeometry/Group/Image.lean`; factorisation through closed immersions
   and geometric properties of scheme-theoretic images in mirror files under
   `MathlibStaging/AlgebraicGeometry/` (`IdealSheaf/Basic.lean`, `Morphisms/ClosedImmersion.lean`,
   `Morphisms/SchemeTheoreticallyDominant.lean`, `Morphisms/Proper.lean`,
   `Geometrically/{Reduced,Irreducible,Integral}.lean`) and under
   `MathlibStaging/CategoryTheory/Monoidal/Cartesian/` (`Grp.lean`, `Over.lean`).

7. **Dimension theory and abelian subvarieties (L7d, L7e) (done).** Krull dimension of integral
   extensions, of finitely generated algebras over a field (Noether normalisation, transcendence
   degree, tensor products), of irreducible closed subsets and open covers, and of integral
   schemes locally of finite type over a field; images, sums and ascending chains of abelian
   subvarieties. New files `MathlibStaging/RingTheory/KrullDimension/{Integral,FiniteType}.lean`,
   `MathlibStaging/AlgebraicGeometry/Dimension.lean`,
   `MathlibStaging/AlgebraicGeometry/Group/AbelianSubvariety.lean`; mirror files
   `MathlibStaging/Topology/{KrullDimension,Irreducible,Sets/Closeds}.lean`,
   `MathlibStaging/RingTheory/IntegralClosure/Algebra/Basic.lean`. Supporting instances
   (quasi-compactness and surjectivity of whiskerings and tensor products in `Over S`,
   properness of morphisms from proper to separated schemes, flatness of base changes over a
   field) moved to the mirrors `CategoryTheory/Monoidal/Cartesian/Over.lean`,
   `AlgebraicGeometry/Morphisms/{QuasiCompact,Proper,Flat}.lean` and
   `AlgebraicGeometry/PullbackCarrier.lean`.

8. **Products and generated abelian subvarieties (L7c, rest of L7d) (done).** Dimension of
   fibre products of varieties and of products of abelian varieties; the abelian subvariety
   generated by a morphism or a rational map, over any field. New file
   `MathlibStaging/AlgebraicGeometry/Group/Generated.lean`; additions to
   `MathlibStaging/AlgebraicGeometry/Dimension.lean` and
   `MathlibStaging/AlgebraicGeometry/Group/AbelianSubvariety.lean`, and to the mirrors
   `Topology/KrullDimension.lean`, `AlgebraicGeometry/Geometrically/Integral.lean`,
   `AlgebraicGeometry/Morphisms/{QuasiCompact,SchemeTheoreticallyDominant}.lean`.

9. **Products of candidates, isogeny degrees and the bounded case (L9, I1–I4, T₀) (done).**
   Functoriality of generated abelian subvarieties and products of generating morphisms; maps
   of function fields and degrees of dominant morphisms; birational morphisms are isomorphisms
   over a dense open; homomorphisms of abelian varieties of degree one are isomorphisms over an
   algebraically closed field; existence of Albanese morphisms under bounds on dimensions and
   degrees. New files `MathlibStaging/AlgebraicGeometry/Degree.lean`,
   `MathlibStaging/AlgebraicGeometry/AlgClosed/{Isogeny,Albanese}.lean`; mirror files
   `AlgebraicGeometry/{FunctionField,SpreadingOut,Restrict}.lean`; additions to
   `Group/{Generated,Abelian,AbelianSubvariety}.lean` and the mirrors
   `AlgClosed/Basic.lean`, `Geometrically/Integral.lean`.

10. **Sharpness of T₀, the degree bound, first differentials (L10, D7) (done).** Degrees of
    algebraic subextensions of finitely generated field extensions are bounded, hence so are the
    degrees of intermediate factors of a dominant morphism of varieties; bounded dimensions give
    bounded degrees, so an Albanese morphism exists if and only if the generated abelian
    varieties have bounded dimension. Kähler differentials: injectivity of the pullback along
    formally smooth extensions, bases of `Ω[L⁄k]` from separating transcendence bases, and the
    function-field versions for schemes. New files `MathlibStaging/AlgebraicGeometry/Kaehler.lean`;
    mirror files `FieldTheory/FinTrdeg.lean`, `RingTheory/Kaehler/JacobiZariski.lean`,
    `RingTheory/Smooth/Field.lean`; additions to `AlgebraicGeometry/Degree.lean`,
    `AlgClosed/Albanese.lean`, `Group/Generated.lean`.

11. **Differentials at points, invariant differentials (D2, D3, D5, D6 for sub-target (i))
    (done).** Kähler differentials of stalks over a field and their pullbacks along morphisms
    and specializations; freeness and rank of the differentials at every point of a smooth
    variety; stalks and differentials at points of fibre products; the translation-invariant
    differentials of an abelian variety over an algebraically closed field have dimension
    `dim G` and contain a basis over the function field. New file
    `MathlibStaging/AlgebraicGeometry/Group/InvariantDifferential.lean`; additions to
    `AlgebraicGeometry/Kaehler.lean` and the mirror `FieldTheory/FinTrdeg.lean` (linear
    disjointness form, degree bound without algebraicity), `Group/Generated.lean`.

Next: sub-target (ii) in characteristic 0 as stated under L8: D6 (a) regularity and (b) the
additive form of invariance, the pullback `g^*` of invariant forms, and D8; D4 (finiteness of `H⁰` of coherent sheaves on proper schemes) can be done in
parallel. Weil's extension theorem (L6) is only needed for rational maps and non-proper `X`.

## 6. Open points to settle with the original text

- Exact statement and numbering of Serre's existence theorem and of the dimension-bound lemma
  in E10 §3, and whether Serre's bound is via differentials (route D) or via the Picard variety
  of the earlier exposés of the seminar (route P). The plan above is written so that L8 is a
  single replaceable node.
- How Serre controls the isogeny degree in L10 in characteristic `p`. The function-field
  argument under L10 (staging) works in every characteristic, so this is now only a question of
  comparison.
- Whether T needs full Weil extension (L6b) at all, or only L6a (see under L6).
- Whether Serre states T for arbitrary varieties (rational maps) or for normal/complete ones;
  with L0 and L6 the rational-map version for arbitrary varieties follows from the smooth case.

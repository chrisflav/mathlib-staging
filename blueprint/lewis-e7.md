# Blueprint: Lewis's Hurwitz conjecture for the Coxeter group E₇

Goal: a machine-checked proof of Lewis's conjecture on reflection factorizations for the finite
Coxeter group of type E₇ (the Weyl group of E₇, order 2903040, 63 reflections in one conjugacy
class), continuing `blueprint/lewis-e6.md`, and an analysis for E₈.

**Status: done for E₇.** `CoxeterMatrix.E₇.lewisConjecture` proves the conjecture for every
Coxeter system of type E₇ (no `sorry`, no `native_decide`, standard axioms). For E₈ only the
count of reflection subgroups was carried out (§5).

Status legend: **staging** (in this repository, with the declaration name), **mathlib**,
**missing**.

---

## 0. Literature check

arXiv was checked again on 2027-01-01 (API searches for "reflection factorizations", "Hurwitz
action", "Lewis's conjecture", "Hurwitz" with "exceptional", and the papers of P. Wegener). No
preprint settles E₇ or E₈. The only new related preprint since `blueprint/lewis-e6.md` is
2611.23821 (Hurwitz equivalence in quandles of order at most four), which does not concern
reflection groups. Wegener's reduction (2609.27060, Theorem 2.5) is not carried out for the
exceptional types there.

---

## 1. Size analysis (Python, `scripts/lewis_e7/`)

E₇ is modelled as permutations of its 126 roots, integer vectors in the basis of simple roots
(`model.py`, Bourbaki numbering as `CoxeterMatrix.E₇`: edges 0–2, 1–3, 2–3, 3–4, 4–5, 5–6).
Reflection `k < 63` is the reflection along the positive root `k`. No table of the whole group is
built: elements are permutations, stored as `bytes` and multiplied with `bytes.translate`.

**S0. Reflection subgroups** (`subgroups.py`, 1 second). There are **107911** reflection
subgroups, in **47** conjugacy classes (with the trivial group), from `A₁` (63 conjugates,
normalizer of order 46080) to `A₇` (36), `D₆` (63), `D₆A₁` (63), `E₆` (28, normalizer 103680) and
`E₇`. Orbits of elements of each class representative `R` under its normalizer
(`canon.py`, 40 seconds, the largest being the 60 conjugacy classes of W(E₇)) give canonical
forms of keys up to conjugation, with conjugators.

**S1. Realizable keys up to conjugation** (`keys.py`, 50 seconds up to length 16). A *key* of a
tuple of reflections is (product, generated subgroup `H`, numbers of entries in each
`H`-class):

| length | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|---|---|
| orbits | 20 | 106 | 349 | 746 | 1304 | 2069 | 3112 |

**S2. Minimal keys** (`minimal.py`). A key is minimal if removing a pair gives no realizable key.
Up to length 20, there are **832** orbits of minimal keys, with **31460203** keys, of lengths
0–14 (none of lengths 15–20; Wegener's bound is `b + n = 14`):

| length | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| orbits | 1 | 1 | 3 | 6 | 17 | 34 | 77 | 122 | 167 | 154 | 125 | 67 | 39 | 12 | 7 |
| keys (10³) | 0 | 0.06 | 1.7 | 24.6 | 216 | 1163 | 3812 | 7474 | 8722 | 6192 | 2801 | 853 | 176 | 23 | 1.5 |

The 60 orbits with `H = W` are the 60 conjugacy classes of W(E₇). As for H₄ and E₆, no key
`(p, H, parities)` has two minimal count vectors, so no joins are needed.

**S3. Stabilizers** (`stabs.py`, 4 minutes). The stabilizers of the 832 orbits have 9885084
elements in total; three are the whole group (the empty tuple and two pair-free factorizations
generating W, of the products `1` and `-1`), the others have 1.2 · 10⁶ elements together (at most
103680, the normalizer of E₆).

**Comparison with E₆.** 832 orbits (E₆: 197), 31460203 transversal elements (407953), table of
52416 entries (7092).

---

## 2. Routes

**The orbit checker of E₆ does not scale.** `Hurwitz.OrbitCertificate` lists every orbit (the
transversal) to bound it from below, and the stabilizer elements. At the measured 6–10 ms per
transversal element (E₆), the 31.5 million transversal elements of E₇ need about 70 hours of
kernel time, and about 1 MB of memory per element in one check.

**(a) Stabilizer chains (chosen).** The checker needs, for each representative `w` with
invariants `x = (p, H, O)`, that every element of the stabilizer of `x` is in
`E = {a | conj a w ∼ₕ w}` (and that different representatives have non-conjugate invariants).
Instead of counting the orbit, the new checker bounds the stabilizer directly, by a stabilizer
chain on the roots (as in the Schreier–Sims algorithm). The group acts on the roots preserving
the inner products. An element of the stabilizer of `x` preserves the *colour* of a root `z`
(whether the reflection along `z` lies in `H` and in `O`, the inner products `⟨z, z⟩` and
`⟨z, p z⟩`, and a refinement: the sum over all roots `y` of a hash of the colour of `y` and
`⟨z, y⟩`). If it fixes the base roots `b₀, …, bᵢ₋₁`, it maps `bᵢ` to a root `y` with
`⟨y, pᵏ bⱼ⟩ = ⟨bᵢ, pᵏ bⱼ⟩` (`k = 0, 1`). Each such candidate is either the image of `bᵢ` under a
product of stabilizer generators fixing the earlier base points, or excluded by a small
*dead* subtree (a search, branching on images of further roots, in which every leaf has a root
without candidates). At the end the simple roots have no other candidates, so a stabilizing
element fixing the base centralizes the simple reflections; it is central, fixes a root, hence
is `1`. Distinct representatives have distinct *fingerprints* (the sum of a hash of the refined
colours over all roots), which are invariant under conjugation.

Measured in Python (`tree.py`, `stabs.py`, `fingerprint.py`): with the refined colours and
`k ∈ {0, 1}`, the chains are exact for all 832 representatives (the product of the numbers of
live candidates is the order of the stabilizer). There are 14221 candidate entries in total (13906 live and 315 dead; the number of entries
in the committed `HurwitzData*.lean`, and what `chains.py` reports), with only 312 nodes of dead
subtrees. The fingerprints of the 832 representatives are distinct. Without
the refinement the dead subtrees have about 11000 nodes. With only the simple roots as base,
about 40 % of the chains are not exact.

Kernel cost: the candidates of a level are one bit mask of 126 bits, the intersection of one
lookup per constraint; the refined colours need `126²` lookups of the inner product per
representative. Measured primitives (`decide +kernel`, this machine): about 50 µs for a lookup in
a packed table of 6 KB, about 25 µs for a multiplication of 128-bit numbers, about 300 µs for
`List.getD` on a list of 126 entries (so the checker walks lists instead). This gives an
estimate of 1–3 s per representative, i.e. 15–40 minutes for all 832, **without any orbit or
stabilizer element being listed**.

**(b) Wegener's reduction.** `Hurwitz.equiv_of_forall_count_le` reduces property (F) to class
counts `m ≤ b + n = 14`, given the normal form (NF) of Wegener's Lemma 2.2 (`GenPrefix`, via
Lewis–Reiner Cor. 1.4). For E₇ the bounded check is still property (F) for the same 832 orbits
of minimal keys of length at most 14. It needs the same stabilizer bounds and the same
separation of the representatives as route (a). So (b) can only save the table of braid words
(§4), and only if (NF) is proved without enumeration. That needs root system theory that is
not in mathlib: Coxeter elements of reflection subgroups, Hurwitz transitivity on their reduced
reflection factorizations (Deligne, Bessis) and the circuits of Lewis–Reiner. That is a large
formalization project. The table costs about as much kernel time as the chains, so (b) is not
cheaper.

---

## 3. Generic part

**G1. Stabilizer chain certificates**
(`MathlibStaging/GroupTheory/Hurwitz/ChainCertificate.lean`). A `Hurwitz.ChainCertificate.Data`
extends a `Hurwitz.OrbitCertificate.Data` (tables of `T`, subgroups, representatives with
stabilizer generators, table of braid words, all checked as there) by an invariant relation `val`
on the points with its masks `rm`, the points' reflections `rf`, the roots of the simple
generators `sroots` with words `rwords` showing transitivity, and for each representative a
`Chain` (branching order, levels of candidates with covering words or dead hints, fingerprint).
Main results, all for an arbitrary group `G` with `ρ : ℕ → G` and a faithful
`φ : G →* Perm (Fin d)`:

* `Data.val_pv`, `Data.rf_pv`: invariance under the group, from checks on the simple generators;
* `Data.col_pv`, `Data.refine_pv`, `Data.fingerprint_smul`: colours, refined colours and
  fingerprints are invariant under conjugation of the invariants;
* `Data.testBit_cmask`: stabilizing elements respect the candidate masks;
* `Data.dead_spec`: dead subtrees contain no stabilizing element;
* `Data.eq_one_of_fix`: a stabilizing element fixing the base is `1` (centralizes the simple
  generators, then transitivity and faithfulness);
* `Data.stabilizer_sub_of_chain`: the stabilizer of the invariants is contained in
  `equivStab w`;
* `Data.lewisConjecture`: soundness of the checker.

— new — **staging**.

---

## 4. E₇

**E1. The model** (`E7/ModelData.lean`, `E7/Model.lean`). The chain
`E₇ ⊃ D₆ ⊃ A₅ ⊃ A₃ × A₁ ⊃ A₃ ⊃ A₂ ⊃ A₁ ⊃ 1` of parabolic subgroups (indices 126, 32, 15, 2, 4,
3, 2), found as the cheapest chain with root labels by `chain.py`, with
`126 · 7 + 32 · 6 + 15 · 5 + 2 · 4 + 4 · 3 + 3 · 2 + 2 = 1177` coset certificates. The top level
is checked in eight kernel checks of at most 16 cosets (`NestedCosetModel.checkLevelHead`,
`checkCosets`, `checkLevel_eq`, `checkCosets_add`): in one check it needs more than 4 GB.
`CoxeterMatrix.E₇.finite`, `CoxeterMatrix.E₇.card_le` (at most 2903040 elements),
`CoxeterMatrix.E₇.perm_injective`. — **staging**.

**E2. Reflections** (`E7/Basic.lean`). As for E₆: the 63 reflections along a tree, with the
tables of their permutations of the 126 roots and of their conjugation.
`CoxeterMatrix.E₇.isReflection_iff`, `CoxeterMatrix.E₇.perm_refl`, `CoxeterMatrix.E₇.refl_cj`.
— **staging**.

**E3. The certificate** (`E7/HurwitzData*.lean`, `E7/TableData*.lean`, `E7/RootData.lean`,
`E7/Certificate.lean`), generated by `emit_hurwitz.py`:

* 142 subgroups with 4460 points, base roots `0, 1, 2, 4` for the orbit keys; large subgroups
  (such as W(A₇) and W(E₆)) list generators under which their point set is closed;
* 832 representatives (the orbits of minimal keys, lengths 0–14) with 7366 stabilizer
  generators and no transversal;
* 832 stabilizer chains with 14221 candidate entries, and distinct fingerprints;
* the inner products of the 126 roots (`valTab`, `rmTab`) and 126 words for the transitivity on
  the roots;
* a table of 52416 entries (832 representatives times 63 reflections) with braid words of
  11293223 moves in total (at most 15675 for one entry), in 209975 chunks.

`CoxeterMatrix.E₇.isModel`. — **staging**.

**E4. Kernel checks** (`E7/Subs.lean`, `E7/Global.lean`, `E7/Reps0.lean`–`E7/Reps14.lean`,
`E7/Rows0.lean`–`E7/Rows25.lean`, `E7/Lewis.lean`), generated by `emit_checks.py` and
`emit_global.py`. One `decide +kernel` theorem per subgroup, per representative (its stabilizer
chain) and per block of at most 32 entries of a row of the table. Build times (`lake build`,
one file at a time):

| module | CI (GitHub runner, 4 files in parallel) | sandbox (one at a time) | peak memory |
|---|---|---|---|
| `Model` | 82 s | 54 s | 2.6 GB |
| `Basic` | 13 s | 10 s | 1.5 GB |
| `Subs` (142 subgroups) | 108 s | 66 s | 3.7 GB |
| `Global` | 20 s | 12 s | 1.1 GB |
| `Reps0`–`Reps13` (58–59 representatives each) | 257–279 s each | 150–290 s each | 1.2–1.7 GB |
| `Reps14` (7 representatives) | 34 s | 25 s | 1.6 GB |
| `Rows0`–`Rows25` (18–43 rows each) | 80–218 s each | 68–247 s each | 1.5–2.6 GB |
| `Lewis`, `LewisExamples` | under 5 s | under 10 s | 1.0 GB |

The sandbox times were measured on a shared machine under load, so they vary by up to a factor
of 2. In the sandbox the `Reps` files took 42 minutes and the `Rows` files 59 minutes together;
all E₇ files together take about 1.8 hours of CPU time, against the estimate of 15–40 minutes for
the chains alone (§2): most of the time goes to the braid words of the table. The data files
(`HurwitzData*`, `TableData*`) take 2–6 s each. — **staging**.

**Theorem.** `CoxeterMatrix.E₇.lewisConjecture` and `CoxeterMatrix.E₇.hurwitzEquiv_iff`, for
every Coxeter system of type E₇, sorry-free, axioms pinned in `E7/LewisExamples.lean`.

---

## 5. E₈

Not done. The scripts support E₈ (`LEWIS_TYPE=E8` in `model.py`: 240 roots, 120 reflections,
order 696729600), but of the size analysis only S0 was run: there are **7591975** reflection
subgroups in **77** conjugacy classes (with the trivial group), found in 154 seconds; the script
then runs out of memory (3.5 GB) storing a conjugator for each of them. The keys, minimal keys,
stabilizers, chains and the table were not computed, and no Lean file for E₈ exists.

Measured growth from E₆ to E₇: the reflection subgroups grew by a factor of 21, the orbits of
minimal keys by 4.2, the table by 7.4 and the braid moves per entry by 3.9 (55 to 215). E₈ has 70
times as many reflection subgroups as E₇, 120 instead of 63 reflections and Wegener's bound
`b + n = 16`, so its certificate is expected to be much larger than that of E₇; its size was not
measured. Before S1 can run, the stored conjugators of the subgroups should be replaced by
canonical forms computed on demand. Routes:

- the chain checker of §3 carries over unchanged (it is generic in the group and the point set);
  the cost is dominated by the table of braid words;
- a shorter table needs better braid words (the searches in `solve.py`, `relax.py`,
  `improve.py` optimise only locally) or the normal form (NF) of Wegener's reduction proved
  without enumeration (§2 (b)).

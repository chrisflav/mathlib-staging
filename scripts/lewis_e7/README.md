# Certificate search for Lewis's conjecture in type E₇

These Python 3 scripts (standard library only, run with `python3 -I` from this directory)
found the data in `MathlibStaging/GroupTheory/Coxeter/E7/ModelData.lean`, `.../E7/HurwitzData*.lean`,
`.../E7/TableData*.lean`, `.../E7/RootData.lean` and `.../E7/Subs.lean`, and generated the files of
kernel checks `.../E7/Reps*.lean`, `.../E7/Rows*.lean`, `.../E7/Global.lean` and the check section of
`.../E7/Lewis.lean`. The Lean files check that data independently, so the scripts are not part of the
proof. Intermediate results are written as `.pkl` files next to the scripts (not committed). See
`blueprint/lewis-e7.md` for the mathematics; the scripts follow `scripts/lewis_e6` and
`scripts/lewis_h4`, with the stabilizer chain checker `Hurwitz.ChainCertificate` in place of
counting orbits.

## Where the certificate is

Unlike E₆ there is no `data/cert.json`. The assembled certificate (`cert.pkl`, the output of
`certificate.py`) is not committed, but everything in it is contained in the generated Lean data
files (about 20 MB in total), which are the committed form of the certificate: the
subgroups, representatives, stabilizer generators with braid words and chains in
`E7/HurwitzData*.lean`, the table of braid words in `E7/TableData*.lean`. Rerunning the
search from scratch is long: the table and stabilizer searches (steps 6–8) are split into many
invocations of at most about 8 minutes each, checkpointed to `.pkl` files (the `run_*.sh`
scripts repeat such invocations), and take many CPU hours in total; steps 1–5 are much shorter.
The total time was not recorded.

## Order of the scripts

Shared modules: `model.py` (E₇ as permutations of its 126 roots, Bourbaki numbering as in
`CoxeterMatrix.E₇`; `LEWIS_TYPE=E8` selects E₈), `common.py` (conjugation, braid moves, keys),
`canon.py` (canonical forms of keys under conjugation), `cosets.py`, `leancert.py` (a Python mirror
of the Lean checker `Hurwitz.ChainCertificate`), `tree.py` (backtrack trees of the stabilizer
chains), `twords.py` (shortest words in the reflections), `minimal_cache.py`.

1. `python3 -I subgroups.py`: the reflection subgroups and their conjugacy classes
   (`subgroups.pkl`).
2. `python3 -I keys.py 16`: the realizable keys (product, generated subgroup, class counts) of
   tuples of length at most 16 up to conjugation (`keys16.pkl`).
3. `python3 -I minimal.py 16`: the minimal keys, i.e. the orbits of pair-free tuples
   (`mins.pkl`).
4. `python3 -I reps.py`: representatives of the 832 orbits, closed under prefixes (`reps.pkl`).
   (`fingerprint.py` checks that the orbits have distinct conjugation invariants.)
5. `python3 -I stabs.py`: the stabilizers of the representatives (`stabs.pkl`), using `tree.py`;
   then `python3 -I chains.py`: their chains, as the Lean checker computes them (`chains.pkl`).
6. The table of braid words (`table.pkl`): `python3 -I solve.py` (direct entries and
   composition), then `python3 -I search.py SECONDS MAXN` for the missing entries (breadth-first
   search, repeated until the table is complete).
7. Stabilizer generators with braid words: `./run_stabgens.sh LO HI MAXN` (repeats
   `stabgens.py LO HI MAXN 420`, writes `stabgens_LO_HI.pkl`), then `./run_stabfix.sh LO HI`
   (repeats `stabfix.py`, writes `stabfix_LO_HI.pkl`) where the first search failed. The
   `stabfull.pkl` read by `certificate.py` (the simple reflections with braid words, for the
   representatives whose stabilizer is the whole group) is not written by any script here.
8. Shortening the table (optional, to make the kernel checks cheaper):
   `./run_improve.sh LO HI MAXN` (repeats `improve.py`, writes `improve_LO_HI.pkl`), then
   `python3 -I relax.py` (merges the improved entries and relaxes the table) and
   `python3 -I relax2.py SECONDS` (relaxation with a larger neighbourhood).
9. `python3 -I certificate.py`: assembles and simulates the checks of the certificate
   (`cert.pkl`).
10. `python3 -I chain.py` (which chain of parabolic subgroups is cheapest) and
    `python3 -I cosets.py`: the nested coset model `E₇ ⊃ D₆ ⊃ A₅ ⊃ A₃ × A₁ ⊃ A₃ ⊃ A₂ ⊃ A₁ ⊃ 1`
    (`cosets.pkl`); these depend only on the group and can be run at any point before step 11.
11. Emitting the Lean files (each deletes and rewrites the files it generates):
    * `python3 -I emit_model.py`: `E7/ModelData.lean`;
    * `python3 -I emit_hurwitz.py [REPS_PARTS ROWS_PARTS]`: `E7/HurwitzData*.lean`,
      `E7/TableData*.lean`, `E7/RootData.lean`;
    * `python3 -I emit_checks.py REPS_SECS ROWS_SECS`: `E7/Reps*.lean`, `E7/Rows*.lean` and the check
      section of `E7/Lewis.lean`; the two arguments are the estimated kernel time per file in
      seconds for the representative files and the row files;
    * `python3 -I emit_global.py`: `E7/Subs.lean` and `E7/Global.lean`.
12. `python3 -I split_rows.py`: splits each `E7/Rows{k}.lean` into two files of about equal cost
    and rewrites `E7/Lewis.lean`. Run it once after `emit_checks.py`: it works on the current Lean
    files, so running it a second time splits the files again (rerun `emit_checks.py` first to
    start over).

`lewis_template.lean` is the template of `E7/Lewis.lean`.

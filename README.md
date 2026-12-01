# The Anchored Ring: the Lean 4 proofs

[![Build](https://github.com/BartlettCJ/anchored-ring-lean-repository/actions/workflows/build.yml/badge.svg)](https://github.com/BartlettCJ/anchored-ring-lean-repository/actions/workflows/build.yml)

This repository is the formal proof that accompanies the paper

> Chris Bartlett, *The Anchored Ring: Least Supplies, Best Hosts and Random Arrangements*, working paper,
> version 1.0, 3 December 2026. DOI [10.5281/zenodo.24731159](https://doi.org/10.5281/zenodo.24731159).

It is the third paper of a series, after *One Ring to Host It All*
(DOI [10.5281/zenodo.23755207](https://doi.org/10.5281/zenodo.23755207)) and *Return of the Ring*
(DOI [10.5281/zenodo.24121981](https://doi.org/10.5281/zenodo.24121981)), whose Lean proof is at
[BartlettCJ/return-of-the-ring-lean](https://github.com/BartlettCJ/return-of-the-ring-lean).

## What is proved

**Proposition 24.1 of the paper.** Take a finite alphabet `Y` and natural-number quotas for nonempty words over
it. A host is a nonempty finite set of positions with a successor permutation and a letter at each position; an
occurrence of a word is counted at its starting position, also when the word goes round its circle more than once.
The recurrence of the paper gives a bound for every word.

```lean
theorem hierarchical_attainment (a : Quota Y) (H : ℕ)
    (cut : ∀ k, H < k → ∀ w, a k w = 0) (pos : ∃ k w, 0 < a k w) :
    ∃ A : Host Y, Meets A.toArrangement a ∧ ∀ x, A.count (letter x) = bound a H 0 (letter x)
```

When some quota is positive, one host meets every quota and has exactly the bound for every letter.
`hierarchical_lower` proves that every host meeting the quotas has at least the bound for every word, so this
inventory is the least in every coordinate; `hierarchical_zero` treats the case in which every quota is zero.
Row `k` of a quota holds the words of length `k+1`, and `H` bounds the rows with a positive quota.

**The least supply of Theorem 1.4.** For a map `f` on a finite set, `good_iff_occurs` proves that a start that is
good for `t` steps is an occurrence of the word `x, f x, …, f^t x`, and `orbit_descend` proves that on these
words the recurrence is the plain countdown of the paper at every level. Then

```lean
theorem least_supply_requirements (f : Y → Y) (D : Finset (Requirement Y)) (hD : D.Nonempty) :
    let E := plain f (exactQuota D) (D.sup Requirement.horizon + 1) 0
    (∃ A : Host Y, MeetsRequirements A.toArrangement f D ∧ ∀ x, A.count (letter x) = E x) ∧
    ∀ A : Host Y, MeetsRequirements A.toArrangement f D → ∀ x, E x ≤ A.count (letter x)
```

for every nonempty finite set of requirements, each a label, a duration and a positive number of good starts.

**Components of a finite map.** `Graph.componentData` builds the depth, cycle and period data of every weak
component of every finite map, and `Graph.component_normal_form` and `Graph.component_translation` apply to each
component the normal form behind the paper's proposition on the fewest productive walks (the exact transient
inventory and the least number of productive walks, when `T ≥ 1` and `depth + period ≤ T + 1` at every demanded
label) and the translation of the feasible inventories when whole periods are added to the duration.

`Check.lean` prints these statements and the axioms each depends on. All of them depend only on Lean's standard
axioms, `propext`, `Classical.choice` and `Quot.sound`. No file contains `sorry`.

## Contents

| Path | What it is |
|---|---|
| `AnchoredRing/Words.lean` | hosts, occurrence counts, the extension identities and the lower bound |
| `AnchoredRing/Attainment.lean` | the count tables, the successor permutation and attainment |
| `AnchoredRing/Countdown.lean` | good starts, orbit words, the plain countdown and the least supply |
| `AnchoredRing/Components.lean` | depth, period and the components of a finite map |
| `IndexedRing/` | the component normal form and the period translation |
| `AnchoredRing.lean`, `IndexedRing.lean` | the two libraries |
| `Check.lean` | prints the statements and the axioms they depend on |
| `lean-toolchain` | the Lean version, 4.19.0 |
| `lakefile.lean` | the project description; it names mathlib at one fixed commit |
| `lake-manifest.json` | the fixed commits of mathlib and of the libraries mathlib uses |
| `recorded_build.txt` | the build recorded for the paper, with what `Check.lean` printed |

Section 25.2 of the paper says exactly which of its results these files prove and which remain written proofs.
The files are the `lean/` folder of the archive on the paper's Zenodo record, apart from this README, which
replaces the archive's `README.txt`.

## Building

Install [elan](https://lean-lang.org), the Lean version manager. Then, in this folder:

```sh
lake exe cache get
lake build
```

The first command fetches mathlib at the fixed commit, with its compiled files; this is a download of several
gigabytes. The second compiles the project and `Check.lean`, which prints each statement and the axioms it
depends on.

## Licence

MIT; see `LICENSE`. Please cite the paper by its DOI; `CITATION.cff` gives the details.

# Weighted k-Server Beyond Uniform Metrics: Lean formalization

Lean 4.19.0 and Mathlib proofs of Theorems 1.1, 1.2 and 1.3 of the paper by Sajad Faghfoor Maghrebi
and Felix Zhang. The project is in `Weighted_Server_Formal/`, and its README maps each section of the
paper to the Lean files.

## Reverify

You need [elan](https://github.com/leanprover/elan), Git, internet access on the first run and about
5 GB of free disk. From the repository root, run:

```sh
cd Weighted_Server_Formal
sh review/Check.sh   # takes a few minutes
```

The script checks the file hashes, fetches the Mathlib cache and builds every module with warnings
treated as errors. It then rejects any `sorry` and any axiom other than `propext`, `Classical.choice`
and `Quot.sound` in the whole project, prints the main statements (compare them with
`review/Statements.txt`), checks that the key lemmas feed the main theorems and that none of them depends on the opening
example, and replays every declaration through the Lean kernel. The last line should read "Kernel
replay succeeded for 106 project modules and 2265 theorem declarations (including generated lemmas)."

Optional exact spot checks need only Python 3: `python3 review/SpotChecks.py` (compare with
`review/SpotChecks.txt`).

# Rank-one orthogonal trace minimization

This repository contains the Lean 4 proof of the mathematical reduction from Partition to orthogonal trace minimization with a rank-one linear term.

## Main theorem

[RankOne/Goal.lean](RankOne/Goal.lean) proves `RankOne.Goal.partition_iff_matrix`. For a list of at least two positive integer weights, there is a choice of signs with signed sum zero if and only if the constructed matrix optimization problem has optimum at most its threshold. The proof uses `RankOne.Instance.optimum` and `RankOne.Instance.tau`. The complexity analysis of the reduction is given in the paper.

## Reproduce the verification

With Git, Python 3, Bash, and [elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
lake exe cache get
bash verify.sh
```

The project uses Lean 4.24.0. The dependency revisions used in the verified build are pinned in `lake-manifest.json`. The script builds the project and checks the kernel-reported axioms for 202 declarations. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. The [GitHub Actions runs](https://github.com/cswindows2010-sudo/rankone-lean-verified/actions/workflows/lean.yml) record the build and axiom checks.

The 45 proof modules in `RankOne/`, the root import file `RankOne.lean`, the Lake configuration, the toolchain pin, and `verify.sh` are byte-identical to the verified development revision `8010c626637d442384f82ad8cba8d8925b866f16`.

# Rank-one orthogonal trace minimization

This repository contains a Lean 4 formalization of the mathematical reduction
from Partition to orthogonal trace minimization with a rank-one linear term.

## Main theorem

[RankOne/Goal.lean](RankOne/Goal.lean) proves
`RankOne.Goal.theorem_1_1_reduction`. The constructed matrices are rational
and diagonal, each diagonal has pairwise distinct entries, the two rational
vectors are nonzero, and their outer product has rank one. The theorem also
proves that a partition exists if and only if the attained optimum is at most
the rational threshold. The paper cites the previously verified
[`RankOne.Goal.partition_iff_matrix`](https://github.com/cswindows2010-sudo/rankone-lean-verified/blob/c741b3518946a913fc6d20e9ab71fc01e6e20cb6/RankOne/Goal.lean).

## Paper correspondence

| Paper result | Lean declaration (under `RankOne`) | File | Status |
| --- | --- | --- | --- |
| Theorem 1.1 | `Goal.theorem_1_1_reduction`, `Goal.partition_iff_matrix` | [Goal.lean](RankOne/Goal.lean) | Formalized for the mathematical reduction and data conditions |
| Corollary 1.2 | `Forms.entry_one_iff_fixed`, `Forms.fixed_entry_minimum` | [Forms.lean](RankOne/Forms.lean) | Formalized for the feasible sets and objective minimum |
| Corollary 1.3 | `FixedOnes.rationalReflection_spec`, `FixedOnes.fixed_ones_minimum` | [FixedOnes.lean](RankOne/FixedOnes.lean) | Formalized for the rational reflection and objective minimum |
| Lemma 3.1 | `SOSPolynomial.sos_identity`, `SOSPolynomial.nonconstant_gap`, `Clusters.lambda_constant` | [SOSPolynomial.lean](RankOne/SOSPolynomial.lean), [Clusters.lean](RankOne/Clusters.lean) | Formalized |
| Proposition 3.2 | `LockExternal.locking` | [LockExternal.lean](RankOne/LockExternal.lean) | Formalized |
| Lemma 3.3 | `Clusters.partial_fraction` | [Clusters.lean](RankOne/Clusters.lean) | Formalized |
| Proposition 3.4 | `NearField.intercluster` | [NearField.lean](RankOne/NearField.lean) | Formalized |
| Proposition 3.5 | `FirstReduction.partition_gap` | [FirstReduction.lean](RankOne/FirstReduction.lean) | Formalized |
| Lemma 4.1 | `Template.template_endpoints`, `Template.template_distance_bound` | [Template.lean](RankOne/Template.lean) | Formalized |
| Proposition 4.2 | `Goal.block_approximation` | [Goal.lean](RankOne/Goal.lean) | Formalized |
| Proposition 4.3 | `Goal.energy_approximation` | [Goal.lean](RankOne/Goal.lean) | Formalized |
| Lemma 6.1 | `Padding.padding_minimum` | [Padding.lean](RankOne/Padding.lean) | Formalized using the equivalent semidefinite spectral bounds |
| Remark 6.2 | `FixedOnes.nonnegative_shift_identity` | [FixedOnes.lean](RankOne/FixedOnes.lean) | Formalized for the trace identity |
| Appendix A, (A.5) | `Goal.corrected_minimum_approximation` | [Goal.lean](RankOne/Goal.lean) | Formalized |
| Lemma B.1 | `RationalData.rational_sign_data`, `BitLength.sign_data_polynomial_bits` | [RationalData.lean](RankOne/RationalData.lean), [BitLength.lean](RankOne/BitLength.lean) | Rationality and polynomial bit lengths formalized. Running time is proved in the paper. |
| Lemma B.2 | `RationalData.rational_outputs`, `BitLength.matrix_data_polynomial_bits` | [RationalData.lean](RankOne/RationalData.lean), [BitLength.lean](RankOne/BitLength.lean) | Rationality and polynomial bit lengths formalized. Running time is proved in the paper. |

Appendix B's two bit-length theorems bound the reduced numerators and
denominators by fixed polynomials in the binary length of the input.
The computational running-time proofs and complexity-theoretic
NP-hardness conclusions are supplied by the paper.

## Reproduce the verification

With Git, Python 3, Bash, and elan installed, run the following commands from
the repository root.

```sh
lake exe cache get
bash verify.sh
```

The project uses Lean 4.24.0. Dependency revisions are pinned in
`lake-manifest.json`. The script builds the project and checks the
kernel-reported axioms of all audited declarations. It allows `propext`,
`Classical.choice`, and `Quot.sound`.
[GitHub Actions runs](https://github.com/cswindows2010-sudo/rankone-lean-verified/actions/workflows/lean.yml)
record the build and axiom checks.

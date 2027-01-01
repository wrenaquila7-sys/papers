# Lean sources for Appendix B

## Checks for this note

Use Lean 4.36.0 with a compiled Mathlib on `LEAN_PATH`. The reference environment is [Goldbach Proofs at 14b0f710](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/14b0f710e77dc398e55ef3aeed80fc3851b47cf3/lean) with [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the directory with `main.tex` run

```bash
nice -n 10 bash formal/check.sh
```

The five files import only Mathlib and one another. The script prints the object directory. [checks.txt](checks.txt) records the version and reported axiom dependencies.

| File | Coverage |
|---|---|
| [WalkCore](WalkCore.lean) | Kernel and bounded tests from [BatchWalkBarrier](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/14b0f710e77dc398e55ef3aeed80fc3851b47cf3/lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount/BatchWalkBarrier.lean), first four complete sections with reduced imports. |
| [Clip](Clip.lean) | The two bounded tests imply the correlation inequality. |
| [CapTransfer](CapTransfer.lean) | Polynomial approximation after clipping at the domination constant. |
| [Gate](Gate.lean) | `AdjacentPair.Walk.Kernel.clipped_obstruction` chooses the test degree before the fine walk level. |
| [Margins](Margins.lean) | `PowerCheck` verifies the short comparison, range implications, geometric powers and scale inequalities. This uses projections of the original records. The series estimate and the surrounding proof are outside the file. |

## Earlier conditional results

[precursor](precursor/) contains the 29 December sources used for the paper transfer. [Stated](precursor/Stated.lean), [Results](precursor/Results.lean), [Structure](precursor/Structure.lean), [Simultaneous](precursor/Simultaneous.lean) and [Trial](precursor/Trial.lean) specify the earlier conclusions. The saved [audit](precursor/audit.txt) is from the earlier build. It checks the transitive declarations of `NinthRoot.all_results` and `NinthRoot.trial_11087` for independence from `Main`, `New` and `Lib`. The [Pinned](precursor/Pinned.lean) variant separately imports `Main`. The paper assumes Dirichlet GRH.

These older sources additionally require the compiled imports of the pinned [Goldbach directory](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/14b0f710e77dc398e55ef3aeed80fc3851b47cf3/lean/Conjectures/Goldbach/LinnikAdjacentBinaryExceptionCount), the [twisted prime modules](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/14b0f710e77dc398e55ef3aeed80fc3851b47cf3/lean/Conjectures/EmberEdisonNumberTheory) and `Statements` from the [imported GRH project](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/14b0f710e77dc398e55ef3aeed80fc3851b47cf3/lean/Migrated/lsernau/grh-lean/grh_show_term). With these external dependencies on `LEAN_PATH`, one build order from `formal/precursor` is

```bash
set -eu
out=$(mktemp -d "$PWD/build.XXXXXXXX")
export LEAN_PATH="$out:$LEAN_PATH"
for name in Global AllFailures Isolated PrefixOfGRH CheckStages Translation \
            Endpoint Chamber Approx Thin Edges Prices Cost Total Half LongQuant \
            OrdinaryQuant Peak Structure Energy ManyGate Windows ManyQuant \
            Simultaneous Trial Stated Results
do
    nice -n 10 lean -j1 --tstack=400000 -DmaxRecDepth=10000 -o "$out/$name.olean" "$name.lean"
done
```

To rerun the earlier audit, the optional remaining modules in order are `WalkAll Pinned Audit`, requiring the compiled `Main` of the same GRH project. The five-file check above is separate and does not build this tree. In particular neither tree proves the amended arithmetic proposition or checks either integral calculation.

## Attribution

The source revision used here is `14b0f710e77dc398e55ef3aeed80fc3851b47cf3` of CGandGameEngineLearner/goldbach-proofs, including the contribution by GaP-Official. See [Apache License 2.0](APACHE-2.0.txt). The source comments identify adaptations, including the changes of cutoffs and hypotheses in the precursor and the reduced records and imports in this note.

The [prefix reduction](precursor/PrefixOfGRH.lean) adapts the Goldbach Frontier twisted-sum sources to take primitive Dirichlet GRH as a hypothesis. Copyright 2026 the Goldbach Frontier authors, including Andrew D. Droll and contributors. See the [upstream project](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476) and [upstream notice reproduced by GaP-Official](https://github.com/GaP-Official/goldbach-exceptional-set/blob/3391de868c4fb7a486ed7734114ab8930b78bb9b/licenses/Goldbach-Frontier-NOTICE.txt). That notice is reproduced verbatim, as Apache License 2.0 Section 4(d) asks, in [precursor/Goldbach-Frontier-NOTICE.txt](precursor/Goldbach-Frontier-NOTICE.txt), from the upstream NOTICE file at the revision above. The ordinary-column estimates in the external platform also draw on Michał Wroński's [HG-1169-Full](https://doi.org/10.5281/zenodo.25476577) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The platform and Mathlib imports are external dependencies. See also [GaP-Official's credits](https://github.com/GaP-Official/goldbach-exceptional-set/blob/3391de868c4fb7a486ed7734114ab8930b78bb9b/RIGHTS.md).


# Two measures and directed triangles

This first set of files gives the weighted missing-pair inequality and two independent supplementary notes. The conjectured minimum outdegree threshold of $n/3$ remains beyond the estimates here.

Let $A$ be the row adjacency matrix of a finite nonempty oriented graph with no directed triangle. For nonnegative vertex weights $x$, put $d=\min_i (Ax)_i$ and let $U$ be the symmetric matrix of missing pairs with zero diagonal. Then

$$
x^\top U x \ge \frac{671}{250}d^2 .
$$

For unit weights there are at least $671d^2/500=1.342d^2$ **unordered** missing pairs. [MixBound.lean](MixBound.lean) ends with `DirectSharp.direct`, an explicit statement on Boolean matrices. The calculation uses a second measure supported on tight rows and conditional squares involving both measures.

## Checks

The two checks of [mixed.json](mixed.json) expand the expressions and evaluate all labelled patterns respectively. They use only the standard library of Python 3.11 or later.

```sh
python -I verify_mixed.py
python -I verify_labelled.py
```

The Lean development imports the [earlier weighted bound](https://github.com/ZDMW5147/weighted-missing-pairs/tree/ded61d577c5a43492303aa4a4e542c11800e570d). With Lean 4.37.1 and Git available, build from the root of this repository. The intermediate steps limit simultaneous large jobs.

```sh
lake update
python -I .lake/packages/weightedMissing/restore_grid.py
lake exe cache get
lake build SixGrid
lake build Signs0 Signs1
lake build Signs2 Signs3
lake build Signs4 Signs5
lake build Signs6 Signs7
lake build SixBound
lake build MixBound
lake build CycleMatching CycleCapacity
```

## Supplementary material

- [Four relations and local matchings](cycles.md) includes two additional Lean files and an obstruction to a proposed comparison of deficits.
- [A degree profile and a clipped quadratic inequality](profile.md) gives several reductions and a separate C++ check through order eleven. The general strengthening remains conjectural.

Prepared with OpenAI Codex. This is research material without peer review. See [LICENSE](LICENSE).

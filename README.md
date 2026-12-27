# The sharp uniform constant for finite free contraction

[Paper](stability.pdf) · [LaTeX](stability.tex) · [Lower bound](SharpStability.lean) · [Optimality](SharpOptimality.lean) · [Statements](Statements.lean) · [Verification](verification.txt)

**Research draft, 27 December 2026.** This repository gives a proof of [Hashemi and Hyun, Conjecture 8.1, equation (100)](https://arxiv.org/pdf/2609.10367v1#page=36) and determines the best constant uniform in the degree. AI assistance was used in the mathematics, writing and formalization. The work has not been peer reviewed. No claim of historical priority is made.

## The theorem

Let $\Omega(a,b)$ be the increasingly ordered roots of the finite free additive convolution of two monic, real-rooted polynomials of degree $n$ with respective root lists $a,b$. Assume $n\ge 3$ and that each list has distinct entries. Let $J=D\Omega(a,b)$, let $V_a,V_b$ denote the population variances, and let $L$ be the span of the two independent translations and the common dilation. For every pair of velocities $w=(u,v)$ with both sums zero,

$$
\|w\|^2-\|Jw\|^2
\ \ge\ \frac{4-2\sqrt 3}{n}\,\frac{4V_aV_b}{(V_a+V_b)^2}\,\operatorname{dist}(w,L)^2.
$$

Write $c_n^*$ for the largest coefficient that can replace $(4-2\sqrt3)/n$ in degree $n$.

$$
\inf_{n\ge 3} n c_n^*=\lim_{n\to\infty} n c_n^*=4-2\sqrt3.
$$

This determines the greatest $k$ for which $k/n$ works in every degree. The fixed-degree optimum can be larger. Hashemi and Hyun already established $c_3^*=1/2$. Section 5 gives the weighted Fisher and relative Stam remainders.

## Proof and scope

The proof first factors the defect of a matrix of deleted polynomials into lower-degree Bézoutians. A single doubly centered matrix estimates both blocks of the adjoint Jacobian. For the converse, a two-coefficient functional tests a family with two nearly coincident outliers in one input and a single outlier in the other. Continuity of the resulting polynomial inequalities permits repeated entries in the test family.

The code uses the [original predicate in FiniteFreeCurves](https://github.com/qawbecrdtey/FiniteFreeCurves/blob/09f98c8e56d7400042ab483dad58cda14842073f/FiniteFreeCurves/Outlook/Stability.lean#L276-L295). No change to that project is needed.

| Declaration in `HHS` | Conclusion |
|---|---|
| `energy_eq` and `mixed_bound` | Deletion identity and mixed estimate |
| `isStabilityConstant` and `stabilityConjecture` | Equation (100) for all simple real input pairs |
| `fisher_stability` and `stam_stability` | Information inequalities, including equation (101) |
| `greatest_uniform` | Optimal common coefficient |
| `best_greatest`, `best_limit` and `best_infimum` | Existence and asymptotic sharpness of the degree-wise constants |

The Lean files check these statements. The rate observation at the end of Section 4 is a separate paper argument. [Statements.lean](Statements.lean) prints the definitions, theorem types and axiom dependencies. [check_identities.py](check_identities.py) is an independent exact-arithmetic check for small degrees, including collisions.

## Reproduce

Use Linux, Bash, Git, GNU coreutils and the official Lean 4.36.0 distribution with its `bin` on `PATH`. Start in this repository. The commands download the pinned public dependency and build it. The cache is optional.

```bash
sha256sum -c SHA256SUMS
python3 -B check_identities.py
git clone https://github.com/qawbecrdtey/FiniteFreeCurves.git ffc
git -C ffc checkout --detach 09f98c8e56d7400042ab483dad58cda14842073f
(cd ffc && lake exe cache get)
bash verify.sh "$PWD/ffc"
```

The default run elaborates the two modules in a fresh directory with warnings as errors, checks the statements, and replays the modules with `leanchecker`. To repeat the independent checks, build Lean4Lean from the pinned source below. The full export option invokes `leanexport`, `leanchecker --from-export` and Nanoda. It requires the corresponding binaries on `PATH` and enough scratch space for the export. The verification log records the versions used.

```bash
git clone https://github.com/digama0/lean4lean.git lean4lean
git -C lean4lean checkout --detach d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436
(cd lean4lean && lake build lean4lean)
LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 SKIP_UPSTREAM=1 bash verify.sh "$PWD/ffc"
```

The [Nanoda configuration](nanoda.json) permits only `propext`, `Classical.choice` and `Quot.sound`. An export contains all reachable dependencies of the selected declarations. Its serialization order can vary. Use `tectonic stability.tex` to rebuild the paper.

# Pairwise equivalence and exact simulation error for lines and parabolas

**Irek** · [Interactive demo](https://yavkanade.github.io/lines-and-parabolas/) · [Lean source](Solution.lean) · [Verification runs](https://github.com/yavkanade/lines-and-parabolas/actions/workflows/verify.yml)

A point is hidden on a grid. One instrument reports a random line through it. Another reports a random monic parabola through it. Tell me any two possible points in advance and I can translate reports perfectly, in either direction. Require one rule that works for every hidden point and the best worst-case error can be almost one.

On the grid modulo 101 there are **10,201 points** and **52,025,100 unordered pairs**. Every pair admits exact conversion. A single converter for the whole grid has optimal worst-case total variation error **99/101** in either direction.

Keep the grid at **64 points** and change only the arithmetic. All **2,016 pairs** still admit exact conversion. The smallest global error is **3/4** over the eight-element field and **1/2** modulo 8. The difference comes from how many columns one line and one parabola can share.

| Arithmetic | Largest agreement | Best chance of naming a valid opposite graph | Optimal worst-state error |
|---|---:|---:|---:|
| Modulo 101 | 2 | 2/101 | 99/101 |
| Modulo 6 | 4 | 4/6 | 1/3 |
| Eight-element field (F₈) | 2 | 2/8 | 3/4 |
| Modulo 8 | 4 | 4/8 | 1/2 |

The guessing column uses a uniform prior on hidden points. The error column concerns the worst hidden point. Both are single-observation quantities.

## A permutation for every pair

Let R be a finite commutative ring with identity, with 0 and 1 distinct. Write q for its size. A report consists of two coefficients a and b. The first instrument uses the graph L(x) = ax + b, the second H(x) = x² + ax + b. At a hidden point (x, y), choose a uniformly and solve for b. This gives exactly q possible reports, each of probability 1/q.

When the two candidates have first coordinates u and w, map the reported line to

```text
L(X) + (X − u)(X − w) = X² + (a − u − w)X + b + uw.
```

It passes through exactly the same candidates as the original line. Subtraction recovers the line. This is a permutation of coefficient pairs, so it preserves the required uniform distributions. It works even when the two points share a column.

## One rule for all points

For a spacing v, count the roots of z(z − v) = 0. Let M be the largest count over v in R. The optimal directed error in **each** direction is

$$
\delta = 1 - \frac{M}{q},
\qquad M = \max_{v\in R} |\{z\in R : z(z-v)=0\}|.
$$

**Construction.** Choose a maximizing v once. Draw u uniformly, independently of the report and of the state. Use the permutation above with columns u and u + v. To go in the other direction, use its inverse.

For a fixed point with column x, the added term vanishes exactly when z = x − u satisfies z(z − v) = 0. Exactly M of the q choices of u work. For each such choice the output is uniform over all valid target reports. All other choices miss the point. The converted distribution therefore retains precisely M/q of the target distribution on its support. The remaining mass lies outside that support. Half the sum of absolute differences is 1 − M/q on every row.

**Why no converter can do better.** Subtract a line from a monic parabola. If the difference has no root, they do not intersect. If a is a root, substitute X = a − z. The difference becomes z(z − w) for some w, giving at most M intersections. This argument needs no division.

With a uniform hidden point, conditioning on any source report leaves q equally likely points on its graph. Any target graph contains at most M of them. Randomizing the target graph gives a weighted average of the same bounds. Hence some state has probability at most M/q of receiving a report through it. The true target assigns probability one to that event. This gives the matching lower bound on worst-state total variation.

## What changes outside a field

In a field, z(z − v) = 0 forces z = 0 or z = v. Choosing v = 1 gives M = 2. Modulo 6, z(z − 1) vanishes at **0, 1, 3, 4**. No spacing has more roots. The same pairwise permutation still works. The difference is entirely in the best global simulation.

Try spacing 2 in the [demo](https://yavkanade.github.io/lines-and-parabolas/). With the first column at 0, the field gives shared columns 0 and 2. Modulo 8 the same expression vanishes at 0, 2, 4 and 6. Changing the spacing to 1 raises the error modulo 8 from 1/2 to 3/4.

The field uses F₂[t]/(t³ + t + 1). The three bits of a label encode the coefficients of 1, t and t², starting with the low bit. The two eight-element examples are computational illustrations of the general results. Only the 101 and 6 examples have dedicated Lean declarations.

## Proof map

The [statement file](Challenge.lean) specifies the experiments and the [solution](Solution.lean) proves six declarations. The project uses Lean 4.37.0-rc2 and Std alone.

| Declaration in `TwoGraphs` | What it certifies |
|---|---|
| `existsOptimal` | A maximizing spacing exists on the finite list of ring elements. |
| `ringGap` | Each experiment is normalized, the pairwise maps are invertible, the explicit mixture has the stated mass on every valid report, and the event bounds match for every integer-scaled decoder. |
| `fieldGap` | In the absence of zero divisors, spacing 1 maximizes agreement and the maximum is two. |
| `example101` | The point list is complete and duplicate-free. The unordered pair count, both directions of conversion, and the exact scaled bounds hold modulo 101. |
| `example6` | Four agreements are optimal modulo 6. The scaled bounds give error 2/6 in both directions. |
| `arbitraryWeights` | The average and worst-state success obstructions hold for every nonnegative row-normalized decoder over a linearly ordered commutative ring. |

### Reading the units

- `space X` requires a duplicate-free list X containing all ring elements, at least two elements and 1 ≠ 0. `fieldList` adds the absence of zero divisors. The graph arithmetic and the decoder weights use separate types.
- `points X` lists the whole square. `pairCount` pairs each point with every later point. The proof counts these pairs by induction. It does not need a loop over 52 million cases.
- `through` tests incidence. `row` is its 0/1 weight. `experiment` checks the q valid reports per point and the q points per report. In `ties`, a Boolean selects the source graph family.
- `stochastic X m D` means the nonnegative integer entries of each decoder row sum to m > 0. The true probabilities are D/m. `output` and `event` give the composite and event weights. Divide the errors in `within` and `failureEvent` by qm. The explicit `mix` has m = q.
- In `arbitraryWeights`, the decoder rows already sum to one. `hitWeight` sums over source reports, so divide by q to get success probability. The proof is polymorphic in the ordered coefficient ring. It uses no rational-grid assumption on these weights. There is no concrete real-number import. The probability normalization and interpretation via total variation are given above.
- For q = 2 the two graph families coincide up to relabeling. The formula gives zero error. No division by a zero error is used.

## Reproduce

From a fresh checkout on Linux with bubblewrap, Git and the pinned Lean toolchain available, run the comparison before creating a build directory.

```sh
lake comparator --paranoid
```

For a direct build and the separate Python checks, run

```sh
lake build Solution
python check_examples.py
python check_eight.py
```

The six deliberate `sorry` placeholders in the Challenge are statement targets. The Solution has none. The [comparison configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

[The modular check](check_examples.py) computes total variation directly from the simulated output histograms using exact fractions. It enumerates all pairs for n = 2, 3, 5, 6, 7, 8. For n = 101 it checks one ordinate per column in both directions. Translating the ordinate translates the intercepts of every report by the same amount. It also computes the maximum number of roots across all monic quadratics independently of the spacing formula. [The eight-element check](check_eight.py) independently enumerates every line–parabola intersection, tests all 2,016 pairs for each arithmetic and computes the worst error at every spacing in both directions. Both scripts use only the Python standard library.

For offline use, save [the standalone HTML file](https://raw.githubusercontent.com/yavkanade/lines-and-parabolas/main/docs/index.html) and open it in a browser. All calculations run locally.

## Try the comparison on other instruments

The [finite experiment solver](https://github.com/yavkanade/experiment-witnesses#lines-and-parabolas) takes two probability tables and computes a converter and a decision problem that bounds its error. It includes a small numerical version of the field example above.

## Sources and scope

The field example and comparison question come from Irek, *The sharp gap between local and global comparison of experiments*, working paper, 17 December 2026, Sections 1 and 3. The optimized spacing argument extends that example to nontrivial finite commutative rings. The formalization does not cover general support bounds, higher-degree mixtures or repeated reports. Erik Torgersen's [chapter on deficiencies](https://doi.org/10.1017/CBO9780511666353.007) gives background on statistical comparison.

AI was heavily used in the development of this formalization. [The metadata](formalization.yaml) records the methods, earlier work and scope. Novelty has not been assessed. No independent human review is claimed. Released under the [MIT license](LICENSE).

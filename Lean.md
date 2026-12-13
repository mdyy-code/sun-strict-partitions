# Lean verification of the strict partition counterexample

The target is comment (iii) of [OEIS A234567](https://oeis.org/A234567), as recorded in [the archived entry](https://github.com/oeis/oeisdata/blob/5d3c6f683f5e0f2876df39773b7e49710c4f5f80/seq/A234/A234567.seq). The proof concerns one counterexample at $n=150485$. The minimality assertion and the census in the mathematical note are separate computations.

## Statement and conventions

[Proof/Main.lean](Proof/Main.lean) defines `StrictCheck.Good n` using positive integers $k,m$ with $k+m=n$ and a natural number $t$ satisfying

$$
2t=2\varphi(k)+\varphi(m).
$$

The required three primality tests use `Nat.Prime`. The equation enforces an integral center without truncating a half-integer. The proof actually rules out witnesses even if $\varphi(m)/2$ is rounded down. A prime $t-1$ forces $t\ge3$, so natural-number subtraction loses no qualifying cases.

- `StrictCheck.counterexample` proves `¬ Good 150485`.
- `StrictCheck.no_witness_even_with_floor` proves the stronger statement allowing integer division.
- `StrictCheck.refutation` negates the full quantified statement, including the restriction $n>75$ and the exception $n=391$.

## Why the computed table gives actual partition counts

[Proof/Series.lean](Proof/Series.lean) defines $q(n)$ as the cardinality of `Nat.Partition.distincts n`. It proves the formal power series identity $E(X)Q(X)=E(X^2)$ over the integers, where

$$
Q(X)=\sum_{n\ge0}q(n)X^n,\qquad
E(X)=\prod_{j\ge1}(1-X^j).
$$

The argument combines Mathlib's product for partitions of bounded multiplicity with Euler's pentagonal number theorem. For $p(k)=k(3k-1)/2$, the coefficients of $E$ vanish off the pentagonal numbers and equal $(-1)^k$ at $p(k)$. The formal proof shows that all relevant indices through degree $150485$ lie within $-320\le k\le320$.

[Proof/Machine.lean](Proof/Machine.lean) constructs an array of integers. It then checks every coefficient equation anew against the finished array. For each $0\le n\le150485$, the residual is

$$
\sum_{k=-320}^{320} (-1)^k
\left(\mathbf1_{2p(k)=n}-\mathbf1_{p(k)\le n}\,a_{n-p(k)}\right).
$$

The second term contributes zero when its subscript would be negative. Out-of-range array reads are defined to return zero. Since the coefficient of $a_n$ is $-1$, zero residuals determine every relevant entry by induction. The theorem `StrictCheck.identifies` proves this implication for every accepted array, without assuming anything about how it was constructed.

[Proof/Number.lean](Proof/Number.lean) proves the trial divisor routine returns `Nat.minFac`, establishes equality of the executable totient with `Nat.totient`, and verifies binary modular exponentiation. It derives the base-two Fermat implication for primes greater than two. Every candidate that survives both neighbor tests must fail Fermat's test for $q(t)+1$ in an accepted certificate.

## Reproduction and trust boundary

Install Git, elan and Python 3.10 or later. The project pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the project root run

~~~sh
python verify.py --fetch
~~~

After caching dependencies use `python verify.py`, or run `lake build` followed by `lake env lean Proof/Main.lean` for the raw reports. The project precompiles its pure Lean arithmetic core for performance. No CSV, external prime list, or third-party arithmetic program is read by the Lean proof.

The conditional theorem `StrictCheck.counterexample_of_check` is checked by Lean with only `propext`, `Classical.choice` and `Quot.sound` in its axiom report. The same holds for the mathematical lemmas about the generating function, table, totient and Fermat test. [Proof/Finite.lean](Proof/Finite.lean) uses one `native_decide` for the finite calculation. The final refutation therefore also trusts Lean's native evaluation path, including its compiler and runtime. The [audit script](verify.py) checks that the four numerical results share that single additional dependency. There are no hand-written axioms or proof placeholders.

This AI-assisted formalization is provided for independent review. It does not certify priority or peer review.


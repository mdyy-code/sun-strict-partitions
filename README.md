# A counterexample to a strict partition conjecture of Sun

**$n=150485$ refutes comment (iii) of [OEIS A234567](https://oeis.org/A234567).** The [archived entry](https://github.com/oeis/oeisdata/blob/5d3c6f683f5e0f2876df39773b7e49710c4f5f80/seq/A234/A234567.seq) fixes the wording. The main sequence and comments (i) and (ii) are separate questions.

[Paper (PDF)](Paper.pdf) · [Proof and enumeration](Paper.md) · [Lean theorem](Proof/Main.lean) · [How the formal proof works](Lean.md) · [Certificate](Fermat.csv)

Let $q(t)$ count partitions of $t$ into distinct parts. The conjecture asks whether every integer $n>75$ other than $391$ can be written as $k+m$ with $k,m>0$ so that
$$
 2t=2\varphi(k)+\varphi(m),\qquad t-1,\quad t+1,\quad q(t)+1\ \text{are prime}
$$
for some integer $t$. At $n=150485$, of 150,484 ordered pairs, 4,982 give an integral center with prime neighbors. Their 934 distinct centers all give a composite $q(t)+1$, certified by a failed base-two Fermat test.

## What is proved

| Result | Verification |
|---|---|
| No admissible pair at 150485, even allowing the half-totient to be rounded down | Lean 4, including the identification of the recurrence with the cardinality of Mathlib's distinct partitions. One shared native computation. |
| Nonexistence at 150485 under the exact integral convention | An independent Python program using a square-index recurrence and integer modular powers |
| 561 failures through 250000 after excluding 391 | A C# program rechecks all listed failures, including the excluded input, by testing 120,004,004 ordered pairs |
| 150485 is the first counterexample and the list through 250000 is exhaustive | Separate Python census using FLINT's proven-primality routine for the positive cases. This part is outside Lean. |

The Lean conclusion is `StrictCheck.refutation`. The correctness proof `StrictCheck.counterexample_of_check` depends only on the usual Lean axioms. The finite check uses `native_decide`, so the final theorem also relies on the native compiler and runtime. There are no proof placeholders. The Lean proof reads no generated files.

## Reproduce

For the short disproof install Python 3.10 or later and run the first command. For the Lean build install Git and elan, then use the second command to fetch the pinned Mathlib cache, build and print the axiom audit.

~~~sh
python check.py
python verify.py --fetch
~~~

With cached dependencies, `python verify.py` suffices. The project uses Lean 4.36.0. For all failures and the census use PowerShell 7, then a Python environment supporting python-flint 0.9.0.

~~~sh
pwsh -NoProfile -File StrictRecheck.ps1
python -m pip install python-flint==0.9.0
python census.py
~~~

The [exceptions file](Exceptions.txt) contains 562 lines because it includes 391. See [the source](Paper.tex) for the typeset paper.

## Status

Research draft, 13 December 2026. OpenAI ChatGPT/Codex contributed to problem selection, proofs, formalization, numerical work and writing. Independent review is welcome. This repository makes no claim of priority or peer review.

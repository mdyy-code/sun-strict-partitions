# A counterexample to Sun's strict partition and totient conjecture

*Computer-assisted research note for independent review · 13 December 2026*

## 1. The claim and the result

Let $q(t)$ count the partitions of $t$ into distinct positive parts, with $q(0)=1$. Write $\varphi$ for Euler's totient function. In comment (iii) of [OEIS A234567](https://oeis.org/A234567), Zhi-Wei Sun conjectured that every integer $n>75$ except $391$ admits a decomposition $n=k+m$ into positive integers for which, setting

$$
t=\varphi(k)+\frac{\varphi(m)}2,
$$

the three integers $t-1$, $t+1$ and $q(t)+1$ are all prime.

We use the [archived entry](https://github.com/oeis/oeisdata/blob/5d3c6f683f5e0f2876df39773b7e49710c4f5f80/seq/A234/A234567.seq). The entry itself is dated 28 December 2013. The same comment (iii) occurs in the [February 2023 snapshot](https://github.com/oeis/oeisdata/blob/1ebf49cffb4038214cb8afb0d86c310c9aad7dcb/seq/A234/A234567.seq). The sequence's main definition and Sun's [Conjecture 4.3(ii)](https://arxiv.org/pdf/1402.6641#page=16) use the unrestricted partition function and concern a different condition. They are unaffected by our result.

**Theorem.** The smallest counterexample to comment (iii) is $n=150\,485$. In the range $76\le n\le250\,000$ there are exactly $561$ counterexamples after excluding $391$ as required.

The first five are $150\,485$, $151\,705$, $157\,345$, $158\,995$ and $161\,123$. The main disproof uses only a finite recurrence, trial division and modular exponentiation. The proof of minimality additionally requires certified primality checks.

## 2. A direct certificate at 150485

Every ordered decomposition occurs once by letting $1\le k<n$ and setting $m=n-k$. If $m\in\{1,2\}$ then $\varphi(m)=1$ and $t$ is nonintegral. Otherwise $\varphi(m)$ is even by pairing the reduced residues modulo $m$ under negation. In particular $t<n$, since $\varphi(k)\le k$ and $\varphi(m)/2<m$.

For each admissible decomposition, test $t-1$ and then $t+1$ by trial division up to their respective integer square roots. For $n=150\,485$ this gives the following disjoint counts.

| Outcome | Number of ordered decompositions |
|---|---:|
| $t$ nonintegral | 2 |
| $t$ integral, $t-1$ fails | 120,643 |
| $t-1$ prime, $t+1$ fails | 24,857 |
| Both $t-1$ and $t+1$ prime | 4,982 |
| Total | 150,484 |

The last group has only 934 distinct values of $t$, ranging from $19\,080$ to $149\,712$. For each of those values the [certificate table](Fermat.csv) gives $t$, its multiplicity in the last group, $v=q(t)+1$ and the least nonnegative residue $2^{v-1}\bmod v$. All 934 values satisfy

$$
v>3,\qquad 2^{v-1}\not\equiv1\pmod v.
$$

Every prime greater than two satisfies the opposite equality by Fermat's little theorem. Hence all final candidates are composite. This proves that $150\,485$ fails the conjecture.

### How to reproduce the certificate

The [standard-library verifier](check.py) calculates the totients from the divisor identity $\sum_{d\mid m}\varphi(d)=m$ in increasing order. It recomputes every row of the certificate and compares the complete table. The partition recurrence follows from the formal series

$$
E(x)=\prod_{j\ge1}(1-x^j),\qquad Q(x)=\prod_{j\ge1}(1+x^j)=\sum_{t\ge0}q(t)x^t.
$$

Euler's pentagonal number theorem and the Jacobi triple product give

$$
E(x)=\sum_{a\in\mathbb Z}(-1)^a x^{a(3a-1)/2},\qquad
\frac{E(x)}{Q(x)}=\frac{E(x)^2}{E(x^2)}
=1+2\sum_{j\ge1}(-1)^j x^{j^2}.
$$

Indeed, the product on the right is $\prod_{j\ge1}(1-x^{2j})(1-x^{2j-1})^2$. Writing $e_t=[x^t]E(x)$ and multiplying by $Q(x)$ yields the exact recurrence

$$
q(t)=e_t+2\sum_{1\le j\le \sqrt{t}}(-1)^{j+1}q(t-j^2).
$$

All arithmetic in this calculation is integral and exact.

## 3. Minimality and enumeration

The [census](census.py) checks every possible center $4\le t<250\,000$. A smaller positive $t$ cannot have both neighbors prime. Exactly 2,588 centers have two prime neighbors. For 2,560 the final candidate fails the base-two Fermat test. For the other 28 we additionally prove primality of $q(t)+1$ using [FLINT's `fmpz_is_prime`](https://flintlib.org/doc/fmpz/fmpz_is_prime.html) via the [Python wrapper](https://github.com/flintlib/python-flint/blob/0.9.0/src/flint/types/fmpz.pyx). The largest of these primes has 385 decimal digits. The complete list of successful centers is

$$
\begin{aligned}
&4,6,18,42,72,102,270,282,312,618,1032,1062,1320,1950,\\
&2082,3528,7350,7488,10332,15138,17388,21600,40038,44700,\\
&134922,156258,187908,243708.
\end{aligned}
$$

For $1\le k<250\,000$ store $k$ in a list indexed by $\varphi(k)$. For each $3\le m<250\,000$ and each successful center $t$, mark every $k+m\le250\,000$ with $k$ in the list indexed by $t-\varphi(m)/2$. Nonpositive indices can be skipped. Every marked integer has a valid witness, and every witness is processed by this procedure. The [unmarked list](Exceptions.txt) for $n\ge76$ consists of $391$ and precisely 561 further values, the least of which is $150\,485$. This completes the proof. $\square$

## 4. Independent check of the failures

A [second program](StrictRecheck.cs) uses the different relation $Q(x)E(x)=E(x^2)$ and Euler's pentagonal formula to generate the strict partition numbers. It computes totients by the product formula over prime divisors, using a sieve of Eratosthenes. It retains every twin-prime center whose final candidate passes the base-two Fermat test, even if that candidate could be a pseudoprime. This gives a superset of the admissible centers. None of the 120,004,004 ordered pairs for the 562 listed inputs hits this superset. This suffices to check the failures, including all 561 counterexamples, without relying on a large-integer primality proof. Completeness and minimality use Section 3.

## Reproduction

From the directory containing the six program and data files, run the following commands with Python 3.10 or later and PowerShell 7. The first command verifies the single counterexample using only the Python standard library. The second checks all listed failures independently. The last two reproduce the exact census using the tested version of the FLINT wrapper.

~~~sh
python check.py
pwsh -NoProfile -File StrictRecheck.ps1
python -m pip install python-flint==0.9.0
python census.py
~~~

**Provenance.** OpenAI ChatGPT/Codex contributed substantially to the search, reasoning, software, verification and writing. This note has not been independently peer reviewed. No priority claim is made.


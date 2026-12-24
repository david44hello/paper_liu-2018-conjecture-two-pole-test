<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-11-29-000021](https://palomar-registry.org/entry?id=PALOMAR-2026-11-29-000021&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature and named external computer checks (both listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered November 29, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_liu-2018-conjecture-two-pole-test/
<!-- LIVE-LINKS-END -->

# A two-pole test of the Liu (2018) conjecture on the norm of the Bergman projection

The paper’s link is on the [front page of this repository](https://github.com/david44hello/paper_liu-2018-conjecture-two-pole-test).

For each two-pole Pick function, Theorem 3.5 gives a positive deficit margin. Theorem 1.1 gives a strictly negative slope and a quotient below π²/12 for all sufficiently small positive exponent increments. Both deductions assume the computer-checked bounds of Proposition 6.1 on the paper’s 168 fixed boxes. Coincident poles are included. The cutoff can depend on the pair.

The [reading guide](WHAT_TO_READ.md) identifies the numerical input, the scalar interpolation bound used in Lemma 6.5, and the coverage of individual proofs.

## How to verify

Install Git, Python 3 and elan. From this directory run

```sh
./scripts/check.sh
```

The reader builds the proof, checks the imported axiom reports and regenerates AUDIT.md. Its final line is

```text
Checked 977 Lean declarations against the three permitted standard axioms.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See [LICENSE](../LICENSE).

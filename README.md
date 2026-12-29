# Three-state covariance in Lean 4

**[Read the preprint (PDF)](preprint.pdf)** · [Preprint DOI](https://doi.org/10.5281/zenodo.25763507) · [Verification archive on Zenodo](https://doi.org/10.5281/zenodo.25707120)

**Anup Kumar** · [ORCID 0009-0006-0409-2784](https://orcid.org/0009-0006-0409-2784) · [Google Scholar](https://scholar.google.com/citations?user=2La1zGoAAAAJ) · [Cite the software](https://doi.org/10.5281/zenodo.25707120) · [Proof guide](Proofs/CLAIMS.md) · [Research questions](RESEARCH_QUESTIONS.md) · [Contribute](CONTRIBUTING.md)

How far below zero can the covariance of successive observations fall? For a stationary reversible three-state Markov chain and a positive observable $f$, let $\mu=E f$ and $h=1/E(1/f)$. We study the largest $q$ for which

$$\operatorname{Cov}(f(X_0),f(X_1))\ge q\,\mu(\mu-h)$$

holds for every such observable. Expectations use the specified stationary distribution, which gives positive mass to each state.

## Start with a concrete example

Take stationary masses $(1/4,1/4,1/2)$. With probability 0.99 swap the first two states and leave the last fixed. Otherwise draw a new state independently from the stationary law. The observable $(3+\sqrt7,3-\sqrt7,1)$ has mean 2, harmonic mean $4/5$ and lag-one covariance $-99/40$. Its ratio is $-33/32$. Search for `AuditScope.rationalOptimum` in the [statement log](Proofs/axiom-report.txt) to see the stronger claim that this is the greatest valid coefficient.

## Find a formal result

| Question | Entry points in [Claims.lean](Proofs/Claims.lean) |
|---|---|
| How large can the algebraic degree be for a rational joint law? | `universal_degree` gives seven as an upper bound. With a stationary mass of one half, `half_degree` gives four. |
| What happens for generic critical values at fixed positive masses away from one half? | `FixedMass.valueGroup` identifies the direction and value fields and the symmetric group on seven letters. This concerns a function field. |
| How frequent are degree drops for actual optima? | `HalfMass.globalSharp` and `HalfMass.localSharp` bound the counts below degrees five and seven by matching orders of growth in the specified region, using least common denominator height. |

The [concordance](Proofs/CLAIMS.md) explains the hypotheses and scope. The software release contains the formal sources, scripts and reference output.

## Verify

For a quick independent check of the finite-field computation, use Python 3.10 or newer from the repository root.

```sh
python3 Proofs/check_contact.py
```

Look for `PASS coefficient table and leading minor`. This checks one calculation. For the Lean proofs, install Elan, Git and a POSIX shell, then provision the pinned upstream dependencies in a separate directory.

```sh
set -eu
deps=$(mktemp -d)
cp Proofs/lean-toolchain Proofs/lakefile.toml Proofs/lake-manifest.json "$deps/"
(cd "$deps" && lake exe cache get)
cd Proofs
PACKAGES="$deps/.lake/packages" sh verify.sh
test -f verification/PASS
cmp axiom-report.txt verification/logs/claims.log
```

The [verification guide](Proofs/README.md) covers Lean 4.33.1, local builds, memory limits, alternate output directories and the trust boundary. The driver checks 340 project modules, with three interface lemmas checked during elaboration. Two compiler-generated recursion workers are excluded from separate replay. A successful build checks the formal statements. It cannot establish novelty or peer review.

## Citation and reuse

Kumar, Anup (2026). *Stationary masses and arithmetic exceptions for a three-state covariance optimum — Lean 4 verification artifact* (1.0.0). Zenodo. [doi:10.5281/zenodo.25707120](https://doi.org/10.5281/zenodo.25707120).

The Zenodo ZIP contains the `Proofs/` tree at tag `v1.0.0`. Its SHA-256 is `9171ba93063ae804f724e9f03e4734652e5319adc9f05b69742e0d50865d6f88`. GitHub-generated source archives also include the repository documentation and have different checksums.

[MIT License](LICENSE). Upstream dependencies are installed separately under their own licenses. ChatGPT and Codex assisted with developing and revising proofs, verification scripts and documentation.

## Citing the preprint

Kumar, Anup (2026). *[Stationary masses and arithmetic exceptions for a three-state covariance optimum](preprint.pdf)*. Zenodo preprint. [doi:10.5281/zenodo.25763507](https://doi.org/10.5281/zenodo.25763507).

The manuscript is © 2026 Anup Kumar, licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [verification software](https://doi.org/10.5281/zenodo.25707120) has its own DOI and remains [MIT-licensed](LICENSE).

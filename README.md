# Positive one-use private information at zero one-use coherent information in a thermal qubit channel

Erno Pirinen · 2 December 2026 · Edition 1.0.0

For a bare qubit generalized amplitude-damping channel at total relaxation 0.49 and bath excitation 0.01, two equiprobable diagonal mixed signals have one-use private information above 0.00212 bits per use against the full Stinespring environment. The maximum forward coherent information over all qubit inputs is zero. The result concerns one channel use, and the regularized quantum capacity remains open here.

![Single-panel comic poster titled "Alice, Bob & Friends: Thermal Private Information": Alice feeds two diagonal mixed signal envelopes (rho_0 and rho_1) into a warm thermal qubit channel (gamma = 0.49, N = 0.01) heated from above by Maxwell's Demon, while Eve inspects the bath wire reading 1-Use Coherent Info = 0 and asks how they share a secret key, Bob holds a golden key showing Private Info > 0.00212 bits/use, and Victor holds a certified checkmark clipboard noting the one-use certification and that regularized quantum capacity remains open.](comic/thermal-private-information.png)

*AI-generated illustration of the result (not part of the paper) — see [Edition v1.0.0](https://github.com/eprnn/thermal-private-information/releases/tag/v1.0.0) and [Zenodo](https://doi.org/10.5281/zenodo.24739903).*

- [Paper PDF](thermal-private-information.pdf)
- [Source-and-checks archive](thermal-private-information-source-and-checks.zip)
- [Cite this edition](https://doi.org/10.5281/zenodo.24739903)
- [All editions on Zenodo](https://doi.org/10.5281/zenodo.24739902)
- [GitHub release](https://github.com/eprnn/thermal-private-information/releases/tag/v1.0.0)

## Reproduce the results

From the repository root or extracted archive, use a Python environment with the pinned dependency.

```sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r checks/requirements.txt
.venv/bin/python run-checks.py
```

The [numeric checks](checks/README.md) reproduce the four arithmetic results and compare certified enclosures with the printed manuscript values. In this repository, RELEASE-SHA256.txt covers the two release assets.

The [formal coverage](FORMAL-COVERAGE.md) explains the Lean statements and their assumptions. The formal witness establishes the strict lower bound of 0.00212 bits per use without numerical premises. The Lean all-input bound assumes the four scalar floors, which the separate Arb/Acb replay certifies. The arithmetic also gives the sharper manuscript witness bound of 0.0021217371697 bits per use.

With the pinned Lean toolchain installed, fetch the library cache and run the formal replay from the repository root.

```sh
(cd lean && lake exe cache get)
python3 verify-lean.py lean
```

With XeLaTeX installed, build the manuscript from the source directory. Run this command twice to resolve cross-references.

```sh
(cd source && xelatex -interaction=nonstopmode -halt-on-error thermal-private-information.tex)
```

[Rights](RIGHTS.md).

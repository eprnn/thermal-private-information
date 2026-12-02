# Numerical verification

These four checks cover the bare qubit generalized amplitude-damping channel at total relaxation $49/100$ and bath excitation $1/100$. Eve receives the full Stinespring environment, including the input bath purifier in a thermal dilation. The first case uses equiprobable diagonal mixed inputs with excited populations $9/100$ and $91/100$. The registered result gives the conservative strict lower bound $0.0021217371697$ bits per use, supported by the outward interval for the gap.

- [Diagonal Arb](arb-first/) encloses the spectra, entropies, Holevo difference and its coherent-information identity, including the three controls. Its explicit JSON summary uses the weaker lower endpoint $0.002121737168$ bits per use. The tighter outward gap interval in the same JSON supports the registered result above.
- [Independent rational purification](purification-replay/) checks the same ensemble and controls with rational dyadic eigenvalue brackets and logarithm series bounds. Its certified lower bound exceeds $212/100000$ bits per use.
- [Full-ball Arb/Acb](q1-interval/) checks the four continuous interval floors that cover the receiver determinant domain. With the entropy reduction in the accompanying proof, the certificate gives $S(E)-S(B)>\det(\rho)/1000$ nats for every mixed input. Pure inputs attain zero coherent information. The repaired verifier exits with failure and leaves both global lower bounds unset if any interval remains unresolved.
- [Independent rational scalar check](q1-analytic/) checks the separate analytic entropy reduction over 246 intervals. Its least certified rational scalar margin exceeds $41642/1000000$ nats. The saved stdout omits the original log’s timestamp, file hashes and Python version preamble.

## Replay

From the package root, use a Python environment with the pinned dependency.

```sh
python -m venv .venv
.venv/bin/python -m pip install -r checks/requirements.txt
.venv/bin/python run-checks.py
```

The two rational verifiers use the Python standard library and require assertions. The runner executes all four verifiers in fresh temporary directories and compares stdout and any generated JSON certificate byte for byte with the expected references for the chosen mode. The runner requires `python-flint==0.9.0` and exits on any mismatch.

The default mode uses the frozen [reader specification](READER-SPEC.md), SHA-256 `ed6c9c174f1a9f322a10add3b73f9ffe26abc31f4e3b621250c1fff31874e2c8`. The original registered specification, SHA-256 `4d3e190b97f8eaf5b8295bf40b66e86a66df72f97999f7831b7fbe1678989525`, is held separately in private custody. Pass `--spec "/path/to/registered/SPEC.md"` to authenticate those exact bytes and use the untouched registered checkers.

The runner pins [the replay manifest](REPLAY-MANIFEST.json), which records SHA-256 values for both versions of every checker and reference output. In reader mode, temporary copies of each affected checker and expected output replace exactly one original scope digest with the reader digest. The runner verifies the resulting hashes. This changes only the scope constant, the stdout scope line and each JSON scope field. The independent scalar verifier and its stdout are identical in both modes. All physical parameters, numerical outputs and acceptance checks are identical across the two modes.

The full-ball verifier is the repaired registered copy with SHA-256 `d4cbf0d87a4d60cb30f3d895d4744104bfe2804ad94709c8c917138f1edb7abf`. Its complete certificate in original-spec mode retains SHA-256 `c28446c31a1600f6f6fccb183cad4b270516723f4c2e587f1fb3800f0b6ca2e8`.

## Printed values

The same command checks the manuscript TeX when included beside the runner under the source directory. A checks-only copy uses the frozen numerical excerpts in PRINTED-BOUNDS.tex. Pass the optional --manuscript argument with a TeX path to check another copy explicitly.

The verifier uses exact rational comparisons on the freshly reproduced intervals. It checks all Table 1 entropy values and the Bob and Eve Holevo values by nearest rounding. It checks both endpoints of the primary and half-damping printed intervals against both implementations and checks the identical-letter and pure-basis controls. For Table 2 it checks the exact contiguous partition, each decimal floor by downward rounding, the common integral threshold and the scaling to the theorem’s entropy bound. The numerical source checks do not replace the written entropy reductions.

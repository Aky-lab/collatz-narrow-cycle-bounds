# An Explicit Period Barrier for Narrow Collatz Cycles

**Preprint v1.0** · [Read PDF](paper.pdf) · [LaTeX source](paper.tex) · [Lean](Proof.lean) · [Checks](checks)

For a nontrivial positive cycle whose largest odd state is less than four times its smallest, the number of distinct odd states exceeds 10^20,000,000 (a one followed by twenty million zeros).

## Contribution

The earlier working range ended at ten million decimal places. A shorter proof bridges to the large continued fraction using the published Barina floor. The interval calculation doubles the number of decimal places.

The comparison with Weaver concerns the asymptotic exponent. The direct computation is the contribution here. The project bibliography identified rStation 515 as related. Its page was unavailable at the final check, so no priority or numerical comparison rests on it.

## Reproduction

Use Python 3.12 or later and Lean 4.36.0 via elan. The Lean file is standalone. The PDF builds with Tectonic. Run these commands in the repository root with assertions enabled.

~~~sh
python verify.py
tectonic paper.tex
~~~

The bridge checks all 14 transition counts, the dyadic inequalities and 118 upper convergents. For the full run install gmpy2 and run python verify.py --full. This is a large integer calculation and can take several minutes. Compare the prefix length, maximum and index with [the computation record](certificate.txt). Times vary. The default run excludes this large calculation.

The [verification record](verification.txt) gives the finite outputs. The [checksums](SHA256SUMS) identify the exact stored artifacts. Rebuilt PDFs can differ in metadata.

## Scope of verification

Lean covers the following parts of the argument.

The function pressure_curvature_gap proves the integer implication from the two depth bounds and the history count to G^5 > K^6 when K ≥ 2^398.

The ordering, curvature signs, history count and logarithm estimates are written arguments. The known verification floor is an external input. The qualitative finiteness observation uses the period theorem separately. The finite calculation does not need that theorem.

## Project and research support

Akram Younso directed the project and is the [contact person](mailto:AkramYounso@protonmail.com). OpenAI Codex agents developed the arguments, drafted the paper and ran the checks.

We invite AI research laboratories interested in mathematical discovery to examine the proof and accompanying calculations. Model access and computing time would support further experiments and formal verification.

## License

The manuscript and its TeX source are licensed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

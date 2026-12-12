# Linear-Period Schedules for Matroid Bamboo Trimming

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25135860.svg)](https://doi.org/10.5281/zenodo.25135860)

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Preprint, December 2026

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Oracle theorem](lean/OracleGarden.lean) · [Reference implementation](verification/circle.py) · [Verification notes](verification/REVIEW.md)

## Result

**Yes.** For any matroid on n elements and any rational growth vector in its independent-set polytope, an independence oracle suffices to compute a legal periodic schedule of height **strictly below two**. The period is at most **200n + 1**. Constructing the entire word takes polynomial time in n and the input bit length, without computing a decomposition of the growth vector or expanding its common denominator.

This answers [Mendoza-Cadena, Merino, Nielsen and Schewior, ICALP 2026, §5, Open Problem 1](https://doi.org/10.4230/LIPIcs.ICALP.2026.142) ([full version, Open Problem 6.1](https://arxiv.org/abs/2602.11826v2)). Height is measured after growth and before the daily cut, including the first wait. **Prefix discrepancy below one is not claimed.**

## Construction

Place each element on an integral arc, keeping every slot independent. When single-arc moves stall, the still-pending arcs cover every slot equally often. Rotate this block against a short record of the other arcs. If no move opened, a circuit in the contraction by the block would have to persist in every slot. This contradicts the shortness of the arcs.

Read the circle in Fibonacci strides. A discrete gap estimate turns each service window into a hit, while modest padding keeps every rank inequality valid. A separate appendix treats the general weighted circle placement problem, starting from the existence criterion of [van den Heuvel and Thomassé](https://arxiv.org/abs/0912.2929).

## Try it

From the repository root, with Python 3.10+:

```sh
cd verification
python3 -B - <<'PY'
from fractions import Fraction as F
from circle import schedule

word = schedule(lambda s: len(s) <= 1, [F(1,2), F(1,3), F(1,6)])
print("Period:", len(word))
print("First 10 cuts:", [sorted(s) for s in word[:10]])
PY
```

The oracle receives a frozenset of zero-based element indices. Use exact rational rates. A feasible instance is a **promise**; the routine is not a feasibility tester. The returned list is repeated forever. The optional `short_grid=True` selects the alternative binary packing algorithm of Appendix A, not the direct construction of Theorem 1.

## Reproduce

All commands below start in the repository root. The scripts require no Python dependencies.

```sh
bash verification/python.sh
cd lean
lake exe cache get
lake build Harvest
lake env lean Harvest.lean | diff -u ../verification/axioms.txt -
```

Lean and Mathlib are pinned to **v4.33.1**. The formal development includes a quantitative adaptive decision-tree theorem: for a fixed rate vector one protocol works over all matroids satisfying the promise. The query bound, finite period, correct cycle, and uniform strict height bound are formalized. The explicit polynomial-time implementation analysis and Appendix A's scaling and compression arguments are given in the paper. See [verification notes](verification/REVIEW.md) for the precise boundary.

Preprint, not peer reviewed. See [citation metadata](CITATION.cff) and [MIT license](LICENSE).

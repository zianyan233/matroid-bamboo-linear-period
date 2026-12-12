# Verification notes

## What was checked

The target is **Open Problem 1**, ICALP 2026 article 142, p. 142:21. The full version numbers it 6.1. The desired algorithm is for all finite matroids, with a rational rate vector promised to be a convex combination of incidence vectors of independent sets. The construction is not given that combination. It outputs a finite period directly and does not require a counter of unbounded size.

* Height is bounded at every **pre-cut** observation, not just at the ends of missed days. The initial stretch is included. The proof does not use the separate assertion identifying missed-day counts with pre-cut recurrence.
* Unit rates are cut every day; zero rates need not be cut. An empty ground set and a fully trimmed instance give a one-day word. For nonempty retained ground sets, singleton rank is positive and the padded target is shorter than the circle.
* At a stall, the simultaneous shift is legal. No assumption of independence of the stalled block is made: rank in its contraction is computed by subtracting the rank of the block, not its cardinality.
* Escape requires two neighboring legal placements and an open endpoint. An endpoint in an illegal placement does not count. In the compressed sweep the first opening is reached by a backwards induction in the stage index.
* A second stalled pass cannot leave a proper pending set containing the root: subtracting its multiple of the circumference from the block's multiple would contradict the non-root residue condition.
* The rounding ceiling is intentional. The integral Fibonacci envelope bounds the gap **minus one**, and strict inequality then implies the rounded length covers the gap. A uniform maximum uses finiteness of the ground set.
* Formula (9) counts independence queries of the construction, not optional validation assertions. All query sets are public functions of previous replies. The binary scaling and sign-compression algorithms in the appendix are not needed for the main result.

## Formal map

| Modules | Content |
| --- | --- |
| RankOracle, Propagation, Sweep | Finite rank axioms; closure exchange; persistence in a contraction; bounded escape theorem. |
| Slots, Greedy, Trail, Connect, Augment, Stage | Arcs and volume; legality of individual shifts; history of a greedy pass; unit increase, residue conditions, placement. |
| Circle, FibStep, Heights | Cyclic hit lemma; paired modular Fibonacci jumps and the two-parameter integer estimate; rank-safe padding. |
| Service, Restricted, Garden | Service windows; deletion and contraction; generic convex-hull promise to an independent schedule of uniform height strictly below two. |
| Protocol, Rescue, Budget | Adaptive batch-query rules and two guarded passes with an explicit polynomial query count. |
| Routing, OracleGarden | Minor-oracle simulation and the finite-word theorem `Bamboo.oracle_garden`. |
| Harvest | 103 public theorem dependency reports. |

The timing and bit-length argument for finite table operations on rational inputs is in §6. The appendix and the Python implementation are not presented as a formally extracted program. A reflection interchanges predecessor directions in the Lean and Python coordinates.

## Replay

Two fresh project builds against the same pinned Mathlib dependencies succeeded with warnings treated as errors. The local run took 33.711 seconds; a separate run took 37.852 seconds. The 103 dependency reports comprise 91 using the standard trio, nine using only propositional extensionality and quotient soundness, and three using no axioms. See [axioms.txt](axioms.txt).

The Python checks use the standard library only. The fixtures are deterministic; a separate rerun reproduced the three JSON files byte for byte.

* [all_small.py](all_small.py): constructs every labelled matroid on one through four elements from heredity and augmentation. Tests every rooted placement satisfying Lemma 2 on one through four slots up to simultaneous rotation: 114,143 calls per implementation, 408 rigid stalls, 150 inner shifts. Rebuilds columns by bitmasks independently of the interval code and compares dense and event-timed sweeps.
* [regression.py](regression.py): explicit primary schedules including loops, unit rates, the Vámos matroid, and denominator 2^250; 1,270 uniform weighted instances and 35 represented-matroid tests over three prime fields. The alternative algorithm checks 20,766 service days and reaches a skipped turn numbered 2,944.
* [lifting.py](lifting.py): exact Fibonacci-gap cross-checks and integral endpoint reconstruction, including ties, collapsed charts, wraps, genuinely changed proportions, and a start forced to the boundary. The Frank–Tardos algorithm itself is cited, not implemented here.

Passing a finite test is not the proof of the general result.

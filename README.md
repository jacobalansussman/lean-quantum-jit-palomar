# Quantum routing and single-ancilla faults in Lean 4

A routing pass can put every gate on a working coupler and still send a later gate to the wrong qubit. In error correction, even a schedule that measures the intended stabilizer can spread an ancilla fault farther than necessary. These failures call for different checks.

This repository accompanies Jacob Sussman’s [*Verifying Quantum Circuit Rewrites in Lean 4*](https://hexagonmath.org/abs/2612.05080v1) (Hexagon 2612.05080, version 1). It ports the 20-module [`lean-quantum-jit` library](https://github.com/jacobalansussman/lean-quantum-jit/tree/86a5709f15b42c49a5ad7e4c1eee85f944e4c15f/lean) from Lean 4.20.0 to 4.37.1 and adds one module, [VerifiedRouter](QuantumJIT/VerifiedRouter.lean), whose results are not in version 1 of the paper. The [statement file](Challenge.lean) defines the mathematical objects in Lean core. The [solution](Solution.lean) proves fourteen statements using the library. The [comparison configuration](comparator.json) lists the exact claims. A [second configuration](comparator.supporting.json) compares seven supporting statements.

## What the proofs establish

| Source | Result | Proofs |
| --- | --- | --- |
| Paper, Section 3, routing | For arbitrary register width, a one-way CNOT route and two-sided CNOT and ZZ routes along given paths preserve every output amplitude up to the specified permutation. Each chain has distinct vertices and the two chains are disjoint. | [Permuted](QuantumJIT/Permuted.lean) |
| Not in the paper: search | Breadth-first search on an undirected edge list returns a path with distinct vertices whose length is the graph distance, and it succeeds whenever a walk exists. | [VerifiedRouter](QuantumJIT/VerifiedRouter.lean) |
| Not in the paper: router | `routeCircuit` routes a circuit gate by gate from any starting layout. On a connected graph it succeeds. Its output uses only listed couplers and has the amplitudes of the input circuit up to the returned permutation. On a graph of diameter at most `D ≥ 1` it emits at most `3D − 2` two-qubit gates per two-qubit gate of the input. | [VerifiedRouter](QuantumJIT/VerifiedRouter.lean) |
| Not in the paper: SWAP count for one gate | Let two distinct qubits sit at graph distance `d`. Any list of SWAPs along listed couplers that makes them adjacent has at least `d − 1` entries. For a CNOT, `routeGate` emits exactly `d − 1` such SWAPs (three CNOTs each) followed by the final CNOT, totaling `3d − 2` two-qubit gates. | [VerifiedRouter](QuantumJIT/VerifiedRouter.lean) |
| Not in the paper: light cone | For unsigned Pauli masks, a circuit whose two-qubit gates act on couplers needs at least `d` of them to take a Pauli supported on one site to one with support on a site at distance `d`. | [VerifiedRouter](QuantumJIT/VerifiedRouter.lean) and [Pauli](QuantumJIT/Pauli.lean) |
| Paper, Section 8.1, error correction | For each of two weight-six checks, both orders measure the same Pauli masks up to sign. Grouping the gauge triples reduces the worst residual data weight from 2 to 1 for each check. | [QEC](QuantumJIT/QEC.lean) and [Pauli](QuantumJIT/Pauli.lean) |

The second configuration covers the rest of Section 3.

| Source | Result | Proofs |
| --- | --- | --- |
| Paper, Section 3, connectivity | The packed lookup returns `false` on missing buckets and reserves `0xff` as an unused neighbor sentinel distinct from qubit 0. Under `PackedAdj.SoundFor buckets liveEdges`, both two-sided routes pass the packed checker and `pHardwareValid liveEdges` when the SWAP edges work in both directions and the final pair passes the directed lookup. | [Permuted](QuantumJIT/Permuted.lean) and [Parametric](QuantumJIT/Parametric.lean) |
| Paper, Section 3, cost | On a path of `k ≥ 2` edges, a layout-preserving CNOT bridge uses `4k − 4` CNOTs. Either SWAP route uses `3k − 2`. The two-sided ZZ route has `3k` symbolic gates, including one RZ. | [GateCounts](QuantumJIT/GateCounts.lean) |

These seven statements were in the main comparison until the router was added. The registry limits a statement file to 1,000 lines, and with a docstring on every definition the file for all twenty-one statements exceeds that. A repository may carry several configurations, so nothing was dropped. The second statement file is [SupportingChallenge.lean](SupportingChallenge.lean), with proofs in [SupportingSolution.lean](SupportingSolution.lean).

For the error-correction row, the proof tests an X, Y or Z fault on the ancilla at every gate boundary, clears the ancilla and minimizes data weight over four local operators. It treats one extraction at a time on a specified 5 × 5 patch. The repeated-round simulations in the paper are separate experiments.

Amplitude equality is conditional on the stated `PhaseModel` laws. The library constructs an eight-phase instance, `PhaseModel.cliffordT`. The comparison makes no assertion about arbitrary real-angle hardware, native gate decomposition, depth, decoder performance or code distance.

The router results have limits that the table does not show.

- The router is greedy. It handles one gate at a time and moves only the first qubit of each two-qubit gate along a shortest path. The `3D − 2` bound is a worst case. No statement says the routed circuit is optimal.
- The SWAP count is minimal for a single gate, from a fixed layout, among strategies that bring the two qubits together by SWAPs and then apply the gate. Matching tightness is proved for CNOT only. Each inserted routing SWAP expands to three CNOTs (counting as three two-qubit gates), whereas a `SWAP` gate in the input circuit itself counts as one.
- Completeness of `routeCircuit` assumes that every one of the `n` sites is connected. A device with a disabled qubit does not meet that hypothesis.
- The light-cone bound is about the masks that `conjCircuit` computes on the `Gate` syntax. The library has no theorem relating `conjCircuit` to the amplitude semantics `evalPCircuit`, so the bound says nothing about the routed circuits above. It applies to a circuit that must put support on a fixed site, such as an in-place CNOT. It does not bound an implementation that is correct only up to a permutation of its outputs. Its Clifford hypothesis is not used by the proof, because the mask update treats T as the identity.
- No literature search was made for these results and no novelty is claimed.

## Reproduce the checks

Use the [pinned Lean toolchain](lean-toolchain). The comparison also needs Linux, Python 3, Bubblewrap and an unprivileged account with user namespaces enabled. There are no external Lean packages.

```sh
lake build
lake env lean AxiomSweep.lean
./scripts/verify.sh
./scripts/verify.sh comparator.supporting.json
```

The twenty-one `sorry` warnings, fourteen in `Challenge.lean` and seven in `SupportingChallenge.lean`, mark the statements supplied to Comparator. The solution files and the proof library contain no proof holes. The axiom audit imports all 21 proof modules with their bodies visible. It fails on an incomplete module set, a declared axiom or a theorem using an axiom outside `propext`, `Quot.sound` and `Classical.choice`. Generated declarations vary by Lean version. Use the original 4.20.0 project to reproduce the paper’s theorem counts.

The comparison script starts in a fresh directory, enables the bundled NanoDa and con-ron kernels alongside Lean’s kernel and leaves the submitted configuration unchanged. It checks the statements and their definitions. Mechanical checking cannot establish that a model captures every relevant feature of an experiment.

## Provenance and preflight

[Formalization metadata](formalization.yaml) records the scope, source tree, related formalizations, automation and review status. Of the twelve statements taken from the original project, nine signatures are verbatim; the two meet-in-the-middle hardware-validity theorems add `PackedAdj.SoundFor` against `liveEdges` and conclude `pHardwareValid`, and `same_checks` collects the measurement conclusions of four existing proofs. The port uses explicit module exports, adjusts simplification proofs and groups definitions that share a generated list matcher. The router module and its nine statements were written for this repository by an AI agent. A second agent reviewed that version and revised the statement files, metadata and `routeGate_cx_optimal`; the first agent then cross-reviewed those revisions, re-ran Lake, the axiom and schema checks, and the second agent's statement-closure script, and completed the final prose pass. No human review is claimed.

Comparator has not been run on the present tree. Before the statement files reached their present form, an earlier version of the router comparison was accepted by Comparator without its sandbox, on macOS, with all three kernels. The present files were checked with a script that compares every statement, and each project constant it depends on, between the statement and solution environments.

The manual [GitHub workflow](.github/workflows/palomar-preflight.yml) runs the pinned Palomar mechanical preflight for `comparator.json` on a public commit when a responsible author or maintainer confirms that role. Preflight and [registry submission](https://submit.palomar-registry.org/) are separate steps. See the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

[MIT license](LICENSE)

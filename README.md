# Quantum routing and single-ancilla faults in Lean 4

A routing pass can put every gate on a working coupler and still send a later gate to the wrong qubit. In error correction, even a schedule that measures the intended stabilizer can spread an ancilla fault farther than necessary. These failures call for different checks.

This repository accompanies Jacob Sussman’s [*Verifying Quantum Circuit Rewrites in Lean 4*](https://github.com/jacobalansussman/lean-quantum-jit/blob/86a5709f15b42c49a5ad7e4c1eee85f944e4c15f/paper/main.pdf). It ports the 20-module [`lean-quantum-jit` library](https://github.com/jacobalansussman/lean-quantum-jit/tree/86a5709f15b42c49a5ad7e4c1eee85f944e4c15f/lean) from Lean 4.20.0 to 4.37.1. The [statement file](Challenge.lean) defines the mathematical objects in Lean core. The [solution](Solution.lean) proves twelve statements using the ported library. The [comparison configuration](comparator.json) lists the exact claims.

## What the proofs establish

| Paper | Result | Proofs |
| --- | --- | --- |
| Section 3, routing | For arbitrary register width, a one-way CNOT route and two-sided CNOT and ZZ routes preserve every output amplitude up to the specified permutation. Each chain has distinct vertices and the two chains are disjoint. | [Permuted](QuantumJIT/Permuted.lean) |
| Section 3, connectivity | The packed lookup returns `false` on missing buckets and reserves `0xff` as an unused neighbor sentinel distinct from qubit 0. Under `PackedAdj.SoundFor buckets liveEdges`, both two-sided routes pass the packed checker and `pHardwareValid liveEdges` when the SWAP edges work in both directions and the final pair passes the directed lookup. | [Permuted](QuantumJIT/Permuted.lean) and [Parametric](QuantumJIT/Parametric.lean) |
| Section 3, cost | On a path of `k ≥ 2` edges, a layout-preserving CNOT bridge uses `4k − 4` CNOTs. Either SWAP route uses `3k − 2`. The two-sided ZZ route has `3k` symbolic gates, including one RZ. | [GateCounts](QuantumJIT/GateCounts.lean) |
| Section 8.1, error correction | For each of two weight-six checks, both orders measure the same Pauli masks up to sign. Grouping the gauge triples reduces the worst residual data weight from 2 to 1 for each check. | [QEC](QuantumJIT/QEC.lean) and [Pauli](QuantumJIT/Pauli.lean) |

For the last row, the proof tests an X, Y or Z fault on the ancilla at every gate boundary, clears the ancilla and minimizes data weight over four local operators. It treats one extraction at a time on a specified 5 × 5 patch. The repeated-round simulations in the paper are separate experiments.

Amplitude equality is conditional on the stated `PhaseModel` laws. The library constructs an eight-phase instance. The comparison makes no assertion about arbitrary real-angle hardware, native gate decomposition, depth, decoder performance or code distance.

## Reproduce the checks

Use the [pinned Lean toolchain](lean-toolchain). The comparison also needs Linux, Python 3, Bubblewrap and an unprivileged account with user namespaces enabled. There are no external Lean packages.

```sh
lake build
lake env lean AxiomSweep.lean
./scripts/verify.sh
```

The twelve `sorry` warnings in `Challenge.lean` mark the statements supplied to Comparator. `Solution.lean` and the proof library contain no proof holes. The axiom audit imports all 20 proof modules with their bodies visible. It fails on an incomplete module set, a declared axiom or a theorem using an axiom outside `propext`, `Quot.sound` and `Classical.choice`. Generated declarations vary by Lean version. Use the original 4.20.0 project to reproduce the paper’s theorem counts.

The comparison script starts in a fresh directory, enables the bundled NanoDa and con-ron kernels alongside Lean’s kernel and leaves the submitted configuration unchanged. It checks the statements and their definitions. Mechanical checking cannot establish that a model captures every relevant feature of an experiment.

## Provenance and preflight

[Formalization metadata](formalization.yaml) records the scope, source tree, related formalizations, automation and review status. Nine compared theorem signatures are verbatim from the original project; the two meet-in-the-middle hardware-validity theorems add `PackedAdj.SoundFor` against `liveEdges` and conclude `pHardwareValid`, and `same_checks` collects the measurement conclusions of four existing proofs. The port uses explicit module exports, adjusts simplification proofs and groups definitions that share a generated list matcher.

The manual [GitHub workflow](.github/workflows/palomar-preflight.yml) runs the pinned Palomar mechanical preflight on a public commit when a responsible author or maintainer confirms that role. Preflight and [registry submission](https://submit.palomar-registry.org/) are separate steps. See the [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).

[MIT license](LICENSE)

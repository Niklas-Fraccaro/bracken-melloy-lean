# The Bracken–Melloy Operator

This Lean library formalizes Niklas Fraccaro's *The Bracken–Melloy Operator:
Essential Spectrum, Existence and Simplicity*.

## Main theorems

- [`theorem_1_1`](BrackenMelloy/Main.lean#L29) constructs the unique bounded self-adjoint extension, identifies its essential spectrum as $[-1,0]$, and proves that its positive spectral maximum is an isolated eigenvalue of finite multiplicity.
- [`theorem_1_2`](BrackenMelloy/Main.lean#L63) proves the existence and uniqueness of entire eigenfunction representatives for nonzero eigenvalues, and the simplicity of positive eigenvalues.
- [`corollary_1_3`](BrackenMelloy/Main.lean#L129) characterizes the unit maximizers as phase multiples of a unique real eigenfunction normalized to be positive at zero.

See the [formalization notes](verification/FORMALIZATION.md) for the comparison with the paper.

## Reproducibility

Requires Git and elan. The project pins Lean `4.37.0-rc2` and Mathlib.

```sh
git clone https://github.com/Niklas-Fraccaro/bracken-melloy-lean.git
cd bracken-melloy-lean
lake exe cache get
./build.sh
```

The final command builds the library and checks that its declarations depend
only on `propext`, `Classical.choice`, and `Quot.sound`.
See [Audit.lean](Audit.lean).

## Verification

[![Lean verification](https://github.com/Niklas-Fraccaro/bracken-melloy-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Niklas-Fraccaro/bracken-melloy-lean/actions/workflows/lean.yml)

The workflow starts from a fresh Linux checkout, uses the Mathlib cache, and
runs the same build and axiom audit.

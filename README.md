# The Bracken–Melloy Operator

Lean formalization of Niklas Fraccaro's *The Bracken–Melloy Operator:
Essential Spectrum, Existence and Simplicity*.

## Main theorems

[`Main.lean`](BrackenMelloy/Main.lean) proves that the essential spectrum is
$[-1,0]$, a maximizing eigenfunction exists, and every positive eigenvalue is simple.

## Reproducibility

Requires Git and elan. Lean `4.37.0-rc2` and Mathlib are pinned.

```sh
git clone https://github.com/Niklas-Fraccaro/bracken-melloy-lean.git
cd bracken-melloy-lean
lake exe cache get
./build.sh
```

## Verification

[![Lean verification](https://github.com/Niklas-Fraccaro/bracken-melloy-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Niklas-Fraccaro/bracken-melloy-lean/actions/workflows/lean.yml)

The [axiom audit](BrackenMelloy/Audit.lean) permits only `propext`,
`Classical.choice`, and `Quot.sound`.

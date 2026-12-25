# Contributing

Thanks for your interest in contributing to this Burnside problem research repository!

## Where Help Is Most Useful

- Proving `γ_6 = {1}` directly in an arbitrary 2-generator exponent-4 group `G` (to drop the nilpotency hypothesis from `B_2_4_finite_of_nilpotent`).
- Extending Sanov's theorem formalization (`B(m, 4)`) to arbitrary `m`.
- Faster or cleaner Todd-Coxeter / Knuth-Bendix strategies and Lean 4 certificates for `B(2, 5)`.
- Documentation, refactoring, and proof cleanup.

## Proof Standards

For Lean 4 contributions under `Lean research/Main/BurnsideFiniteness/`:

1. Target **Lean 4.37.0** with no Mathlib dependency.
2. Zero `sorry`, zero `sorryAx`, zero `native_decide`, and zero custom axioms.
3. Verify new theorems with `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound` should appear).
4. Leave existing sequential logs in `Lean research/Logs/` untouched.

## Submitting Changes

1. Fork the repository and create a feature branch.
2. Make your changes and verify they compile cleanly in Lean 4 / Rust.
3. Open a pull request describing the theorem or tool change and its verification output.

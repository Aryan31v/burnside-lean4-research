Untouched Sub problems to Target with AI

- **Lower Bounds on \(\vert{}B(2,5)\vert{}\) via AI-Guided Coset Enumeration:**  
    While the largest finite quotient of B(2,5)—the restricted Burnside group R(2,5)—is known to have order 5³⁴, whether B(2,5) = R(2,5) is unknown. Finding new finite quotients of B(2,5) larger than 5³⁴ (or proving that specific small extensions collapse) is an open computational frontier where reinforcement learning (RL) can optimize Todd–Coxeter coset table definitions.
- **ML-Guided Knuth–Bendix Completion for Burnside Quotients:**  
    Standard rewriting systems blow up on relations of the form w⁵ = 1. Training an RL agent or sequence model to select optimal critical pairs (S-polynomials/overlaps) or term orderings to find confluent rewriting systems for **specific quotients of B(2,5) or B(2,7)** is largely unexplored.
- **Improving Upper/Lower Bounds on Solved Exponents:**  
    For odd exponents, Novikov–Adian proved B(m, n) is infinite for n ≥ 665 (later refined to n ≥ 101 or similar thresholds in specific papers, while even exponents sit at n ≥ 8000). Using an automated theorem prover or symbolic AI to tighten the combinatorial cancellation constants in small-cancellation arguments for intermediate exponents (e.g., bringing the even exponent bound down from 8000) is a concrete, modular goal.
- **Auto-Formalizing Classical Burnside Proofs in Lean 4:**  
    While Burnside's \(p^{a}q^{b}\) theorem is formalized, the proofs that **B(m,4) and B(m,6) are finite** (Sanov and Hall) are not yet fully formalized in Lean 4. Using an LLM-assisted prover (like DeepSeek-Prover or Lean Copilot) to formalize Hall's finiteness proof for B(m,6) would be a major, untouched contribution to formal mathematics.

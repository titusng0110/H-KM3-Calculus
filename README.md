# Hohfeld-McCarthy Calculus (HMC)

HMC evaluates one legal snapshot. Rules establish Hohfeldian relations or
emit institutional actions. Boolean observations describe what happened
in that tick. TDNU describes which legal positions are active, defeated,
dormant, or undefined.

- [Haskell specification](frontend/README.md) describes the public syntax,
  fact matching, Hohfeldian opposites, and the observation and query API.
- [Precedence and component defeat](frontend/README.md#source-jurisdictions-and-precedence)
  explains exceptions, revival, and exclusions of joint duties and powers.
- [Validation and evaluation order](frontend/README.md#validation-invariants)
  documents every diagnostic and the extended dependency graph.
- [Worked Symboleo meat sale](frontend/example/README.md)
  follows payment default, suspension, resumption, and termination through
  observed changes in the contract's facts.
- [Lean 4 TDNU model and proofs](proof/README.md) covers the current snapshot
  evaluator, the theorem inventory and axiom listings, and cross-language
  conformance.

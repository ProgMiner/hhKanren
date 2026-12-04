
First-Order Hereditory Harrop (FOHH) formula with the `rule` construction research

Directory layout:
- immutable reference sources: `sources/`
- python implementation: `python/`
- verification code: `verification/`
  - immutable final goal statement: `GOAL.md`
  - a directory for side files such as examples and assumption check: `tests/`

## Special rules for `verification/`

- No need to formalize the python code directly.
- All definitions/lemmas must be coqdoc-ed in Russian to form a coupled book/paper
- Place intrinsic laws next to the definition they describe. Put genuine
  bridges in the earliest layer that can see both objects without a cycle
- Keep library-only helpers in `verification/Utils.v`, with no project imports
- Keep corollaries that specialize a general induction principle to expose
  a concrete statement as an interface; do not treat them as redundant aliases
- Partial statements are forbidden - to go incrementally, just place "admit" in unfinished parts
- Filenames must be prefixed with the full path concatenation:
  e.g. `Unification/UnificationCompleteness.v`;
  the rule isn't necessary under `tests` and `extraction`

## Rocq readability and size

- Remove an alias or helper only after checking its callers, documentation,
  extraction, and proof interface. A low reference count alone is not a reason
  to remove a named contract. Share an argument only when it has the same
  hypotheses and conclusion in each use.
- Use a transparent `Definition` for a named operation or predicate, including
  specializations of shared traversals. Do not replace these definitions with
  `Notation` just to reduce the declaration count.
- Introduce technical terms before relying on them. Name definitions and laws
  for what they say or compute, not for a later proof or the first client.
- Use Russian coqdoc to explain the purpose of a statement, the role of its
  assumptions, or the proof idea. Do not narrate individual tactics or repeat
  a theorem's statement in several places.
- Prefer short, named proof steps for distinct mathematical facts. Use compact
  tactics for routine branches, not to hide a choice of witness, invariant,
  or dependency between cases.
- Keep new or edited lines near 80 columns. Break a long statement at binders,
  premises, and conclusions; do not reflow unrelated proofs or trade useful
  whitespace for a lower line count.

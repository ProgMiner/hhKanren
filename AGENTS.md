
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
  bridges in the earliest layer that can see both objects without a cycle.
- Keep library-only helpers in `verification/Utils.v`, with no project imports.
- Keep corollaries that specialize a general induction principle to expose
  a concrete statement as an interface; do not treat them as redundant aliases.
- Partial statements are forbidden - to go incrementally, just place "admit" in unfinished parts

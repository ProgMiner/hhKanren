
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
- Partial statements are forbidden - to go incrementally, just place "admit" in unfinished parts

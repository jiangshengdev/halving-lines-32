# Authorship and scope of review

For mathematical corrections or problems reproducing the proof, [open a GitHub issue](https://github.com/jiangshengdev/halving-lines-32/issues) or email [jiangshengdev@outlook.com](mailto:jiangshengdev@outlook.com). Include the paper version and section or the proof commit, command and diagnostic. Remove private details before posting.

Jiang Sheng directed the research, chose the problem and requested independent checks and public release. The manuscript and Lean formalization were AI-generated under his direction. He has not independently verified the full proof. The [Hexagon v3 record](https://hexagonmath.org/2612.10754v3) reports “Human understanding: no parts”.

OpenAI Codex developed the 32-point argument, found the integer witness, implemented the Lean proofs and reproducibility tools, and ran the source-proof checks. The 30-point and 28-point dependencies have their own [H30](https://github.com/jiangshengdev/halving-lines-30/blob/e1664c055436df976706a2aee1c1f8eaae580ddc/CONTRIBUTIONS.md) and [H28](https://github.com/jiangshengdev/halving-lines-28/blob/0142fc7493bbbba475e6475d66f8d9d518290e05/CONTRIBUTIONS.md) credits. Adam Henriksson supplied the earlier 30-point construction through his published work. See [NOTICE.md](NOTICE.md).

Separate Gemini and Claude sessions reviewed the underlying mathematical argument before release. These were AI reviews. Those reviews did not validate the release workflow or the manuscript. No human peer review is claimed. No endorsement by a model provider is implied.

The mathematical question, the correspondence between ordinary geometry and the formal statement, and machine checking of the resulting terms are separate review tasks. See the [proof guide](audit/guide.md) and [machine-checking boundary](audit/README.md). The project makes no priority claim.

For a reproducible report, identify the commit or the SHA-256 of `SHA256SUMS`, the theorem or path, and the command and diagnostic. Omit credentials and account details.

## Citation

For the paper, cite [Jiang Sheng](https://orcid.org/0009-0006-4414-2264) (family name Jiang), *The maximum number of halving lines on 32 points*, [Hexagon 2612.10754v3](https://hexagonmath.org/2612.10754v3), 1 January 2027. The paper is licensed under [CC BY 4.0](preprint/LICENSE).

For the Lean proof, cite Jiang Sheng, *The maximum number of halving lines on 32 points*, software version 1.0.0, commit [`5e5b24360fdceff12190b96bad8b2d2a25629fcd`](https://github.com/jiangshengdev/halving-lines-32/tree/5e5b24360fdceff12190b96bad8b2d2a25629fcd). This is the historical proof snapshot cited in the paper. The [MIT license](LICENSE) and [third-party notices](NOTICE.md) describe the terms of reuse.

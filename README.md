# Finiteness properties in automatic graphs — Lean formalization

Formal proof companion to **The Arithmetical Complexity of Finiteness Properties in Automatic Graphs**, by **Cha Zhengxuan**.

This repository contains the source of a Lean formalization of the computability-theoretic classification of finiteness properties of synchronous word-automatic graphs. It includes effective constructions of automata, not only abstract graph-level statements.

## Start here

| Reader goal | Entry point |
|---|---|
| Understand the main proof in minutes | [Guided reading path](docs/READING_GUIDE.md) |
| Locate a particular result | [Theorem index with source links](docs/THEOREMS.md) |
| Browse all 239 modules by topic | [Complete module index](docs/MODULES.md) |
| Inspect the actual import graph | [Dependency table (TSV)](docs/DEPENDENCIES.tsv) |
| Run the formalization | [Reproduction instructions](#reproduce-the-proofs) |
| Inspect the original evidence | [Audit records](audit/) |

The proof files retain their original flat namespace layout to preserve the audited import paths. Navigation is grouped into seven research topics, with every module indexed exactly once.

## Main results

| Problem | Classification | Main Lean entry point |
|---|---|---|
| Bounded size of finite cliques | Σ⁰₁-complete | [`PrimClique.bcl_sigma_complete`](lean/StandardBCL.lean#L86) |
| Unbounded size of finite cliques | Π⁰₁-complete | [`PrimClique.unbounded_pi_complete`](lean/StandardBCL.lean#L89) |
| Ordinary finite colorability | Σ⁰₂-complete | [`FCComplete.sigmaTwoComplete`](lean/FCComplete.lean#L100) |
| Regular finite colorability | Σ⁰₁-complete | [`V05.RC_sigma_complete`](lean/ClassificationV05.lean#L17) |
| Recognizable separability | Σ⁰₁-complete | [`V05.RS_sigma_complete`](lean/ClassificationV05.lean#L20) |

The joint classification is [`V05.main_classifications`](lean/ClassificationV05.lean#L33). The explicit answers to the three conjectures of Barceló, Figueira and Morvan (MFCS 2023, Section 7) are given by [`V05.conjectures_7_1_to_7_3`](lean/ConjecturesV05.lean#L10). See [the theorem index](docs/THEOREMS.md) for structural restrictions, quantitative statements and their precise scope. The original paper posing the conjectures is [Separating Automatic Relations](https://doi.org/10.4230/LIPIcs.MFCS.2023.17).

## Reproduce the proofs

Use Linux, macOS with GNU utilities, or WSL on Windows. The original verification procedure uses Bash and a separate, pinned Mathlib checkout. Install Git, Python 3, and [elan](https://github.com/leanprover/elan). The Lean toolchain is **4.19.0**; Mathlib is pinned to commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (including its existing dependency manifest).

From the repository root:

```bash
sha256sum -c SOURCE_SHA256SUMS
bash scripts/setup-mathlib.sh "$HOME/mathlib4-automatic-graphs"
export MATHLIB_ROOT="$HOME/mathlib4-automatic-graphs"
set -o pipefail
bash check.sh 2>&1 | tee replay.log
python3 audit/verify_final_logs.py order.txt replay.log
```

The setup script obtains the exact Mathlib commit and its dependency cache. The verifier creates a fresh temporary project output directory, rejects pre-existing project `.olean` files, compiles each module in `order.txt` with warnings treated as errors, and replays safe declarations in the kernel. This is the supplied verification route; a bare `lake build` in this repository is not the intended command. The upstream Mathlib cache may be reused, but the project's own build artifacts are not reused.

The original audit reported **239 source modules, 9,172 safe declarations and 6,013 theorem declarations** (including automatically generated declarations). These counts are not numbers of independent research theorems. The replay script rejects local project axioms and checks that theorem dependencies are limited to Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

## Audit evidence and release scope

The `audit/` directory contains the original complete-build/replay log, module and axiom tables, and a log reconciliation script. To check the archived log without running Lean:

```bash
python3 audit/verify_final_logs.py order.txt audit/R09_full_clean.log
```

Log checking is not a substitute for an independent kernel run. The public-repository packaging step checked source hashes, module order, and the archived log; it did not perform a new Lean build. A manually triggered GitHub Actions workflow is provided for future reproduction; its success is not assumed.

All 239 proof-source files and the original verification entry points are preserved byte for byte from the archived formalization. Historical identifiers in the source (such as `V05`, `FC`, `C2`, and `ReplayA07`) are kept for exact proof references and reproducibility. Private research notes, correspondence, and unrelated projects are excluded. The paper is not bundled in this code-only repository package.

## Repository layout

- `lean/`: all formalized definitions, reductions, and proofs, with stable original imports.
- `order.txt`, `check.sh`, `ReplayA07.lean`: original build/replay sequence and kernel-audit driver.
- `scripts/`: dependency setup and static archive validation.
- `docs/`: theorem navigation and reproduction notes.
- `audit/`: original audit evidence and its verifier.
- `SOURCE_SHA256SUMS`: original-source integrity manifest.

## Authorship and AI disclosure

Generative AI contributed substantially to proof development, writing, formalization, and internal checking. The archived audit records internal kernel verification, not external peer review. Independent reproduction and scholarly feedback are welcome. The corresponding manuscript is not represented here as accepted by a conference or journal.

## License

No source-code license has been selected in this package. Do not infer an open-source license from public visibility; the author should select an appropriate license before authorizing reuse. Mathlib and Lean remain subject to their own upstream licenses; their source trees are not redistributed here.

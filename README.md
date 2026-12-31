# grue

*English | [日本語](#日本語)*

Research and notes on the grue paradox (Goodman's new riddle of induction).

## Contents

- **Paper** (`./Paper/`)
  - [*Reducing the New Riddle to the Old*](./Paper/Reducing_the_New_Riddle_to_the_Old.pdf) (English translation)
  - [『投射の虚実と、問いの還流』](./Paper/投射の虚実と、問いの還流.pdf) (Japanese original)
- **Lean 4 Formalisation** (`./Lean/`)
  - [`Lean/`](./Lean/) — A self-contained Lean 4 (`v4.36.0`) formalisation of the paper's core argument (§§2.2–5.1), metatheoretic properties of Projection Analysis (§3.4), and worked examples and variants (§§3, 6, 7), with no external dependencies such as Mathlib (527 hand-written theorems; no `sorry`, no custom axioms).
  - Overview and file structure: [`Lean/README.md`](./Lean/README.md)
  - Paper correspondence table: [`Lean/PAPER_MAPPING.md`](./Lean/PAPER_MAPPING.md)

## Quick Start (Lean 4)

If [elan](https://github.com/leanprover/elan) is installed, you can build and verify all proofs from the `Lean/` directory (Lean `v4.36.0` will be fetched automatically according to `Lean/lean-toolchain`):

```bash
cd Lean
lake build
lake env lean Audit.lean
```

## Note

The philosophical argument and content of the paper are entirely the author's own work, for which the author takes full responsibility. The English translation and the Lean 4 formalisation were produced largely with the assistance of large language models under the author's supervision. While all formal proofs are mechanically verified by the Lean 4 kernel, the author does not claim exhaustive line-by-line review of the code or the translation; should any discrepancy in nuance arise, the original Japanese paper should be treated as authoritative.

## 日本語

グルーのパラドックス（グッドマンの帰納法の新謎）に関する論考と形式化の記録です。

### 内容

- **論文** (`./Paper/`)
  - [『投射の虚実と、問いの還流』](./Paper/投射の虚実と、問いの還流.pdf)（日本語正文）
  - [*Reducing the New Riddle to the Old*](./Paper/Reducing_the_New_Riddle_to_the_Old.pdf)（英訳）
- **Lean 4 形式化** (`./Lean/`)
  - [`Lean/`](./Lean/) — 論文の本質的論証（§§2.2–5.1）・投射解析のメタ理論的性質（§3.4）・諸例および変種（§§3, 6, 7）を、外部ライブラリ（Mathlib 等）に依存しない純粋な Lean 4（`v4.36.0`）で形式化した一式（手書き 527 定理、`sorry`・独自公理なし）。
  - 概要・ファイル構成: [`Lean/README.md`](./Lean/README.md)
  - 論文との対応表: [`Lean/PAPER_MAPPING.md`](./Lean/PAPER_MAPPING.md)

### クイックスタート（Lean 4）

[elan](https://github.com/leanprover/elan) が導入されていれば、`Lean/` ディレクトリで以下を実行して全証明をビルド・検証できます（Lean `v4.36.0` は `Lean/lean-toolchain` に従って自動取得されます）。

```bash
cd Lean
lake build
lake env lean Audit.lean
```

### 注記

本論文の哲学的論証および内容はすべて著者自身によるものであり、その文責は著者にあります。英訳および Lean 4 による形式化は、著者の監督のもとで大半を大規模言語モデル（LLM）の補助により作成したものです。形式証明はすべて Lean 4 のカーネルによって機械的に検証されていますが、コードや英訳の細部に至る完全な精査までは保証していません。ニュアンス等に相違が生じた場合は、日本語版の論文を正文として扱ってください。

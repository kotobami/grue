# grue

Research and notes on the grue paradox (or Goodman's new riddle of induction).

## Contents

- **論文 / Paper** (`./Paper/`)
  - [『投射の虚実と、問いの還流』](./Paper/投射の虚実と、問いの還流.pdf)
  - [*Reducing the New Riddle to the Old*](./Paper/Reducing_the_New_Riddle_to_the_Old.pdf)
- **Lean 4 形式化 / Formalization** (`./Lean/`)
  - [`Lean/`](./Lean/) — 論文の本質的論証（§§2.2–5.1）・投射解析のメタ理論的性質（§3.4）・諸例（§§3, 6, 7）を、外部ライブラリ（Mathlib 等）に依存しない純粋な Lean 4（`v4.36.0`）で形式化した一式（全 532 定理、`sorry`・独自公理なし）。
  - 概要・ファイル構成: [`Lean/README.md`](./Lean/README.md)
  - 論文との対応表: [`Lean/論文との対応表.md`](./Lean/論文との対応表.md)

## Quick Start (Lean 4)

[elan](https://github.com/leanprover/elan) が導入されていれば、`Lean/` ディレクトリで以下を実行して全証明をビルド・検証できます（Lean `v4.36.0` は `Lean/lean-toolchain` に従って自動取得されます）。

```bash
cd Lean
lake build
lake env lean Audit.lean
```
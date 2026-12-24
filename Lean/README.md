# Grue — Lean 4 Formalization

この資料は、拙稿『投射の虚実と、問いの還流』（英題: *Reducing the New Riddle to the Old*）について、その本質的論証（§2.2–§5.1）、投射解析のメタ理論的性質（§3.4）、および諸例（§3・§6・§7）を Lean 4 で機械検算できるように形式化したものである。

Lean 4 formalization of the argument (§§2.2–5.1), metatheoretic properties of projection analysis (§3.4), and worked examples (§§3, 6, 7) from *Reducing the New Riddle to the Old* (Japanese: 『投射の虚実と、問いの還流』).

## 概要 / Overview

本プロジェクトは、外部ライブラリ（Mathlib 等）に依存しない純粋な Lean 4（`v4.36.0`）で記述されている。

- **主定理 (`Grue/Main.lean`)**: 論証全体（謎の設定・剪定・余命・問いの還流・Hume の問いへの帰着・言語の対称性）を単一の定理 `Grue.argument` としてまとめて、前提の無矛盾性・非空疎性を `Grue.setting_is_possible` で確認した。
- **投射解析のメタ定理 (`Grue/Pruning.lean`, `Grue/Overlay.lean`, `Grue/Unit.lean`, `Grue/Procedure.lean`)**: 停止性・健全性・完全性・一意性（共記・合記・単位を含む）、および F1–F5 の抽象手順と計算関数 `Grue.analyze` の一致（`analyze_correct`）を証明した。
- **論文中の諸例の検算 (`Grue/Examples.lean`, `Grue/Analysis.lean`, `Grue/Notes.lean`)**: §3・§4・§6・§7 に登場する例および境界条件の反例を形式化した。
- **公理と依存関係の監査 (`Audit.lean`)**: 全 532 定理について `sorry` や独自公理が使われておらず、Lean の標準公理 3 種（`propext`, `Classical.choice`, `Quot.sound`）のみに依拠していることが確認できる。

## 構成 / Structure

論文の各節・主張と Lean の定理の詳しい対応は [論文との対応表](https://www.google.com/search?q=%E8%AB%96%E6%96%87%E3%81%A8%E3%81%AE%E5%AF%BE%E5%BF%9C%E8%A1%A8.md) を参照されたい。初読では `Grue/Main.lean` から入るのが分かり易いと思われる。

| ファイル | 内容 | 対応箇所 |
| --- | --- | --- |
| `Grue/Main.lean` | 論証全体の総括（`Setting`, `argument`, `setting_is_possible`） | §§2.2–5.1 |
| `Grue/Riddle.lean` | Grue Paradox の設定と予測の対立 | §2.2 |
| `Grue/Pruning.lean` | 虚スキーマと剪定の一般論・メタ定理 | §3.1, §3.4 |
| `Grue/DNF.lean`, `Grue/Deletion.lean` | DNF 表現と「除いて得られる」関係 | §3.1.1 |
| `Grue/Overlay.lean`, `Grue/Unit.lean` | 共記・合記・単位の形式化 | §3.3.4, §3.4 |
| `Grue/Establish.lean` | 確認済み（`⁺`）・正例情況（`Σ⁺`）・第三剪定期 | §3.3.3 |
| `Grue/Procedure.lean` | 決定手続き F1–F5 と結果の一意性 | §3.3, §3.4 |
| `Grue/Calculator.lean`, `Grue/Decide.lean` | 計算可能な投射解析（`analyze`）と正当性証明 | §3.3 |
| `Grue/Analysis.lean` | grue の投射解析と依存条件（一方向性・立式倫理） | §4, §5.1 |
| `Grue/Return.lean` | 投射クラス・余命・問いの還流・言語の対称性 | §3.2.1, §§4–6.1 |
| `Grue/Examples.lean` | 論文中の例の検算 | §3, §6, §7 |
| `Grue/Notes.lean` | 補足命題（全体剪定との比較、未定事例の定義の検討など） | §§2.2–7.4 |
| `Audit.lean` | 全定理の公理検査・モジュール依存関係の検査 | §7.4 |

## 検証方法 / Verification

[elan](https://www.google.com/search?q=https%3A%2F%2Fgithub.com%2Fleanprover%2Felan) が導入されていれば、リポジトリ直下で以下を実行するだけで全証明をビルド・検証できる（必要な Lean ツールチェイン `v4.36.0` は `lean-toolchain` に従って自動取得される）。

```bash
# 全モジュールのビルドと証明検証
lake build

# 全定理の公理チェックおよびモジュール依存関係の監査
lake env lean Audit.lean
```

`Build completed successfully.` が表示され、`Audit.lean` で標準の 3 公理以外に依存する定理が `0 個` であることを確認できる。

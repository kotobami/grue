import Lean
import Grue
/-!
# 点検用ファイル

実行のしかた:このフォルダで `lake env lean Audit.lean`

二つのことを調べる。

**1. 証明に穴がないか。** それぞれの定理が、最終的にどの「公理」に頼っているかを Lean に答えさせる。
`propext`・`Classical.choice`・`Quot.sound` の三つは、ふつうの数学の証明で使われる Lean の標準の公理である。
これ以外のもの、とくに `sorryAx`(証明の穴)が出てこなければ、証明は最後まで埋まっている。
-/

open Grue

-- 論証全体と、それが空疎でないこと(第7部)
#print axioms argument
#print axioms setting_is_possible
-- 投射解析のメタ定理(第2部)
#print axioms PruningFrame.terminates
#print axioms PruningFrame.sound_only_hollow
#print axioms PruningFrame.complete
#print axioms PruningFrame.confluent
#print axioms unit_pruning
#print axioms overlay_is_final
#print axioms run_exists
#print axioms run_unique
#print axioms whole_complete
#print axioms analyze_correct

open Lean

-- 代表的な定理だけでなく、このプロジェクトのすべての定理と定義を調べる
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let mut thms := 0
  let mut bad : Array Name := #[]
  for (file, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`Grue).isPrefixOf file then
      for n in data.constNames do
        if (env.find? n).any (· matches .thmInfo _) && !n.isInternalDetail then thms := thms + 1
        let used ← collectAxioms n
        if used.any fun a => ![`propext, `Classical.choice, `Quot.sound].contains a then bad := bad.push n
  logInfo s!"プロジェクト内の定理は {thms} 個。標準の三つ以外の公理に頼っているもの:{bad.size} 個 {bad.toList}"

/-!
**2. どの定理が、投射解析のどの部分に依存しているか(§7.4 モジュール性)。**
証明を根元までたどり、次の四つの定義のどれかに行き着くかどうかを調べる。
「なし」は、投射解析の規則を使わずに証明されているという意味である。

`grue_pruned` は投射解析の全工程を行う `analyze` で計算しているので、共記以外のすべてが現れる。
§4の判定に本当に必要な部分だけを見るには、第三剪定期を定義から直接に証明した `F4` を見る。
-/

/-- `n` が直接・間接に使っている、このプロジェクト内の定義と定理 -/
partial def usedBy (env : Environment) (n : Name) (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  let some c := env.find? n | return seen
  let some i := env.getModuleIdxFor? n | return seen
  unless (`Grue).isPrefixOf env.header.moduleNames[i.toNat]! do return seen
  let mut seen := seen.insert n
  let body := ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  let ctors := match c with | .inductInfo v => v.ctors.toArray | _ => #[]
  for m in c.type.getUsedConstants ++ body ++ ctors do seen := usedBy env m seen
  return seen

run_cmd Elab.Command.liftCoreM do
  -- 概念と、それを表す定義(理論の側の定義と、計算用の定義)
  let parts := [("虚スキーマ", [`Grue.PruningFrame.HollowSchema, `Grue.PruningFrame.DeletionMinimal, `Grue.forms]),
    ("共記", [`Grue.PruningFrame.CoDescribed]), ("合記", [`Grue.OverlayOf, `Grue.overlayL]),
    ("第三剪定期", [`Grue.Clash, `Grue.clashB])]
  let env ← getEnv
  for (_, ds) in parts do for d in ds do
    unless env.contains d do throwError "定義 {d} が見つからない"
  let mut out := "定理が依存している部分"
  for n in [`Grue.life_limited, `Grue.pruned_says_limited, `Grue.question_returns, `Grue.return_from_restriction,
      `Grue.extension_is_humean, `Grue.closes_with_hume, `Grue.closes_in_GB',
      `Grue.F4, `Grue.thirdPhase_by_hollow_schemas, `Grue.grue_pruned] do
    unless env.contains n do throwError "定理 {n} が見つからない"
    let used := usedBy env n
    let hit := parts.filter (fun p => p.2.any used.contains) |>.map (·.1)
    out := out ++ s!"\n  {n.replacePrefix `Grue .anonymous} : {if hit.isEmpty then "なし" else String.intercalate "、" hit}"
  logInfo out

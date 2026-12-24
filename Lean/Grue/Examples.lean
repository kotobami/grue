import Grue.Decide
import Grue.Return
/-!
# 第6部 論文の例を検算する(§3, §6, §7)

ほとんどの定理は `by decide`(定義どおりに計算して確かめる)で証明されている。手計算や外部ツールの結果は信用していない。

読み方:`analyze 𝒜 Σ⁺ 前件内容 後件内容 = 剪定樹の枝の一覧`。枝は「(前件セルの名前, 後件セルの名前の一覧)」で、
名前が二つ以上あるものは △(即ち)で結ばれている。空の一覧 `[]` は「投射されない」。
-/

namespace Grue.Examples
open Lit

/-- a ならば b(分析的包摂関係を読みやすく書くための略記) -/
def imp (a b : Bool) : Bool := !a || b
/-- a と b は両立しない -/
def excl (a b : Bool) : Bool := !(a && b)
local infixr:60 " ⟹ " => imp

/-! ## 6.1 虚スキーマと剪定(§3.1, §3.3.1, §3.3.2) -/

section Zoo
inductive Zoo | «事例» | «犬» | «コーギー» | «人懐こい» | F
  deriving DecidableEq, Repr
instance : Atoms Zoo := ⟨[.«事例», .«犬», .«コーギー», .«人懐こい», .F], by intro a; cases a <;> simp⟩
open Zoo

/-- §3.1.2 𝒜={コーギー→犬} のとき「コーギー∧犬」は「コーギー」に剪定される。 -/
theorem corgi_dog : IsCore (CtxB.toCtx fun v => v «コーギー» ⟹ v «犬»)
    (toFormula [[pos «コーギー», pos «犬»]]) (toFormula [[pos «コーギー»]]) :=
  isCore_of_coreB (by decide)

/-- §3.3.1 「(F∧コーギー)∨(¬F∧コーギー)」は第一剪定期で「コーギー」に剪定される。 -/
theorem case_split : analyze (fun _ => true) [] [[pos «事例»]]
    [[pos F, pos «コーギー»], [neg F, pos «コーギー»]] = [([[pos «事例»]], [[[pos «コーギー»]]])] := by
  decide

/-- §3.3.2 𝒜={コーギー→犬} の下で「コーギー→犬∧人懐こい」は「コーギー→人懐こい」に剪定される。 -/
theorem corgi_friendly : analyze (fun v => v «コーギー» ⟹ v «犬») [] [[pos «コーギー»]]
    [[pos «犬», pos «人懐こい»]] = [([[pos «コーギー»]], [[[pos «人懐こい»]]])] := by decide

/-- それが起きるのは**第二**剪定期である(後件だけを見る第一剪定期では何も除かれない)。 -/
theorem corgi_friendly_not_in_first_phase : IsCore (CtxB.toCtx fun v => v «コーギー» ⟹ v «犬»)
    (toFormula [[pos «犬», pos «人懐こい»]]) (toFormula [[pos «犬», pos «人懐こい»]]) :=
  isCore_of_coreB (by decide)
end Zoo

section AB
inductive AB | A | B
  deriving DecidableEq, Repr
instance : Atoms AB := ⟨[.A, .B], by intro a; cases a <;> simp⟩
open AB

/-- §3.1.1「(¬F∧A)∨(F∧A) や A∨(¬F∧F) は A の虚スキーマである」(F を B と書く)。
条件 (I)–(III) を定義どおりに調べた結果である。 -/
theorem hollow_schema_examples :
    PruningFrame.HollowSchema (𝔽 := dnfFrame (CtxB.toCtx fun _ => true))
      (toFormula [[neg B, pos A], [pos B, pos A]]) (toFormula [[pos A]]) ∧
    PruningFrame.HollowSchema (𝔽 := dnfFrame (CtxB.toCtx fun _ => true))
      (toFormula [[pos A], [neg B, pos B]]) (toFormula [[pos A]]) :=
  ⟨hollowB_iff.mp (by decide), hollowB_iff.mp (by decide)⟩

/-- §3.1.2 `(A∧B)∨(A∧¬B)∨(¬A∧B)` は `A∨B` に剪定される(ℙ が与式にそのままの形で現れなくてもよい例)。 -/
theorem to_A_or_B : IsCore (CtxB.toCtx fun _ => true)
    (toFormula [[pos A, pos B], [pos A, neg B], [neg A, pos B]]) (toFormula [[pos A], [pos B]]) :=
  isCore_of_coreB (by decide)
end AB

/-! ## 6.2 共記・合記・条件 (III)(§3.1.1, §3.3.4, §3.4) -/

section Person
inductive Person | «事例» | «人» | «男» | «女»
  deriving DecidableEq, Repr
instance : Atoms Person := ⟨[.«事例», .«人», .«男», .«女»], by intro a; cases a <;> simp⟩
open Person

/-- 𝒜={人↔(男∨女)} -/
def 𝒜p : CtxB Person := fun v => v «人» == (v «男» || v «女»)

/-- §3.1.1「人∨男∨女は共記を持ち、人と男∨女がその共記項である」。共記項はこの二つだけである。 -/
theorem person_terms (N : Formula Person) :
    Term 𝒜p.toCtx (toFormula [[pos «人»], [pos «男»], [pos «女»]]) N ↔
      N = toFormula [[pos «人»]] ∨ N = toFormula [[pos «男»], [pos «女»]] := by
  have h : termsB 𝒜p [[pos «人»], [pos «男»], [pos «女»]] =
      [[[pos «男»], [pos «女»]], [[pos «人»]]] := by decide
  rw [termsB_correct, h]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨P, rfl | rfl, rfl⟩
    · exact .inr rfl
    · exact .inl rfl
  · rintro (rfl | rfl)
    · exact ⟨_, .inr rfl, rfl⟩
    · exact ⟨_, .inl rfl, rfl⟩

/-- §3.3.4 合記を経て、人∨男∨女 は 男∨女 になる。 -/
theorem person_overlay : analyze 𝒜p [] [[pos «事例»]] [[pos «人»], [pos «男»], [pos «女»]] =
    [([[pos «事例»]], [[[pos «男»]], [[pos «女»]]])] := by decide

/-- §3.4「人と男∨女は実式が異なるから区別される」。𝒜 の下で同値でも、実式は別々である。 -/
theorem person_vs_male_or_female :
    GEquiv 𝒜p.toCtx (toDNF [[pos «人»]]) (toDNF [[pos «男»], [pos «女»]]) ∧
    IsCore 𝒜p.toCtx (toFormula [[pos «人»]]) (toFormula [[pos «人»]]) ∧
    IsCore 𝒜p.toCtx (toFormula [[pos «男»], [pos «女»]]) (toFormula [[pos «男»], [pos «女»]]) ∧
    toFormula [[pos «人»]] ≠ toFormula [[pos «男»], [pos «女»]] :=
  ⟨equivB_iff.mp (by decide), isCore_of_coreB (by decide), isCore_of_coreB (by decide),
    fun e => absurd (sameDNF_iff.mpr (congrArg Subtype.val e)) (by decide)⟩

/-- 条件 (III) を外した剪定。 -/
inductive PrunesWithoutIII {𝔽 : PruningFrame} : 𝔽.F → 𝔽.F → Prop
  | refl (S) : PrunesWithoutIII S S
  | step {S P H} : 𝔽.eqv P S → 𝔽.del P S → PrunesWithoutIII P H → PrunesWithoutIII S H

/-- **条件 (III) は必要である**。(I)(II) だけで剪定すると、人∨男∨女 は順序しだいで
「人」にも「男∨女」にも行き着き、一意性(§3.4)が壊れる。 -/
theorem condition_III_needed :
    ∃ D H₁ H₂ : Formula Person,
      PrunesWithoutIII (𝔽 := dnfFrame 𝒜p.toCtx) D H₁ ∧
      (∀ P : Formula Person, Deletes P.1 H₁.1 → ¬ GEquiv 𝒜p.toCtx P.1 H₁.1) ∧
      PrunesWithoutIII (𝔽 := dnfFrame 𝒜p.toCtx) D H₂ ∧
      (∀ P : Formula Person, Deletes P.1 H₂.1 → ¬ GEquiv 𝒜p.toCtx P.1 H₂.1) ∧
      H₁ ≠ H₂ := by
  let D : Formula Person := toFormula [[pos «人»], [pos «男»], [pos «女»]]
  let H₁ : Formula Person := toFormula [[pos «人»]]
  let H₂ : Formula Person := toFormula [[pos «男»], [pos «女»]]
  have e₁ : (dnfFrame 𝒜p.toCtx).eqv H₁ D := equivB_iff.mp (by decide)
  have d₁ : (dnfFrame 𝒜p.toCtx).del H₁ D := deletesB_iff.mp (by decide)
  have e₂ : (dnfFrame 𝒜p.toCtx).eqv H₂ D := equivB_iff.mp (by decide)
  have d₂ : (dnfFrame 𝒜p.toCtx).del H₂ D := deletesB_iff.mp (by decide)
  obtain ⟨_, core₁, core₂, hne⟩ := person_vs_male_or_female
  exact ⟨D, H₁, H₂, .step e₁ d₁ (.refl _), ((core₁ _).mpr rfl).least,
    .step e₂ d₂ (.refl _), ((core₂ _).mpr rfl).least, hne⟩

/-- §3.4「共記があれば、止まった式は順序によって異なりうる」。(III) を守っても、
(人∧男)∨(人∧女) からは 男∨(人∧女) と (人∧男)∨女 という別々の式で止まりうる。
だから一意性のためには合記が要る。 -/
theorem halted_may_differ :
    ∃ D H₁ H₂ : Formula Person,
      PruningFrame.Prunes (𝔽 := dnfFrame 𝒜p.toCtx) D H₁ ∧
      PruningFrame.Halted (𝔽 := dnfFrame 𝒜p.toCtx) H₁ ∧
      PruningFrame.Prunes (𝔽 := dnfFrame 𝒜p.toCtx) D H₂ ∧
      PruningFrame.Halted (𝔽 := dnfFrame 𝒜p.toCtx) H₂ ∧ H₁ ≠ H₂ :=
  ⟨toFormula [[pos «人», pos «男»], [pos «人», pos «女»]],
    toFormula [[pos «男»], [pos «人», pos «女»]], toFormula [[pos «人», pos «男»], [pos «女»]],
    .step (hollowB_iff.mp (by decide)) (.refl _), haltedB_iff.mp (by decide),
    .step (hollowB_iff.mp (by decide)) (.refl _), haltedB_iff.mp (by decide),
    fun e => absurd (sameDNF_iff.mpr (congrArg Subtype.val e)) (by decide)⟩

/-- しかし合記はどちらで止まっても同じになる(§3.4 の一意性。一般には `overlay_path_independent`)。 -/
theorem halted_same_overlay :
    Overlay 𝒜p.toCtx (toFormula [[pos «男»], [pos «人», pos «女»]]) =
      Overlay 𝒜p.toCtx (toFormula [[pos «人», pos «男»], [pos «女»]]) :=
  (overlay_path_independent (D := toFormula [[pos «人», pos «男»], [pos «人», pos «女»]])
    (.step (hollowB_iff.mp (by decide)) (.refl _))).trans
  (overlay_path_independent (D := toFormula [[pos «人», pos «男»], [pos «人», pos «女»]])
    (.step (hollowB_iff.mp (by decide)) (.refl _))).symm

/-- §6.2 「Pならば男∨女」。正例がたまたま男だけでも、それが setup に属さないなら Σ⁺ は空で、何も剪定されない。 -/
theorem male_or_female_unpruned :
    analyze (fun v => excl (v «男») (v «女»)) [] [[pos «事例»]] [[pos «男»], [pos «女»]] =
      [([[pos «事例»]], [[[pos «男»]], [[pos «女»]]])] := by decide

/-- §6.2 「女がいない施設での調査である」という前提があれば (¬女)⁺ が Σ⁺ に入り、「女」の選言肢が剪定される。 -/
theorem male_only_facility :
    analyze (fun v => excl (v «男») (v «女»)) [.est fun v => !v «女»] [[pos «事例»]]
      [[pos «男»], [pos «女»]] = [([[pos «事例»]], [[[pos «男»]]])] := by decide
end Person

section Bachelor
inductive Bach | «事例» | bachelor | «男» | «独身»
  deriving DecidableEq, Repr
instance : Atoms Bach := ⟨[.«事例», .bachelor, .«男», .«独身»], by intro a; cases a <;> simp⟩
open Bach

/-- §3.3.4 𝒜={bachelor↔(男∧独身)} の下で、bachelor∨(男∧独身) は bachelor△(男∧独身) になる。
後件セルは一つだが、名前が二つある。 -/
theorem bachelor_unmarried_man :
    analyze (fun v => v bachelor == (v «男» && v «独身»)) [] [[pos «事例»]]
      [[pos bachelor], [pos «男», pos «独身»]] =
      [([[pos «事例»]], [[[pos «男», pos «独身»], [pos bachelor]]])] := by decide
end Bachelor

section Mixed
inductive Mix | «事例» | a | b | c | d | e
  deriving DecidableEq, Repr
instance : Atoms Mix := ⟨[.«事例», .a, .b, .c, .d, .e], by intro x; cases x <;> simp⟩
open Mix

/-- a∧b と c∧d は同じことを言う。a∧c は、b か e を伴う。 -/
def 𝒜m : CtxB Mix := fun v => ((v a && v b) == (v c && v d)) && ((v a && v c) ⟹ (v b || v e))

/-- 論文にはない例。(a∧b)∨(c∧d)∨e の実式は ((a∧b)△(c∧d))∨e である。二つの名前から一部ずつ切り取った (a∧c)∨e も、これと同値である。
これは、名前のどれかを選ぶのでも、単位を広げるのでもない分割で、しかも、誰も報告していない記述である。
合記組は一つの記号として扱うので、この分割も許されない(一般には `splitting_gives_up`)。 -/
theorem mixed_split :
    analyze 𝒜m [] [[pos «事例»]] [[pos a, pos b], [pos c, pos d], [pos e]] =
      [([[pos «事例»]], [[[pos c, pos d], [pos a, pos b]], [[pos e]]])] ∧
    GEquiv 𝒜m.toCtx (toDNF [[pos a, pos c], [pos e]]) (toDNF [[pos a, pos b], [pos c, pos d], [pos e]]) :=
  ⟨by decide, equivB_iff.mp (by decide)⟩
end Mixed

/-! ### 単位(§3.3.4 の末尾。論文にはない例)

合記組のうち、もとの場合のどれかよりも真に狭いものを、単位と呼ぶ。単位は、以後の全体の剪定でも分割されない。 -/

section Units
inductive Un | w | y | a | b | c | d
  deriving DecidableEq, Repr
instance : Atoms Un := ⟨[.a, .b, .c, .d, .y, .w], by intro x; cases x <;> simp⟩
open Un

/-- c∧d でないところでは「a∧y」と「b∧c」が同じことを言うようになる、分析的前提。 -/
def 𝒜u : CtxB Un := fun v => (!(v c && v d)) ⟹ ((v a && v y) == (v b && v c))

/-- 単位が現れる例。(c∧d)∨(a∧y)∨(b∧c) は共記を持つ。合記を経て、後件は (c∧d)∨(a∧b∧y) になる(c は a∧y から出てくるので除かれる)。
a∧b∧y は a∧y よりも狭いので、単位である。 -/
theorem unit_appears : analyze 𝒜u [] [[pos w]] [[pos c, pos d], [pos a, pos y], [pos b, pos c]] =
    [([[pos w]], [[[pos c, pos d]], [[pos b, pos a, pos y]]])] := by decide

/-- **単位が、第二剪定期に、ふつうの場合と同じものになる例**。上の例に a∧b∧w を加え、前件を y∧w とする。
第一剪定期のあと、後件は (c∧d)∨(a∧b∧y)∨(a∧b∧w) であり、単位は a∧b∧y だけである。第二剪定期には、前件 y∧w の下で、どちらも a∧b になる。
単位は以後も分割しないので、後件は (c∧d)∨(a∧b) になる。選言肢を書く順番を変えても同じである(一般には `analyze_order_free`)。

論文に付属する計算ツール(tool.zip)には、二つが同じものになったとき、先に書かれたほうの印だけを残す、という誤りがあった。
そのため、下の二つ目の順番で書くと、a∨(c∧d) と答えた。修正版(tool_修正版.zip)は、どちらの順番でも、下と同じ答えを出す。 -/
theorem unit_meets_ordinary_case :
    analyze 𝒜u [] [[pos y, pos w]] [[pos c, pos d], [pos a, pos y], [pos b, pos c], [pos a, pos b, pos w]] =
      [([[pos y, pos w]], [[[pos c, pos d]], [[pos b, pos a]]])] ∧
    analyze 𝒜u [] [[pos y, pos w]] [[pos a, pos b, pos w], [pos c, pos d], [pos a, pos y], [pos b, pos c]] =
      [([[pos y, pos w]], [[[pos c, pos d]], [[pos b, pos a]]])] := ⟨by decide, by decide⟩
end Units

/-! ## 6.3 悪意的弱化(§3.3.3) -/

section Apple
inductive Apple | «林檎» | «赤い» | «宇宙船の部品»
  deriving DecidableEq, Repr
instance : Atoms Apple := ⟨[.«林檎», .«赤い», .«宇宙船の部品»], by intro a; cases a <;> simp⟩
open Apple

/-- 後件に「宇宙船の部品」を足す悪戯は、Σ⁺={¬(宇宙船の部品⁺)} の下で剪定される。 -/
theorem weakening_consequent :
    analyze (fun _ => true) [.notEst (· «宇宙船の部品»)] [[pos «林檎»]] [[pos «赤い»], [pos «宇宙船の部品»]] =
      [([[pos «林檎»]], [[[pos «赤い»]]])] := by decide

/-- 前件に足す悪戯も同様。 -/
theorem weakening_antecedent :
    analyze (fun _ => true) [.notEst (· «宇宙船の部品»)] [[pos «林檎»], [pos «宇宙船の部品»]] [[pos «赤い»]] =
      [([[pos «林檎»]], [[[pos «赤い»]]])] := by decide

/-- 括弧書きの指摘「林檎であることと宇宙船の部品であることが分析的に両立しないなら、Σ⁺ を俟たずに剪定される」。 -/
theorem weakening_analytic :
    analyze (fun v => excl (v «林檎») (v «宇宙船の部品»)) [] [[pos «林檎»]]
      [[pos «赤い»], [pos «宇宙船の部品»]] = [([[pos «林檎»]], [[[pos «赤い»]]])] := by decide

/-- Σ⁺ も 𝒜 もなければ剪定されない(剪定の根拠が setup にあることの確認)。 -/
theorem weakening_needs_setup :
    analyze (fun _ => true) [] [[pos «林檎»]] [[pos «赤い»], [pos «宇宙船の部品»]] =
      [([[pos «林檎»]], [[[pos «赤い»]], [[pos «宇宙船の部品»]]])] := by decide
end Apple

/-! ### 暗がりの「犬か猫」

暗がりで何かの影を見て、「犬か猫のどちらかだ」とだけ分かったとする。「犬か猫である」は投射されるだろうか。
答えは、どちらとも確かめられなかったことが **setup に属するかどうか**で変わる。Σ⁺ に入るのは、setup が
「どの正例についても」定めていることだけだからである(§3.3.3、§6.2)。一般的な事実は第8部 8.5。 -/

section DogCat
inductive DC | «事例» | «犬» | «猫» | «動物» | «影»
  deriving DecidableEq, Repr
instance : Atoms DC := ⟨[.«事例», .«犬», .«猫», .«動物», .«影»], by intro a; cases a <;> simp⟩
open DC

/-- 𝒜:犬と猫は両立しない。犬も猫も動物である。 -/
def 𝒜dc : CtxB DC := fun v =>
  excl (v «犬») (v «猫») && imp (v «犬») (v «動物») && imp (v «猫») (v «動物»)

/-- まず、論文自身の例(§3.2.2)。「猫を見ていないが、犬または猫を見た」は「犬を見ただけである」と理解される。
「猫を見ていない」を、報告の中身として読んでも(前半)、猫の不確認 ¬(猫⁺) として読んでも(後半)、結果は「犬」になる。 -/
theorem cat_not_seen :
    analyze 𝒜dc [] [[pos «事例»]] [[neg «猫», pos «犬»], [neg «猫», pos «猫»]] =
      [([[pos «事例»]], [[[pos «犬»]]])] ∧
    analyze 𝒜dc [.notEst (· «猫»), .est fun v => v «犬» || v «猫»] [[pos «事例»]]
      [[pos «犬»], [pos «猫»]] = [([[pos «事例»]], [[[pos «犬»]]])] := ⟨by decide, by decide⟩

/-- **たまたま、どちらとも分からなかった場合**。犬だと分かる正例があってもよかったのだから、
¬(犬⁺) も ¬(猫⁺) も Σ⁺ には入らない(§6.2 の「男∨女」と同じ)。「犬∨猫」は、そのまま投射される。
計算ツールの README も、観測者がどちらであるかを見分けていることは求めない、としている。
「犬か猫である」ことは確認済みだと Σ⁺ に書き足しても(後半)、結果は変わらない。 -/
theorem dogcat_by_accident :
    analyze 𝒜dc [] [[pos «事例»]] [[pos «犬»], [pos «猫»]] =
      [([[pos «事例»]], [[[pos «犬»]], [[pos «猫»]]])] ∧
    analyze 𝒜dc [.est fun v => v «犬» || v «猫»] [[pos «事例»]] [[pos «犬»], [pos «猫»]] =
      [([[pos «事例»]], [[[pos «犬»]], [[pos «猫»]]])] := ⟨by decide, by decide⟩

/-- **どちらとも確かめられないことが、setup に属する場合**。たとえば、何かが通ったことだけを知らせるセンサーで調べるとき。
¬(犬⁺) と ¬(猫⁺) が Σ⁺ に入る。ここでは、「犬か猫のどちらかではある」ことは確認済みだとしておく
(確認の手段は観測に限らない。§3.3.3)。この Σ⁺ は矛盾していない(次の定理)。 -/
def SigDC : List (RowB DC) :=
  [.notEst (· «犬»), .notEst (· «猫»), .est fun v => v «犬» || v «猫»]

theorem dogcat_consistent : ∃ s : Situation 𝒜dc.toCtx, s.Satisfies (SigDC.map RowB.toRow) := by
  refine ⟨⟨fun v => 𝒜dc v = true ∧ (v «犬» || v «猫») = true,
    ⟨fun a => decide (a = «犬» ∨ a = «動物»), by decide⟩, fun _ h => h.1⟩, ?_⟩
  intro r hr
  simp only [SigDC, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact fun h => absurd (h (fun a => decide (a = «猫» ∨ a = «動物»)) (by decide)) (by decide)
  · exact fun h => absurd (h (fun a => decide (a = «犬» ∨ a = «動物»)) (by decide)) (by decide)
  · exact fun v hv => hv.2

/-- このとき「犬∨猫」は、どちらの選言肢も剪定されて、何も投射されない。 -/
theorem dogcat_not_projected :
    analyze 𝒜dc SigDC [[pos «事例»]] [[pos «犬»], [pos «猫»]] = [] := by decide

/-- 同じ setup のまま、見たものを「何か動物」と報告すれば、投射される。 -/
theorem dogcat_as_animal :
    analyze 𝒜dc SigDC [[pos «事例»]] [[pos «動物»]] = [([[pos «事例»]], [[[pos «動物»]]])] := by decide

/-- 見えた姿(影)が、犬か猫にしかないものだったなら、その姿を報告すればよい。「その影である」ことと「犬か猫である」ことは、
この 𝒜 の下では同値だが、報告としては区別される(§3.2.2)。
ただし、「影」が「犬か猫」の略記にすぎないなら、立式倫理(§3.1.3)によって展開され、`dogcat_not_projected` に戻る。 -/
theorem dogcat_as_shape :
    analyze (fun v => 𝒜dc v && (v «影» == (v «犬» || v «猫»))) SigDC [[pos «事例»]] [[pos «影»]] =
      [([[pos «事例»]], [[[pos «影»]]])] := by decide
end DogCat

/-! ## 6.4 二つの言語(§6.1) -/

section TwoLanguages
inductive L2 | E | T | G | B | gr | bl
  deriving DecidableEq, Repr
instance : Atoms L2 := ⟨[.E, .T, .G, .B, .gr, .bl], by intro a; cases a <;> simp⟩
open L2

/-- §6.1 の Objection が認める 𝒜={𝔊x↔((Tx∧Gx)∨(¬Tx∧Bx)), Gx↔((Tx∧𝔊x)∨(¬Tx∧𝔅x))}。 -/
def 𝒜₂ : CtxB L2 := fun v =>
  (v gr == ((v T && v G) || (!v T && v B))) && (v G == ((v T && v gr) || (!v T && v bl)))

/-- §6.1 の Objection が言うとおり、原始述語で書くかぎり ∀x(Ex→Gx) も ∀x(Ex→𝔊x) も剪定されない。
論文はこれを体系の欠陥ではなく立式倫理の問題として扱う(Reply)。この扱いが論証に**不可欠**だと分かる。 -/
theorem both_primitive_unpruned :
    analyze 𝒜₂ [.est (· T)] [[pos E]] [[pos G]] = [([[pos E]], [[[pos G]]])] ∧
    analyze 𝒜₂ [.est (· T)] [[pos E]] [[pos gr]] = [([[pos E]], [[[pos gr]]])] := by
  constructor <;> decide
end TwoLanguages

/-! ## 6.5 変種(§7) -/

section Variants
inductive V | E | T | G | B | R
  deriving DecidableEq, Repr
instance : Atoms V := ⟨[.E, .T, .G, .B, .R], by intro a; cases a <;> simp⟩
open V

/-- §7.1 grue₂。境界 L(標本のどれかである)を T の位置に置けば、§4 と同じ計算になる。 -/
theorem grue₂ : analyze (fun v => excl (v G) (v B)) [.est (· T)] [[pos E]]
    [[pos T, pos G], [neg T, pos B]] = [([[pos E]], [[[pos T, pos G]]])] := by decide

/-- §7 Goodman の emerose。 -/
theorem emerose : analyze (fun v => excl (v G) (v B)) [.est (· T)]
    [[pos T, pos E], [neg T, pos R]] [[pos T, pos G], [neg T, pos B]] =
      [([[pos T, pos E]], [[[pos G]]])] := by decide

/-- §7 emerose₁。前件が Tx∧Ex に制限される。 -/
theorem emerose₁ : analyze (fun _ => true) [.est (· T)]
    [[pos T, pos E], [neg T, pos R]] [[pos G]] = [([[pos T, pos E]], [[[pos G]]])] := by decide

/-- §7 emerose₂。参照元(エメラルドは緑)の投射と一致する。 -/
theorem emerose₂ : analyze (fun _ => true) [.est (· T)]
    [[pos E], [neg T, pos R]] [[pos G]] = [([[pos E]], [[[pos G]]])] := by decide

/-- §7 Operald(E をオパール、R をエメラルド、T を標本と読む)。 -/
theorem operald : analyze (fun _ => true) [.est (· T)]
    [[pos E], [neg T, pos R]] [[pos B]] = [([[pos E]], [[[pos B]]])] := by decide

/-- §7.3 abduction:前件に gruesome な述語を置いた場合(E を C、R を恣意的な D と読む)。 -/
theorem abduction_antecedent : analyze (fun _ => true) [.est (· T)]
    [[pos T, pos E], [neg T, pos R]] [[pos B]] = [([[pos T, pos E]], [[[pos B]]])] := by decide

/-- §7.3 abduction:後件に置いた場合(B を W、R を恣意的な D と読む)。 -/
theorem abduction_consequent : analyze (fun _ => true) [.est (· T)]
    [[pos E]] [[pos T, pos B], [neg T, pos R]] = [([[pos E]], [[[pos T, pos B]]])] := by decide
end Variants

section Freitag
inductive Fr | ball | S | G | B
  deriving DecidableEq, Repr
instance : Atoms Fr := ⟨[.ball, .S, .G, .B], by intro a; cases a <;> simp⟩
open Fr

/-- §7.2 Case 1:色を調べていない。Σ⁺={¬(Gx⁺), ¬((¬Gx)⁺)} -/
def Sig₁ : List (RowB Fr) := [.notEst (· G), .notEst fun v => !v G]
/-- §7.2 Case 2:緑と分かっている。Σ⁺={Gx⁺} -/
def Sig₂ : List (RowB Fr) := [.est (· G)]
def 𝒜f : CtxB Fr := fun v => excl (v G) (v B)

/-- Case 1 では、どの選言仮説も「標本である」だけに剪定される。 -/
theorem case1 :
    analyze 𝒜f Sig₁ [[pos ball]] [[pos S], [pos G]] = [([[pos ball]], [[[pos S]]])] ∧
    analyze 𝒜f Sig₁ [[pos ball]] [[pos S], [neg G]] = [([[pos ball]], [[[pos S]]])] ∧
    analyze 𝒜f Sig₁ [[pos ball]] [[pos S], [pos B]] = [([[pos ball]], [[[pos S]]])] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Case 2 では “sampled or green” は残り、“sampled or blue” の青は剪定される。 -/
theorem case2 :
    analyze 𝒜f Sig₂ [[pos ball]] [[pos S], [pos G]] = [([[pos ball]], [[[pos S]], [[pos G]]])] ∧
    analyze 𝒜f Sig₂ [[pos ball]] [[pos S], [pos B]] = [([[pos ball]], [[[pos S]]])] := by
  constructor <;> decide
end Freitag

section GrueMon
inductive Mon | E | G | B | M | N
  deriving DecidableEq, Repr
instance : Atoms Mon := ⟨[.E, .G, .B, .M, .N], by intro a; cases a <;> simp⟩
open Mon

/-- §7.2 GrueMon。論文が「少なくとも ¬(Bx⁺) であり、論証にはこれで足りる」と言うとおり、
青の不確認だけで剪定される。N が ¬M でなくてもよい。 -/
theorem grueMon : analyze (fun v => excl (v G) (v B)) [.notEst (· B)] [[pos E]]
    [[pos G, pos M], [pos B, pos N]] = [([[pos E]], [[[pos G, pos M]]])] := by decide

/-- 青ではないことが確認済みである場合((¬Bx)⁺)も同じ。 -/
theorem grueMon' : analyze (fun v => excl (v G) (v B)) [.est fun v => !v B] [[pos E]]
    [[pos G, pos M], [pos B, pos N]] = [([[pos E]], [[[pos G, pos M]]])] := by decide

/-- 逆に、「月曜に存在する」ことの確認(Mx⁺)だけでは剪定されない。働いているのは色についての行である。 -/
theorem grueMon_needs_color : analyze (fun v => excl (v G) (v B)) [.est (· M)] [[pos E]]
    [[pos G, pos M], [pos B, pos N]] =
      [([[pos E]], [[[pos G, pos M]], [[pos B, pos N]]])] := by decide
end GrueMon

/-! ## 6.6 剪定樹は元の樹より強くも弱くもなりうる(§3.4 末尾) -/

/-- grue では真に**強く**なる。 -/
theorem pruned_strictly_stronger :
    (∀ (U : Type) (E Q X Y : U → Prop), Hyp E (fun x => Q x ∧ X x) → Hyp E (Gruesome Q X Y)) ∧
    ∃ (E Q X Y : Unit → Prop), Hyp E (Gruesome Q X Y) ∧ ¬ Hyp E fun x => Q x ∧ X x :=
  ⟨fun _ _ _ _ Y h => pruned_implies_original Y h,
    fun _ => True, fun _ => False, fun _ => True, fun _ => True,
    fun _ _ => .inr ⟨id, trivial⟩, fun h => (h () trivial).1⟩

/-- emerose₁ では真に**弱く**なる。 -/
theorem pruned_strictly_weaker :
    (∀ (U : Type) (E Q R X : U → Prop),
      Hyp (Gruesome Q E R) X → Hyp (fun x => Q x ∧ E x) X) ∧
    ∃ (E Q R X : Unit → Prop), Hyp (fun x => Q x ∧ E x) X ∧ ¬ Hyp (Gruesome Q E R) X :=
  ⟨fun _ _ _ _ _ h x hx => h x (.inl hx),
    fun _ => True, fun _ => False, fun _ => True, fun _ => False,
    fun _ hx => hx.1, fun h => h () (.inr ⟨id, trivial⟩)⟩

end Grue.Examples

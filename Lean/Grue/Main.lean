import Grue.Examples
/-!
# 第7部 総括:論証全体をひとつの定理にする(論文 §§2.2–5.1)

**このファイルから読み始めるとよい。** `Setting` が前提の一覧、`argument` が結論の一覧である。
-/

namespace Grue
open Lit Sym

/-- **論証が使う前提の一覧**。
`World` は「ありうる状況」で、何がいつ観測されるかと、どれが緑・青かを定める。緑と青が両立しないこと(§4 の 𝒜)は、
その定義に含まれている。時点には前後の順序があるとする。どれがエメラルドであるかは、どの状況でも変わらないとする
(前件内容の画定は後件内容の画定に先立つ。§2.1)。

ほかに、次の三つは定義の側に組み込んである。
* 観測性テーゼ(§3.2.2):剪定の規則(第2部)として組み込んだ。本稿に固有の前提は、これだけである。
* 立式倫理(§3.1.3):grue の後件を `(Tx∧Gx)∨(¬Tx∧Bx)` と展開して書いた(第4部 `cons`)。
* Σ⁺={Tx⁺}(§4):正例は t以前に観測されている(第4部 `Sig`)。 -/
structure Setting (U τ : Type) [LE τ] where
  /-- エメラルドである -/
  E : U → Prop
  /-- 現実の状況 -/
  actual : World U τ
  /-- 投射時点 -/
  o : τ
  /-- grue の境界となる時点 -/
  t : τ
  /-- t≥o(§2.2) -/
  later : o ≤ t
  /-- o の時点で、緑は投射されている:未定事例と正例があり、反例がない(§3.2.1 の C1–C3) -/
  projected : Commitments (Experience actual o) E World.G

namespace Setting
variable {U τ : Type} [LE τ] (S : Setting U τ)

/-- 投射時点 o までの経験 -/
abbrev experience : World U τ → Prop := Experience S.actual S.o
/-- 普遍的な緑:「エメラルドは緑である」 -/
abbrev green : World U τ → Prop := Universal (fun _ => S.E) World.G
/-- 「エメラルドは grue である」 -/
abbrev grue : World U τ → Prop := Universal (fun _ => S.E) fun w => w.grue S.t
/-- 余命付きの緑:「t以前に観測されるエメラルドは緑である」 -/
abbrev limited : World U τ → Prop := Limited (fun _ => S.E) (fun w => w.T S.t) World.G
/-- 緑を t よりも後にまで延ばすこと -/
abbrev extendGreen : World U τ → Prop := Extend (fun _ => S.E) (fun w => w.T S.t) World.G
/-- grue を t よりも後にまで延ばすこと -/
abbrev extendGrue : World U τ → Prop := Extend (fun _ => S.E) (fun w => w.T S.t) fun w => w.grue S.t
/-- 剪定樹 `∀x(Ex→(Tx∧Gx))` の投射が、状況 w で言っていること -/
abbrev prunedClaim (w : World U τ) : Prop := (prunedP S.E (w.T S.o) (w.T S.t) w.G).claim
/-- Hume の問いに答えが与えられている(GB言語で、剪定した後の報告「緑」に当てはめる)。`J` は「正当化されている」 -/
abbrev Answered (J : (World U τ → Prop) → Prop) : Prop :=
  HumeAnswered J S.experience (fun _ => S.E) (fun w => w.T S.o) World.G
/-- 同じく、𝔊𝔅言語で、剪定した後の報告「grue」に当てはめる -/
abbrev Answered' (J : (World U τ → Prop) → Prop) : Prop :=
  HumeAnswered J S.experience (fun _ => S.E) (fun w => w.T S.o) fun w => w.grue S.t
end Setting

variable {U τ : Type} [LE τ] [LT τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ]

/-- **論文 §§2.2–5.1 の論証**。番号は、解説の「論証の流れ」と同じである。 -/
theorem argument (S : Setting U τ) :
    -- 1. 謎(§2.2):剪定しなければ、grue も緑と同じように C1–C3 を満たす。
    --    しかし、t以前には観測されないエメラルドがあるなら、二つの仮説は両立しない
    (Commitments S.experience S.E (fun w => w.grue S.t) ∧
      ∀ w, (∃ x, S.E x ∧ ¬ w.T S.t x) → ¬ (S.green w ∧ S.grue w)) ∧
    -- 2. 剪定(§4 F1–F5):grue の投射は ∀x(Ex→(Tx∧Gx)) に剪定され、緑の投射は剪定されない。
    --    どの順番で剪定しても、そうなる(第4部 `grue_run`)
    --    細胞対 2 が落ちるのは「矛盾した正例情況はありえない」からであり、ほかの仮定は使わない(第4部 `pair₂_not_adopted`)
    (analyze 𝒜 Sig ante cons = [([[pos E]], [[[pos T, pos fst]]])] ∧
      analyze 𝒜 Sig ante [[pos fst]] = [([[pos E]], [[[pos fst]]])]) ∧
    -- 3. 余命(§4):剪定樹は、t より前なら、緑が投射されるとき、かつそのときに限り投射され、t以後は投射されない。
    --    その投射が言っているのは、「t以前に観測されるエメラルドは緑である」ということである
    ((∀ s, (s < S.t → (Commitments (Experience S.actual s) S.E (fun w => w.pruned S.t) ↔
          Commitments (Experience S.actual s) S.E World.G)) ∧
        (S.t ≤ s → ¬ Commitments (Experience S.actual s) S.E fun w => w.pruned S.t)) ∧
      ∀ w, S.experience w → (S.prunedClaim w ↔ S.limited w)) ∧
    -- 4. 還流(§5):余命付きの緑のかわりに普遍的な緑を選ぶことで付け加わる分は、緑を t よりも後にまで延ばすことである
    Added S.limited S.green = S.extendGreen ∧
    -- 5. Hume の問い(§5):それは、経験したことでも、演繹できることでもない。
    --    だから、Hume の問いに答えが与えられれば、連動して閉じる(「正当化」がどんな法則に従うかは、問わない)
    (Humean S.experience S.extendGreen ∧ ∀ J, S.Answered J → J (Added S.limited S.green)) ∧
    -- 6. 言語(§5.1):grue を参照元とする言語でも、緑と grue が入れ替わるだけで、4 と 5 が同じ形で成り立つ
    (Added S.limited S.grue = S.extendGrue ∧
      Humean S.experience S.extendGrue ∧ ∀ J, S.Answered' J → J (Added S.limited S.grue)) :=
  ⟨⟨(unpruned_projected S.later).mpr S.projected, fun w => conflict w.incompatible⟩,
    ⟨grue_pruned, referent_unpruned⟩,
    ⟨fun _ => life_limited, fun w hw => (pruned_says_limited (seen_is_green S.projected w hw)).1⟩,
    question_returns _ _ _,
    ⟨(extension_is_humean S.projected).1, closes_with_hume S.projected S.t⟩,
    question_returns_in_GB' _ _ _ _,
    (extension_is_humean S.projected).2, closes_in_GB' S.later S.projected⟩

/-- 前提は矛盾しておらず、Hume の問いへの答えとも両立する。しかも、そのとき矛盾まで正当化されるわけではない。
だから、上の定理は空疎に成り立っているのではない。
例:`false` は時点 0 に観測された緑のエメラルド、`true` は観測されないエメラルドで、o=0、t=1 とする。
GB言語の答えと両立するのは `true` も緑である場合、𝔊𝔅言語の答えと両立するのは `true` が青である場合である。 -/
theorem setting_is_possible :
    (∃ (S : Setting Bool Nat) (J : _), S.Answered J ∧ ¬ J fun _ => False) ∧
      ∃ (S : Setting Bool Nat) (J : _), S.Answered' J ∧ ¬ J fun _ => False := by
  let green : World Bool Nat := ⟨fun x r => x = false ∧ r = 0, fun _ => True, fun _ => False, fun _ h => h.2⟩
  let grue : World Bool Nat := ⟨fun x r => x = false ∧ r = 0, fun x => x = false, fun x => x = true,
    fun x h => by have := h.1.symm.trans h.2; cases this⟩
  have commit : ∀ w : World Bool Nat, (∀ x r, w.exam x r ↔ x = false ∧ r = 0) → w.G false →
      Commitments (Experience w 0) (fun _ => True) World.G := by
    intro w he hg
    have hf : w.T 0 false := ⟨0, Nat.le_refl 0, (he _ _).mpr ⟨rfl, rfl⟩⟩
    have hu : Undetermined (Experience w 0) (fun _ => True) World.G true :=
      class_of_green.mpr ⟨trivial, fun ⟨r, _, h⟩ => nomatch ((he _ r).mp h).1⟩
    refine ⟨⟨true, hu⟩, ⟨false, trivial, fun v hv => (hv.G _ hf).mpr hg⟩, ?_⟩
    rintro ⟨x, _, hx⟩
    cases x
    · exact hx w (Experience.refl w 0) hg
    · exact hu.2.2 hx
  constructor
  · exact ⟨⟨fun _ => True, green, 0, 1, Nat.zero_le 1, commit green (fun _ _ => Iff.rfl) trivial⟩,
      fun P => P green, fun _ _ _ _ _ _ => trivial, id⟩
  · refine ⟨⟨fun _ => True, grue, 0, 1, Nat.zero_le 1, commit grue (fun _ _ => Iff.rfl) rfl⟩,
      fun P => P grue, fun _ _ _ _ x _ => ?_, id⟩
    cases x
    · exact .inl ⟨⟨0, Nat.zero_le 1, rfl, rfl⟩, rfl⟩
    · exact .inr ⟨fun ⟨_, _, h⟩ => (nomatch h.1), rfl⟩

end Grue

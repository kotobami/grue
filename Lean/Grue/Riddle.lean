/-!
# 第1部 謎そのもの(論文 §2.2)

投射解析には一切触れず、普通の述語論理だけで The New Riddle を書き下す。
ここで確かめるのは「論文 §2.2 が述べる問題状況は、どの前提から出てくるのか」である。
-/

namespace Grue

variable {U : Type}

/-! ## 1.1 述語と仮説 -/

/-- §2.2 gruesome な述語 `(Qx∧Xx)∨(¬Qx∧Yx)`。
`Q` に「t以前に観測された」、`X` に緑、`Y` に青を入れると grue になる。 -/
def Gruesome (Q X Y : U → Prop) (x : U) : Prop := (Q x ∧ X x) ∨ (¬ Q x ∧ Y x)

/-- §2.1 仮説 `∀x(φx→ψx)`。`φ` が前件内容、`ψ` が後件内容。 -/
def Hyp (φ ψ : U → Prop) : Prop := ∀ x, φ x → ψ x

/-- 境界の内側(`Q` が成り立つところ)では、gruesome な述語は元の述語 `X` と一致する。 -/
theorem gruesome_inside {Q X Y : U → Prop} {x : U} (h : Q x) :
    Gruesome Q X Y x ↔ X x :=
  ⟨fun g => g.elim (·.2) (fun g => absurd h g.1), fun hx => .inl ⟨h, hx⟩⟩

/-- 境界の外側では、gruesome な述語は `Y` と一致する。 -/
theorem gruesome_outside {Q X Y : U → Prop} {x : U} (h : ¬ Q x) :
    Gruesome Q X Y x ↔ Y x :=
  ⟨fun g => g.elim (fun g => absurd g.1 h) (·.2), fun hy => .inr ⟨h, hy⟩⟩

/-! ## 1.2 時点 t と投射時点 o -/

section Time
variable {τ : Type} [LE τ] [LT τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ]

/-- 「x は s 以前に観測された」。`exam x r` は「x が時点 r に(色が決まる程度に)観測された」。
日本語の「以前」に合わせて `r ≤ s`(s ちょうども含む)とする。 -/
def SeenBy (exam : U → τ → Prop) (s : τ) (x : U) : Prop := ∃ r, r ≤ s ∧ exam x r

/-- 「x は s より前に観測された」。英語版の *examined before t* の字義(s ちょうどは含まない)。 -/
def SeenBefore (exam : U → τ → Prop) (s : τ) (x : U) : Prop := ∃ r, r < s ∧ exam x r

omit [LT τ] [Std.LawfulOrderLT τ] in
/-- §2.2「この t は投射時点 o に対して t≥o である」。このとき、o までに観測された証拠は
すべて「t 以前に観測された」ものになる。 -/
theorem evidence_inside {exam : U → τ → Prop} {o t : τ} (hot : o ≤ t) {x : U}
    (h : SeenBy exam o x) : SeenBy exam t x :=
  let ⟨r, hr, hx⟩ := h
  ⟨r, Std.le_trans hr hot, hx⟩

omit [LT τ] [Std.LawfulOrderLT τ] in
/-- §2.2 証拠の上では、緑の報告と grue の報告はつねに同時に成り立つ
(Goodman の parallel evidence statement)。 -/
theorem same_evidence {exam : U → τ → Prop} {o t : τ} (hot : o ≤ t) (G B : U → Prop)
    {x : U} (h : SeenBy exam o x) :
    Gruesome (SeenBy exam t) G B x ↔ G x :=
  gruesome_inside (evidence_inside hot h)

/-- §2.2「さもなくば、緑であることと grue であることが一致しない事例が証拠に含まれうる」。
`t < o` なら、実際にそうなる状況が作れる。つまり条件 `t≥o` は省けない。 -/
theorem boundary_needed {o t : τ} (hto : t < o) :
    ∃ (exam : Unit → τ → Prop) (G B : Unit → Prop) (x : Unit),
      SeenBy exam o x ∧ G x ∧ ¬ Gruesome (SeenBy exam t) G B x :=
  ⟨fun _ r => r = o, fun _ => True, fun _ => False, (),
    ⟨o, Std.le_refl o, rfl⟩, trivial,
    fun g => g.elim
      (fun ⟨⟨_, hr, e⟩, _⟩ => absurd (e ▸ hr) (Std.not_le.mpr hto))
      (·.2)⟩

omit [LE τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ] in
/-- 英語版の *examined before t* を、字義どおり「t ちょうどは含まない」と読んでも、同じことが成り立つ。
論文は、正例もむろん examined before t の事例に含まれる、と断っているからである(§2.2。§4 の Σ⁺={Tx⁺} も同じ)。 -/
theorem same_evidence_strict {exam : U → τ → Prop} {t : τ} (G B : U → Prop) {x : U}
    (h : SeenBefore exam t x) : Gruesome (SeenBefore exam t) G B x ↔ G x := gruesome_inside h

end Time

/-! ## 1.3 対立する予測 -/

/-- §2.2「予測したい述語をこの Y の位置に置くことで恣に予測できてしまう」。
境界の外にある事例 a について、gruesome な仮説は `Y a` を予測する。`Y` は何でもよい。 -/
theorem arbitrary_prediction {E Q X Y : U → Prop}
    (h : Hyp E (Gruesome Q X Y)) {a : U} (ha : E a) (hq : ¬ Q a) : Y a :=
  (gruesome_outside hq).mp (h a ha)

/-- §2.2 緑の仮説と grue の仮説の対立。次の二つの前提から出る。
* `hXY`: X と Y は排反する(論文で明示されている)
* `hnew`: 境界の外に E の事例がある(論文には書かれていないが、次の定理が示すように、これがないと謎が立たない) -/
theorem conflict {E Q X Y : U → Prop}
    (hXY : ∀ x, ¬ (X x ∧ Y x)) (hnew : ∃ a, E a ∧ ¬ Q a) :
    ¬ (Hyp E X ∧ Hyp E (Gruesome Q X Y)) :=
  fun ⟨h₁, h₂⟩ =>
    let ⟨a, ha, hq⟩ := hnew
    hXY a ⟨h₁ a ha, arbitrary_prediction h₂ ha hq⟩

/-- 境界の外に E の事例が一つもなければ、二つの仮説は同値であり、対立は生じない。
つまり、「t以前には観測されないエメラルドがある」ことは、謎が立つための条件である。 -/
theorem no_conflict_without_new_instance {E Q X Y : U → Prop}
    (hall : ∀ x, E x → Q x) :
    Hyp E X ↔ Hyp E (Gruesome Q X Y) :=
  ⟨fun h x hx => (gruesome_inside (hall x hx)).mpr (h x hx),
   fun h x hx => (gruesome_inside (hall x hx)).mp (h x hx)⟩

end Grue

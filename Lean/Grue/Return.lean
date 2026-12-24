import Grue.Analysis
/-!
# 第5部 剪定樹の意味と、問いの還流(論文 §4 後半, §5, §5.1, §6.1)

第4部の計算結果を、もう一度ふつうの述語論理の仮説として読み直し、論文の結論部分を検討する。
-/

namespace Grue

/-! ## 5.1 計算と述語論理をつなぐ -/

section Bridge
variable {A U : Type}

open Classical in
/-- 原子述語の解釈 `I` の下で、個体 x が定める付値。 -/
noncomputable def valOf (I : A → U → Prop) (x : U) : Val A := fun a => decide (I a x)

theorem valOf_pos {I : A → U → Prop} {x : U} {a : A} : (Lit.pos a).holds (valOf I x) ↔ I a x := by
  simp [Lit.holds, valOf]

theorem valOf_neg {I : A → U → Prop} {x : U} {a : A} : (Lit.neg a).holds (valOf I x) ↔ ¬ I a x := by
  simp [Lit.holds, valOf]

/-- §3.1.4 樹 `∀x(φ→ψ)` を、解釈 I の下で命題として読む。 -/
def Tree (I : A → U → Prop) (φ ψ : DNF A) : Prop :=
  ∀ x, φ.holds (valOf I x) → ψ.holds (valOf I x)

/-- **付値で計算してよい理由**(§3.1.1「(I)の同値は全称閉包をとればよい」)。
付値についての Γ同値は、「Γ を守るどんな世界のどの個体についても同値である」ことと同じである。 -/
theorem gequiv_iff_all_structures (Γ : Ctx A) (P S : DNF A) :
    GEquiv Γ P S ↔ ∀ (U : Type) (I : A → U → Prop), (∀ x, Γ (valOf I x)) →
      ∀ x, P.holds (valOf I x) ↔ S.holds (valOf I x) := by
  constructor
  · exact fun h U I hI x => h _ (hI x)
  · intro h v hv
    have e : valOf (fun a (_ : Unit) => v a = true) () = v := by
      funext a; simp [valOf]
    have := h Unit (fun a _ => v a = true) (fun x => by cases x; rw [e]; exact hv) ()
    rwa [e] at this

end Bridge

section
variable {U : Type}
open Lit Sym

/-- §2.2 の読み:E=エメラルド、T=Q、一つ目の色=X、二つ目の色=Y。 -/
def reading (E Q X Y : U → Prop) : Sym → U → Prop
  | .E => E | .T => Q | .fst => X | .snd => Y

theorem ante_holds {E Q X Y : U → Prop} {x : U} :
    (toDNF ante).holds (valOf (reading E Q X Y) x) ↔ E x := by
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    cases List.mem_singleton.mp hl
    exact valOf_pos.mp (h _ (.head _))
  · intro h
    refine ⟨_, ⟨_, .head _, rfl⟩, fun l hl => ?_⟩
    cases List.mem_singleton.mp hl
    exact valOf_pos.mpr h

/-- F1 で書いた樹は、たしかに「エメラルドは grue である」という仮説である。 -/
theorem tree_is_grue (E Q X Y : U → Prop) :
    Tree (reading E Q X Y) (toDNF ante) (toDNF cons) ↔ Hyp E (Gruesome Q X Y) := by
  have hc : ∀ x, (toDNF cons).holds (valOf (reading E Q X Y) x) ↔ Gruesome Q X Y x := fun x => by
    have := gruesomeDNF_holds (q := pos T) (x := pos fst) (y := pos snd) (v := valOf (reading E Q X Y) x)
    simp only [valOf_pos] at this
    exact this
  simp only [Tree, Hyp, ante_holds, hc]

/-- F5 で得た剪定樹 `∀x(Ex→(Tx∧Gx))` を命題として読んだもの。 -/
theorem prunedTree_is (E Q X Y : U → Prop) :
    Tree (reading E Q X Y) (toDNF ante) (toDNF [[pos T, pos fst]]) ↔ Hyp E (fun x => Q x ∧ X x) := by
  have hc : ∀ x, (toDNF [[pos T, pos fst]]).holds (valOf (reading E Q X Y) x) ↔ Q x ∧ X x := by
    intro x
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
      cases List.mem_singleton.mp hl
      exact ⟨valOf_pos.mp (h _ (.head _)), valOf_pos.mp (h _ (.tail _ (.head _)))⟩
    · rintro ⟨hq, hx⟩
      refine ⟨_, ⟨_, .head _, rfl⟩, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact valOf_pos.mpr hq
      · cases List.mem_singleton.mp hl; exact valOf_pos.mpr hx
  simp only [Tree, Hyp, ante_holds, hc]

/-! ## 5.2 接木(§3.1.5) -/

/-- 樹は、前件セルごとの枝の論理積と同値である。 -/
theorem graft {φs ψs : List (U → Prop)} :
    (∀ x, (∃ p, p ∈ φs ∧ p x) → ∃ q, q ∈ ψs ∧ q x) ↔
      ∀ p, p ∈ φs → ∀ x, p x → ∃ q, q ∈ ψs ∧ q x :=
  ⟨fun h p hp x hx => h x ⟨p, hp, hx⟩, fun h x ⟨p, hp, hx⟩ => h p hp x hx⟩

/-- 細胞対のリスト(順序対)から枝を作って束ねる。 -/
def graftPairs (ps : List ((U → Prop) × (U → Prop))) : Prop :=
  ∀ c, c ∈ ps → ∀ x, c.1 x → ∃ d, d ∈ ps ∧ d.1 = c.1 ∧ d.2 x

/-- 細胞対の全体。 -/
def cellPairs (φs ψs : List (U → Prop)) : List ((U → Prop) × (U → Prop)) :=
  φs.flatMap fun p => ψs.map fun q => (p, q)

theorem mem_cellPairs {φs ψs : List (U → Prop)} {c : (U → Prop) × (U → Prop)} :
    c ∈ cellPairs φs ψs ↔ c.1 ∈ φs ∧ c.2 ∈ ψs := by
  simp only [cellPairs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩; exact ⟨hp, hq⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨c.1, h₁, c.2, h₂, rfl⟩

/-- §3.1.5 相互可訳性:細胞対記法の正例内容から接木すると、もとの樹と同値な仮説が得られる。
**後件セルが少なくとも一つあること**(`hψ`)が要る。 -/
theorem graft_cellPairs {φs ψs : List (U → Prop)} (hψ : ψs ≠ []) :
    graftPairs (cellPairs φs ψs) ↔ ∀ x, (∃ p, p ∈ φs ∧ p x) → ∃ q, q ∈ ψs ∧ q x := by
  obtain ⟨q₀, hq₀⟩ := List.exists_mem_of_ne_nil ψs hψ
  constructor
  · rintro h x ⟨p, hp, hx⟩
    obtain ⟨d, hd, _, hdx⟩ := h (p, q₀) (mem_cellPairs.mpr ⟨hp, hq₀⟩) x hx
    exact ⟨d.2, (mem_cellPairs.mp hd).2, hdx⟩
  · intro h c hc x hx
    obtain ⟨q, hq, hqx⟩ := h x ⟨c.1, (mem_cellPairs.mp hc).1, hx⟩
    exact ⟨(c.1, q), mem_cellPairs.mpr ⟨(mem_cellPairs.mp hc).1, hq⟩, rfl, hqx⟩

/-! ## 5.3 剪定樹を、文として字義どおりに読むと

剪定樹 `∀x(Ex→(Tx∧Gx))` を文として字義どおりに読めば、「エメラルドはどれも、t以前に観測された緑である」という強い主張になる。
しかし、論文が比べているのは文ではなく、**投射**(何を、どの範囲の事例について予測するか)である。投射としては、C3 によって範囲が
t までに制限されるので、剪定樹が言っているのは「t以前に観測されるエメラルドは緑である」ことになる(5.5 の `pruned_says_limited`)。 -/

/-- 字義どおりの文と、投射として言っていることの差は、ちょうど「すべてのエメラルドは t以前に観測される」という一文である。 -/
theorem pruned_iff_restricted_and_all_examined {E Q X : U → Prop} :
    Hyp E (fun x => Q x ∧ X x) ↔ Hyp (fun x => E x ∧ Q x) X ∧ Hyp E Q :=
  ⟨fun h => ⟨fun x hx => (h x hx.1).2, fun x hx => (h x hx).1⟩,
   fun ⟨h₁, h₂⟩ x hx => ⟨h₂ x hx, h₁ x ⟨hx, h₂ x hx⟩⟩⟩

/-- 字義どおりの文は、もとの grue の仮説を含意する。§3.4 の「剪定樹は元の樹よりも論理的に強くもなりうる」の例。 -/
theorem pruned_implies_original {E Q X : U → Prop} (Y : U → Prop)
    (h : Hyp E fun x => Q x ∧ X x) : Hyp E (Gruesome Q X Y) :=
  fun x hx => .inl (h x hx)

end

/-! ## 5.4 投射クラスと余命(§3.2.1, §4)

投射クラスは、Goodman の意味のまま、「前件に含まれるが、真偽が定まっていない個体」の集まりとする。
真偽が定まっているかどうかは、それまでに経験したことに照らして決まる。そこで、まずそれを定義する。 -/

section Experience
variable {W U : Type}

/-- **P は、これまでの経験から定まっている**:経験と食い違わない状況の、どれにおいても P である。
`Exp w` は「状況 w は、これまでに経験したことと食い違わない」と読む。
経験したことも、そこから演繹できること(論理的帰結)も、この意味で定まっている。
第3部の「確認済み」(⁺)と同じ考え方を、一つの個体についてではなく、状況の全体について述べたものである。 -/
def Settled (Exp P : W → Prop) : Prop := ∀ w, Exp w → P w

/-- 定まっていることから演繹できることは、定まっている。 -/
theorem Settled.deduce {Exp P R : W → Prop} (h : Settled Exp P) (hPR : ∀ w, P w → R w) :
    Settled Exp R := fun w hw => hPR w (h w hw)

/-- 仮説 `∀x(Ex→Kx)` の**正例**:前件に含まれ、後件が真だと定まっている個体。`K w x` は「状況 w で x は K である」。 -/
def Positive (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) (x : U) : Prop :=
  E x ∧ Settled Exp fun w => K w x

/-- **反例**:前件に含まれ、後件が偽だと定まっている個体。 -/
def Negative (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) (x : U) : Prop :=
  E x ∧ Settled Exp fun w => ¬ K w x

/-- **未定事例**:前件に含まれるが、真偽が定まっていない個体。その全体が**投射クラス**である(§3.2.1)。 -/
def Undetermined (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) (x : U) : Prop :=
  E x ∧ (¬ Settled Exp fun w => K w x) ∧ ¬ Settled Exp fun w => ¬ K w x

/-- 前件に含まれる個体は、正例・反例・未定事例のどれか一つだけになる(`hExp`:経験と食い違わない状況が、少なくとも一つはある)。 -/
theorem exactly_one_of_three {Exp : W → Prop} (hExp : ∃ w, Exp w) {E : U → Prop} {K : W → U → Prop}
    {x : U} (hx : E x) :
    (Positive Exp E K x ∧ ¬ Negative Exp E K x ∧ ¬ Undetermined Exp E K x) ∨
    (¬ Positive Exp E K x ∧ Negative Exp E K x ∧ ¬ Undetermined Exp E K x) ∨
    (¬ Positive Exp E K x ∧ ¬ Negative Exp E K x ∧ Undetermined Exp E K x) := by
  obtain ⟨w, hw⟩ := hExp
  by_cases hp : Settled Exp fun w => K w x
  · exact .inl ⟨⟨hx, hp⟩, fun h => h.2 w hw (hp w hw), fun h => h.2.1 hp⟩
  · by_cases hn : Settled Exp fun w => ¬ K w x
    · exact .inr (.inl ⟨fun h => hp h.2, ⟨hx, hn⟩, fun h => h.2.2 hn⟩)
    · exact .inr (.inr ⟨fun h => hp h.2, fun h => hn h.2, ⟨hx, hp, hn⟩⟩)

/-- §3.2.1 投射コミットメント。 -/
structure Commitments (Exp : W → Prop) (E : U → Prop) (K : W → U → Prop) : Prop where
  /-- 未定事例がある -/
  C1 : ∃ x, Undetermined Exp E K x
  /-- 正例がある -/
  C2 : ∃ x, Positive Exp E K x
  /-- 反例がない -/
  C3 : ¬ ∃ x, Negative Exp E K x
end Experience

section Lifespan
variable {U τ : Type} [LE τ]

/-- **ありうる状況**:何がいつ観測されるかと、どれが緑・青かを定める。緑と青は両立しない(§4 の 𝒜)。 -/
structure World (U τ : Type) where
  exam : U → τ → Prop
  G : U → Prop
  B : U → Prop
  incompatible : ∀ x, ¬ (G x ∧ B x)

/-- 状況 w で、x は t以前に観測される(論文の Tx)。 -/
abbrev World.T (w : World U τ) (t : τ) : U → Prop := SeenBy w.exam t

/-- 状況 w での grue。 -/
abbrev World.grue (w : World U τ) (t : τ) : U → Prop := Gruesome (w.T t) w.G w.B

/-- **時点 s までの経験**。w₀(現実の状況)で s までに経験したことと、w が食い違わないこと:
s までに何がいつ観測されたかが同じで、観測されたものは色も同じである。s より後のことには触れない。 -/
structure Experience (w₀ : World U τ) (s : τ) (w : World U τ) : Prop where
  exam : ∀ x r, r ≤ s → (w.exam x r ↔ w₀.exam x r)
  G : ∀ x, w₀.T s x → (w.G x ↔ w₀.G x)
  B : ∀ x, w₀.T s x → (w.B x ↔ w₀.B x)

theorem Experience.refl (w₀ : World U τ) (s : τ) : Experience w₀ s w₀ :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

/-- w₀ で s までに経験したことはそのままにして、まだ観測されていない個体 x のこれからの観測(`later`)と色だけを、
自由に決めた状況。「経験からは定まらない」ことを示すために使う。 -/
def World.imagine (w₀ : World U τ) (s : τ) (x : U) (later : τ → Prop) (g b : Prop)
    (h : ¬ (g ∧ b)) : World U τ where
  exam y r := (r ≤ s ∧ w₀.exam y r) ∨ (y = x ∧ later r)
  G y := (y = x ∧ g) ∨ (y ≠ x ∧ w₀.G y)
  B y := (y = x ∧ b) ∨ (y ≠ x ∧ w₀.B y)
  incompatible y := by
    rintro ⟨⟨e, hg⟩ | ⟨n, hg⟩, ⟨e', hb⟩ | ⟨n', hb⟩⟩
    · exact h ⟨hg, hb⟩
    · exact n' e
    · exact n e'
    · exact w₀.incompatible y ⟨hg, hb⟩

section Imagine
variable {w₀ : World U τ} {s : τ} {x : U} {later : τ → Prop} {g b : Prop} {h : ¬ (g ∧ b)}

theorem imagine_experience (hs : ¬ w₀.T s x) (hl : ∀ r, later r → ¬ r ≤ s) :
    Experience w₀ s (w₀.imagine s x later g b h) := by
  have hne : ∀ y, w₀.T s y → y ≠ x := fun y hy e => hs (e ▸ hy)
  refine ⟨fun y r hr => ⟨?_, fun h => .inl ⟨hr, h⟩⟩, fun y hy => ?_, fun y hy => ?_⟩
  · rintro (h | ⟨_, h⟩)
    · exact h.2
    · exact absurd hr (hl r h)
  · exact ⟨fun h => h.elim (fun h => absurd h.1 (hne y hy)) (·.2), fun h => .inr ⟨hne y hy, h⟩⟩
  · exact ⟨fun h => h.elim (fun h => absurd h.1 (hne y hy)) (·.2), fun h => .inr ⟨hne y hy, h⟩⟩

theorem imagine_G : (w₀.imagine s x later g b h).G x ↔ g :=
  ⟨fun h => h.elim (·.2) fun h => absurd rfl h.1, fun h => .inl ⟨rfl, h⟩⟩

theorem imagine_B : (w₀.imagine s x later g b h).B x ↔ b :=
  ⟨fun h => h.elim (·.2) fun h => absurd rfl h.1, fun h => .inl ⟨rfl, h⟩⟩

theorem imagine_T (hs : ¬ w₀.T s x) {t : τ} :
    (w₀.imagine s x later g b h).T t x ↔ ∃ r, r ≤ t ∧ later r := by
  constructor
  · rintro ⟨r, hr, h | h⟩
    · exact absurd ⟨r, h.1, h.2⟩ hs
    · exact ⟨r, hr, h.2⟩
  · exact fun ⟨r, hr, h⟩ => ⟨r, hr, .inr ⟨rfl, h⟩⟩
end Imagine

variable {w₀ : World U τ} {E : U → Prop} {x : U} {s t : τ}

/-- 緑の投射クラスは、まだ観測されていないエメラルドの全体である。 -/
theorem class_of_green :
    Undetermined (Experience w₀ s) E World.G x ↔ E x ∧ ¬ w₀.T s x := by
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    refine ⟨hx, fun hs => ?_⟩
    by_cases hg : w₀.G x
    · exact h₁ fun w hw => (hw.G x hs).mpr hg
    · exact h₂ fun w hw h => hg ((hw.G x hs).mp h)
  · rintro ⟨hx, hs⟩
    refine ⟨hx, fun h => ?_, fun h => ?_⟩
    · exact imagine_G.mp (h _ (imagine_experience (later := fun _ => False) (g := False) (b := False)
        (h := fun h => h.1) hs (fun _ h => h.elim)))
    · exact h _ (imagine_experience (later := fun _ => False) (g := True) (b := False)
        (h := fun h => h.2) hs (fun _ h => h.elim)) (imagine_G.mpr trivial)

section Order
variable [Std.IsLinearOrder τ]

/-- 時点 s までに観測されたものについては、「t以前に観測されたかどうか」も経験から定まっている。 -/
theorem Experience.T_iff {w : World U τ} (hw : Experience w₀ s w) (hs : w₀.T s x) :
    w.T t x ↔ w₀.T t x := by
  obtain ⟨r, hr, hx⟩ := hs
  rcases Std.le_total (a := s) (b := t) with hst | hts
  · have h₀ : w₀.T t x := ⟨r, Std.le_trans hr hst, hx⟩
    exact ⟨fun _ => h₀, fun _ => ⟨r, Std.le_trans hr hst, (hw.exam x r hr).mpr hx⟩⟩
  · exact ⟨fun ⟨q, hq, h⟩ => ⟨q, hq, (hw.exam x q (Std.le_trans hq hts)).mp h⟩,
      fun ⟨q, hq, h⟩ => ⟨q, hq, (hw.exam x q (Std.le_trans hq hts)).mpr h⟩⟩

/-- 剪定する前の grue の投射クラスも、まだ観測されていないエメラルドの全体である。だから、緑と対立する。 -/
theorem class_of_grue :
    Undetermined (Experience w₀ s) E (fun w => w.grue t) x ↔ E x ∧ ¬ w₀.T s x := by
  constructor
  · rintro ⟨hx, h₁, h₂⟩
    refine ⟨hx, fun hs => ?_⟩
    have key : ∀ w, Experience w₀ s w → (w.grue t x ↔ w₀.grue t x) := fun w hw => by
      simp only [Gruesome, hw.T_iff hs, hw.G x hs, hw.B x hs]
    by_cases hg : w₀.grue t x
    · exact h₁ fun w hw => (key w hw).mpr hg
    · exact h₂ fun w hw h => hg ((key w hw).mp h)
  · rintro ⟨hx, hs⟩
    have out : ∀ {g b : Prop} {h : ¬ (g ∧ b)},
        ((w₀.imagine s x (fun _ => False) g b h).grue t x ↔ b) := fun {g b h} =>
      (gruesome_outside fun hT => let ⟨_, _, f⟩ := (imagine_T hs).mp hT; f).trans imagine_B
    refine ⟨hx, fun h => ?_, fun h => ?_⟩
    · exact out.mp (h _ (imagine_experience (g := False) (b := False) (h := fun h => h.1) hs
        (fun _ h => h.elim)))
    · exact h _ (imagine_experience (g := False) (b := True) (h := fun h => h.1) hs
        (fun _ h => h.elim)) (out.mpr trivial)

/-- **剪定しなければ、C1–C3 は緑と grue を区別できない**(Goodman の謎)。
t以前のどの時点でも、grue の正例・反例・未定事例は、緑のそれとまったく同じである。 -/
theorem unpruned_same (hst : s ≤ t) :
    (Positive (Experience w₀ s) E (fun w => w.grue t) x ↔ Positive (Experience w₀ s) E World.G x) ∧
    (Negative (Experience w₀ s) E (fun w => w.grue t) x ↔ Negative (Experience w₀ s) E World.G x) ∧
    (Undetermined (Experience w₀ s) E (fun w => w.grue t) x ↔
      Undetermined (Experience w₀ s) E World.G x) := by
  refine ⟨and_congr_right fun hx => ?_, and_congr_right fun hx => ?_,
    class_of_grue.trans class_of_green.symm⟩
  all_goals
    by_cases hs : w₀.T s x
    · have key : ∀ w, Experience w₀ s w → (w.grue t x ↔ w.G x) := fun w hw =>
        gruesome_inside ((hw.T_iff hs).mpr (evidence_inside hst hs))
      constructor
      · intro h w hw; have := h w hw; simpa only [key w hw] using this
      · intro h w hw; have := h w hw; simpa only [key w hw] using this
    · have h₁ := (class_of_grue (t := t)).mpr ⟨hx, hs⟩
      have h₂ := class_of_green.mpr ⟨hx, hs⟩
      first
        | exact ⟨fun h => absurd h h₁.2.1, fun h => absurd h h₂.2.1⟩
        | exact ⟨fun h => absurd h h₁.2.2, fun h => absurd h h₂.2.2⟩

/-- だから、緑が投射されるなら、剪定しないままの grue も投射されることになってしまう。 -/
theorem unpruned_projected (hst : s ≤ t) :
    Commitments (Experience w₀ s) E (fun w => w.grue t) ↔ Commitments (Experience w₀ s) E World.G := by
  have b := fun x => unpruned_same (w₀ := w₀) (E := E) (x := x) hst
  constructor
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x => (b x).2.2.mp, c₂.imp fun x => (b x).1.mp,
      fun h => c₃ (h.imp fun x => (b x).2.1.mpr)⟩
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x => (b x).2.2.mpr, c₂.imp fun x => (b x).1.mpr,
      fun h => c₃ (h.imp fun x => (b x).2.1.mp)⟩

/-- 剪定樹の後件 `Tx∧Gx`。 -/
abbrev World.pruned (w : World U τ) (t : τ) (x : U) : Prop := w.T t x ∧ w.G x

/-- 余命が尽きた後:t以後の時点では、剪定樹に未定事例はなく、まだ観測されていないエメラルドはどれも反例である。 -/
theorem lifespan_after (hts : t ≤ s) :
    ¬ Undetermined (Experience w₀ s) E (fun w => w.pruned t) x ∧
    (E x → ¬ w₀.T s x → Negative (Experience w₀ s) E (fun w => w.pruned t) x) := by
  have neg : ¬ w₀.T s x → Settled (Experience w₀ s) fun w => ¬ w.pruned t x := by
    rintro hs w hw ⟨⟨r, hr, h⟩, _⟩
    have hrs := Std.le_trans hr hts
    exact hs ⟨r, hrs, (hw.exam x r hrs).mp h⟩
  refine ⟨fun ⟨hx, h₁, h₂⟩ => ?_, fun hx hs => ⟨hx, neg hs⟩⟩
  by_cases hs : w₀.T s x
  · have key : ∀ w, Experience w₀ s w → (w.pruned t x ↔ w₀.pruned t x) := fun w hw => by
      simp only [World.pruned, hw.T_iff hs, hw.G x hs]
    by_cases hp : w₀.pruned t x
    · exact h₁ fun w hw => (key w hw).mpr hp
    · exact h₂ fun w hw h => hp ((key w hw).mp h)
  · exact h₂ (neg hs)

/-- §4「それ(t)を過ぎるとC3を破る」。まだ観測されていないエメラルドが一つでもあれば、それが反例になる。
未定事例を「真偽が定まっていない個体」とする以上、別の前提は要らない。 -/
theorem expired_breaks_C3 (hts : t ≤ s) (hnew : ∃ x, E x ∧ ¬ w₀.T s x) :
    ∃ x, Negative (Experience w₀ s) E (fun w => w.pruned t) x :=
  hnew.imp fun _ h => (lifespan_after hts).2 h.1 h.2

variable [LT τ] [Std.LawfulOrderLT τ]

/-- **余命のあいだ**:t より前の時点では、剪定樹の正例・反例・未定事例は、緑のそれとまったく同じである。 -/
theorem lifespan_before (hst : s < t) :
    (Positive (Experience w₀ s) E (fun w => w.pruned t) x ↔ Positive (Experience w₀ s) E World.G x) ∧
    (Negative (Experience w₀ s) E (fun w => w.pruned t) x ↔ Negative (Experience w₀ s) E World.G x) ∧
    (Undetermined (Experience w₀ s) E (fun w => w.pruned t) x ↔
      Undetermined (Experience w₀ s) E World.G x) := by
  have hle : s ≤ t := Std.le_of_lt hst
  have hnle : ¬ t ≤ s := Std.not_le.mpr hst
  have seenT : w₀.T s x → ∀ w, Experience w₀ s w → w.T t x := fun hs w hw =>
    (hw.T_iff hs).mpr (evidence_inside hle hs)
  have pos : (Settled (Experience w₀ s) fun w => w.pruned t x) ↔
      Settled (Experience w₀ s) fun w => w.G x := by
    refine ⟨fun h => h.deduce fun _ => (·.2), fun h w hw => ⟨?_, h w hw⟩⟩
    by_cases hs : w₀.T s x
    · exact seenT hs w hw
    · exact absurd (h _ (imagine_experience (later := fun _ => False) (g := False) (b := False)
        (h := fun h => h.1) hs (fun _ h => h.elim))) (fun h => imagine_G.mp h)
  have neg : (Settled (Experience w₀ s) fun w => ¬ w.pruned t x) ↔
      Settled (Experience w₀ s) fun w => ¬ w.G x := by
    refine ⟨fun h w hw hg => ?_, fun h => h.deduce fun _ hn hp => hn hp.2⟩
    by_cases hs : w₀.T s x
    · exact h w hw ⟨seenT hs w hw, hg⟩
    · exact h _ (imagine_experience (later := (· = t)) (g := True) (b := False)
        (h := fun h => h.2) hs (fun r e hr => hnle (e ▸ hr)))
        ⟨(imagine_T hs).mpr ⟨t, Std.le_refl t, rfl⟩, imagine_G.mpr trivial⟩
  exact ⟨and_congr_right fun _ => pos, and_congr_right fun _ => neg,
    and_congr_right fun _ => and_congr (not_congr pos) (not_congr neg)⟩

/-- **剪定樹は「t までの余命が宣告された緑の投射」である**(§4)。
t より前なら、剪定樹が投射されるのは、緑が投射されるとき、かつそのときに限る。
t以後は、緑がどうであれ、剪定樹が投射されることはない。 -/
theorem life_limited :
    (s < t → (Commitments (Experience w₀ s) E (fun w => w.pruned t) ↔
      Commitments (Experience w₀ s) E World.G)) ∧
    (t ≤ s → ¬ Commitments (Experience w₀ s) E fun w => w.pruned t) := by
  refine ⟨fun h => ?_, fun h c => let ⟨_, hx⟩ := c.C1; (lifespan_after h).1 hx⟩
  have b := fun x => lifespan_before (w₀ := w₀) (E := E) (x := x) h
  constructor
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x => (b x).2.2.mp, c₂.imp fun x => (b x).1.mp,
      fun h => c₃ (h.imp fun x => (b x).2.1.mpr)⟩
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun x => (b x).2.2.mpr, c₂.imp fun x => (b x).1.mpr,
      fun h => c₃ (h.imp fun x => (b x).2.1.mp)⟩

/-- **§4「剪定樹の投射クラスはC3によって実質的にtまでの部分に制限される」**。
観測されるまでずっと剪定樹の未定事例でありつづけるエメラルドは、t以前に観測されるエメラルドだけである。
(緑と、剪定する前の grue については、`class_of_green`・`class_of_grue` により、どのエメラルドもそうである。) -/
theorem effective_class (hx : E x) :
    (∀ s, ¬ w₀.T s x → Undetermined (Experience w₀ s) E (fun w => w.pruned t) x) ↔ w₀.T t x := by
  constructor
  · intro h
    refine Classical.byContradiction fun ht => ?_
    exact (lifespan_after (Std.le_refl t)).1 (h t ht)
  · intro ht s hs
    have hst : s < t := Std.not_le.mp fun hts => hs (evidence_inside hts ht)
    exact (lifespan_before hst).2.2.mpr (class_of_green.mpr ⟨hx, hs⟩)
end Order
end Lifespan

/-! ## 5.5 制限をはめた投射(§4, §7) -/

section Restriction
variable {U : Type}

/-- 緑の仮説=「境界の内側では緑」+「境界の外側でも緑」。 -/
theorem green_splits {E Q X : U → Prop} :
    Hyp E X ↔ Hyp (fun x => E x ∧ Q x) X ∧ Hyp (fun x => E x ∧ ¬ Q x) X := by
  constructor
  · exact fun h => ⟨fun x hx => h x hx.1, fun x hx => h x hx.1⟩
  · intro ⟨h₁, h₂⟩ x hx
    by_cases hq : Q x
    · exact h₁ x ⟨hx, hq⟩
    · exact h₂ x ⟨hx, hq⟩

/-- grue の仮説=「境界の内側では**緑**」+「境界の外側では青」。
緑と grue は前半を共有し、違いは境界の外への延ばし方だけにある。 -/
theorem grue_splits {E Q X Y : U → Prop} :
    Hyp E (Gruesome Q X Y) ↔
      Hyp (fun x => E x ∧ Q x) X ∧ Hyp (fun x => E x ∧ ¬ Q x) Y := by
  constructor
  · exact fun h => ⟨fun x hx => (gruesome_inside hx.2).mp (h x hx.1),
      fun x hx => (gruesome_outside hx.2).mp (h x hx.1)⟩
  · intro ⟨h₁, h₂⟩ x hx
    by_cases hq : Q x
    · exact (gruesome_inside hq).mpr (h₁ x ⟨hx, hq⟩)
    · exact (gruesome_outside hq).mpr (h₂ x ⟨hx, hq⟩)

/-- 投射:何を(`content`)、どの範囲の事例について(`cls`)予測するか。 -/
structure Projection (U : Type) where
  content : U → Prop
  cls : U → Prop

/-- 投射が言っていること:「この範囲の事例は、どれも `content` である」。 -/
def Projection.claim (p : Projection U) : Prop := Hyp p.cls p.content

/-- q の投射を、p の範囲の外(投射クラスの差分。§7)にまで延ばすこと。 -/
def Projection.beyond (p q : Projection U) : Prop := Hyp (fun x => q.cls x ∧ ¬ p.cls x) q.content

/-- p は「q の投射に制限をはめた投射」である:範囲は q の範囲の一部であり、その範囲では q と同じことを言う。 -/
structure Restricts (p q : Projection U) : Prop where
  narrower : ∀ x, p.cls x → q.cls x
  same : ∀ x, p.cls x → (p.content x ↔ q.content x)

/-- 制限をはめた投射は、もとの投射に包摂される。両者が対立することはない。 -/
theorem Restricts.subsumed {p q : Projection U} (h : Restricts p q) (hq : q.claim) : p.claim :=
  fun x hx => (h.same x hx).mpr (hq x (h.narrower x hx))

/-- もとの投射=制限をはめた投射+制限の外への延長。 -/
theorem Restricts.splits {p q : Projection U} (h : Restricts p q) :
    q.claim ↔ p.claim ∧ p.beyond q := by
  constructor
  · exact fun hq => ⟨h.subsumed hq, fun x hx => hq x hx.1⟩
  · rintro ⟨hp, hb⟩ x hx
    by_cases hc : p.cls x
    · exact (h.same x hc).mp (hp x hc)
    · exact hb x ⟨hx, hc⟩

/-- 緑の投射。`S x` は「投射の時点までに観測された」。範囲は、まだ観測されていないエメラルドの全体(`class_of_green`)。 -/
abbrev greenP (E S G : U → Prop) : Projection U := ⟨G, fun x => E x ∧ ¬ S x⟩
/-- 剪定する前の grue の投射。範囲は緑と同じ(`class_of_grue`)。 -/
abbrev grueP (E S T G B : U → Prop) : Projection U := ⟨Gruesome T G B, fun x => E x ∧ ¬ S x⟩
/-- 剪定樹 `∀x(Ex→(Tx∧Gx))` の投射。範囲は、実質的に t までの部分に制限される(`effective_class`)。 -/
abbrev prunedP (E S T G : U → Prop) : Projection U :=
  ⟨fun x => T x ∧ G x, fun x => (E x ∧ ¬ S x) ∧ T x⟩

/-- §4「剪定樹は、投射クラスを制限された緑の投射として、緑の投射に包摂される」。 -/
theorem pruned_restricts_green (E S T G : U → Prop) :
    Restricts (prunedP E S T G) (greenP E S G) where
  narrower _ hx := hx.1
  same _ hx := ⟨(·.2), fun h => ⟨hx.2, h⟩⟩

/-- **剪定樹の投射が言っているのは、「t以前に観測されるエメラルドは緑である」ということである**(余命付きの緑)。
緑の投射が言っているのは、「エメラルドは緑である」ということである。
`seen`:投射の時点までに観測されたエメラルドが緑であることは、経験したことなので、どちらの投射でも前提になっている。 -/
theorem pruned_says_limited {E S T G : U → Prop} (seen : Hyp (fun x => E x ∧ S x) G) :
    ((prunedP E S T G).claim ↔ Hyp (fun x => E x ∧ T x) G) ∧ ((greenP E S G).claim ↔ Hyp E G) := by
  refine ⟨⟨fun h x ⟨hx, ht⟩ => ?_, fun h x hx => ⟨hx.2, h x ⟨hx.1.1, hx.2⟩⟩⟩,
    ⟨fun h x hx => ?_, fun h x hx => h x hx.1⟩⟩
  all_goals by_cases hs : S x
  · exact seen x ⟨hx, hs⟩
  · exact (h x ⟨⟨hx, hs⟩, ht⟩).2
  · exact seen x ⟨hx, hs⟩
  · exact h x ⟨hx, hs⟩
end Restriction

/-! ## 5.6 問いの還流(§5)

緑の仮説も grue の仮説も、「t以前に観測されるエメラルドは緑である」という部分と、その先についての部分とに分けられる。

| 仮説 | t以前に観測されるエメラルド | その先のエメラルド | |
| --- | --- | --- | --- |
| 緑 | 緑である | 緑である | `green_splits` |
| 剪定する前の grue | 緑である | 青である | `grue_splits` |
| 剪定した後の grue | 緑である | 何も言わない | `pruned_says_limited` |

剪定した後に残る違いは、「その先のエメラルドも緑である」という一文だけである。だから、余命付きの緑よりも普遍的な緑を選ぶ基準を
求める問いは、「なぜ緑を t よりも後にまで延ばしてよいのか」という問いになる。論理だけから出るので、「正当化」については何も仮定しない。 -/

section Return
variable {W U : Type}

/-- Q のかわりに P を選ぶことで、**付け加わる分**:Q を認めたうえで、さらに P とまで言うこと。 -/
def Added (Q P : W → Prop) (w : W) : Prop := Q w → P w

/-- 余命付きの緑:「t以前に観測されるエメラルドは緑である」(Q が Tx、X が Gx)。 -/
abbrev Limited (E Q X : W → U → Prop) (w : W) : Prop := Hyp (fun x => E w x ∧ Q w x) (X w)
/-- 普遍的な緑:「エメラルドは緑である」。 -/
abbrev Universal (E X : W → U → Prop) (w : W) : Prop := Hyp (E w) (X w)
/-- **緑を t よりも後にまで延ばすこと**:余命付きの緑に、「その先のエメラルドも緑である」を付け加えること。 -/
def Extend (E Q X : W → U → Prop) : W → Prop :=
  Added (Limited E Q X) fun w => Hyp (fun x => E w x ∧ ¬ Q w x) (X w)

/-- **問いの還流**(§5)。余命付きの緑のかわりに普遍的な緑を選ぶことで付け加わる分は、緑を t よりも後にまで延ばすことそのものである。
左辺は「『t以前に観測された』という限定を外すこと」とも読めるので、そう言い換えても同じ問いである。 -/
theorem question_returns (E Q X : W → U → Prop) :
    Added (Limited E Q X) (Universal E X) = Extend E Q X :=
  funext fun _ => propext ⟨fun h hl => (green_splits.mp (h hl)).2, fun h hl => green_splits.mpr ⟨hl, h hl⟩⟩

/-- **剪定しなければ、こうはならない**。剪定する前の grue を選ぶことで付け加わるのは、「その先のエメラルドは Y(青)である」という、
緑とは対立する一文である。このとき問われるのは、対立する二つの延ばし方のどちらを選ぶかである。 -/
theorem unpruned_adds_rival (E Q X Y : W → U → Prop) :
    Added (Limited E Q X) (fun w => Hyp (E w) (Gruesome (Q w) (X w) (Y w))) =
      Added (Limited E Q X) fun w => Hyp (fun x => E w x ∧ ¬ Q w x) (Y w) :=
  funext fun _ => propext ⟨fun h hl => (grue_splits.mp (h hl)).2, fun h hl => grue_splits.mpr ⟨hl, h hl⟩⟩

/-- **一般形**(§7)。p が「q に制限をはめた投射」でありさえすれば、p のかわりに q を選ぶことで付け加わる分は、
q をその制限の外(投射クラスの差分)にまで延ばすことである。t・grue・C3 には触れていないので、変種にもそのまま当てはまる。 -/
theorem return_from_restriction {p q : W → Projection U} (h : ∀ w, Restricts (p w) (q w)) :
    Added (fun w => (p w).claim) (fun w => (q w).claim) =
      Added (fun w => (p w).claim) fun w => (p w).beyond (q w) :=
  funext fun w => propext ⟨fun f hp => ((h w).splits.mp (f hp)).2, fun f hp => (h w).splits.mpr ⟨hp, f hp⟩⟩
end Return

/-! ## 5.7 Hume の問い(§5)

Hume の問いは、**経験したことでも、そこからの論理的帰結(演繹)でもない予測は、なぜ正当化されるのか**、という問いとする。 -/

section Hume
variable {W U : Type}

/-- **Hume の問いの対象になる予測**:経験したことでも、そこから演繹できることでもない。 -/
def Humean (Exp P : W → Prop) : Prop := ¬ Settled Exp P

/-- 投射クラスの個体についての予測は、そうであるという予測も、そうでないという予測も、Hume の問いの対象である。
だから、「この問いの対象になる予測は、何でも正当化される」と答えるわけにはいかない。
答えは、これまでに成り立ってきた報告をその先へ延ばすこと(帰納)についてのものになる(次の `HumeAnswered`)。 -/
theorem undetermined_is_humean {Exp : W → Prop} {E : U → Prop} {K : W → U → Prop} {x : U}
    (h : Undetermined Exp E K x) : Humean Exp (fun w => K w x) ∧ Humean Exp fun w => ¬ K w x := h.2

/-- **Hume の問いに答えが与えられている**。`J P` は「P は正当化されている」と読む。
報告 X が、これまでに観測された範囲 S で成り立ってきたなら、どんな範囲 Q の先へ X を延ばすことも、
それが経験したことでも演繹できることでもないときにまで、正当化されている、という意味である。

なぜ正当化されるのかには立ち入らない。`J` がどんな法則に従うかも、何一つ仮定しない。
X には、剪定した後の報告の述語(GB言語なら緑)を入れる。剪定する前の緑と grue の両方に当てはめると、
対立する二つの延ばし方(5.8 `extensions_conflict`)が、どちらも正当化されることになってしまう。 -/
def HumeAnswered (J : (W → Prop) → Prop) (Exp : W → Prop) (E S X : W → U → Prop) : Prop :=
  Settled Exp (Limited E S X) → ∀ Q : W → U → Prop, Humean Exp (Extend E Q X) → J (Extend E Q X)
end Hume

section Beyond
variable {U τ : Type} [LE τ] {w₀ : World U τ} {E : U → Prop} {o t : τ}

/-- 緑が投射されているなら、これまでに観測されたエメラルドが緑であることは、経験から定まっている(C3)。 -/
theorem seen_is_green (h : Commitments (Experience w₀ o) E World.G) :
    Settled (Experience w₀ o) (Limited (fun _ => E) (fun w => w.T o) World.G) := by
  rintro w hw x ⟨hx, r, hr, hxr⟩
  have ho : w₀.T o x := ⟨r, hr, (hw.exam x r hr).mp hxr⟩
  exact (hw.G x ho).mpr <| Classical.byContradiction fun hg =>
    h.C3 ⟨x, hx, fun v hv hvg => hg ((hv.G x ho).mp hvg)⟩

/-- **緑を t よりも後にまで延ばすことは、Hume の問いの対象である**(§5)。余命付きの緑をまるごと認めたとしても、
その先のエメラルドも緑であることは、経験したことでも、演繹できることでもない。t はどう取ってもよい。
後半は、𝔊𝔅言語で grue を延ばす場合(§5.1)。 -/
theorem extension_is_humean (h : Commitments (Experience w₀ o) E World.G) :
    Humean (Experience w₀ o) (Extend (fun _ => E) (fun w => w.T t) World.G) ∧
    Humean (Experience w₀ o) (Extend (fun _ => E) (fun w => w.T t) fun w => w.grue t) := by
  obtain ⟨x, hx⟩ := h.C1
  obtain ⟨hE, hs⟩ := class_of_green.mp hx
  -- x がこの先ずっと観測されず、緑でも青でもない状況
  have hw : Experience w₀ o (w₀.imagine o x (fun _ => False) False False (fun h => h.1)) :=
    imagine_experience hs fun _ h => h.elim
  have hT : ¬ (w₀.imagine o x (fun _ => False) False False (fun h => h.1)).T t x :=
    fun hT => let ⟨_, _, f⟩ := (imagine_T hs).mp hT; f
  have inside : ∀ y, E y ∧ (w₀.imagine o x (fun _ => False) False False (fun h => h.1)).T t y →
      (w₀.imagine o x (fun _ => False) False False (fun h => h.1)).G y := by
    rintro y ⟨hy, r, _, ⟨hro, hr⟩ | ⟨_, f⟩⟩
    · exact seen_is_green h _ hw y ⟨hy, r, hro, .inl ⟨hro, hr⟩⟩
    · exact f.elim
  exact ⟨fun hset => imagine_G.mp (hset _ hw inside x ⟨hE, hT⟩),
    fun hset => imagine_B.mp ((gruesome_outside hT).mp
      (hset _ hw (fun y hy => (gruesome_inside hy.2).mpr (inside y hy)) x ⟨hE, hT⟩))⟩

/-- **§5 の結び**:「Hume の問いにもし答えが与えられたならば、それに連動して閉じる」。
答えが与えられれば、余命付きの緑のかわりに普遍的な緑を選ぶことも、連動して正当化される。 -/
theorem closes_with_hume (h : Commitments (Experience w₀ o) E World.G) (t : τ) (J : (World U τ → Prop) → Prop)
    (answer : HumeAnswered J (Experience w₀ o) (fun _ => E) (fun w => w.T o) World.G) :
    J (Added (Limited (fun _ => E) (fun w => w.T t) World.G) (Universal (fun _ => E) World.G)) :=
  question_returns _ _ _ ▸ answer (seen_is_green h) _ (extension_is_humean h).1

/-- 余命付きの緑も、t が投射時点より先なら、それ自体が Hume の問いの対象である。
o と t のあいだに観測されるエメラルドについての予測を含むからである。 -/
theorem limited_is_humean [LT τ] [Std.IsLinearOrder τ] [Std.LawfulOrderLT τ] (hot : o < t)
    (h : ∃ x, E x ∧ ¬ w₀.T o x) :
    Humean (Experience w₀ o) (Limited (fun _ => E) (fun w => w.T t) World.G) := by
  obtain ⟨x, hE, hs⟩ := h
  intro hset
  exact imagine_G.mp (hset _ (imagine_experience (later := (· = t)) (g := False) (b := False)
    (h := fun h => h.1) hs fun r e hr => Std.not_le.mpr hot (e ▸ hr)) x
      ⟨hE, (imagine_T hs).mpr ⟨t, Std.le_refl t, rfl⟩⟩)
end Beyond

/-! ## 5.8 言語の対称性(§5.1) -/

section Languages
variable {W U : Type}

/-- grue:`(Tx∧Gx)∨(¬Tx∧Bx)` -/
abbrev 𝔊 (T G B : U → Prop) : U → Prop := Gruesome T G B
/-- bleen:`(Tx∧Bx)∨(¬Tx∧Gx)` -/
abbrev 𝔅 (T G B : U → Prop) : U → Prop := Gruesome T B G

/-- §5.1「𝔊𝔅言語では、緑は (Tx∧𝔊x)∨(¬Tx∧𝔅x) と書かれ」。翻訳として正しい。 -/
theorem green_in_GB' (T G B : U → Prop) (x : U) :
    G x ↔ Gruesome T (𝔊 T G B) (𝔅 T G B) x := by
  by_cases h : T x
  · exact ((gruesome_inside h).trans (gruesome_inside h)).symm
  · exact ((gruesome_outside h).trans (gruesome_outside h)).symm

/-- 緑と青が両立しないことと、grue と bleen が両立しないことは同値である。
だから 𝒜 も二つの言語で同じ形になる。 -/
theorem incompatible_iff (T G B : U → Prop) :
    (∀ x, ¬ (G x ∧ B x)) ↔ ∀ x, ¬ (𝔊 T G B x ∧ 𝔅 T G B x) := by
  refine forall_congr' fun x => not_congr ?_
  by_cases h : T x
  · exact (and_congr (gruesome_inside h) (gruesome_inside h)).symm
  · exact and_comm.trans (and_congr (gruesome_outside h) (gruesome_outside h)).symm

/-- §5.1 𝔊𝔅言語で緑を報告すると、その樹は(緑の仮説と同値だが)grue と同じ形になり、
第4部の `grue_pruned` がそのまま適用されて `∀x(Ex→(Tx∧𝔊x))` に剪定される。 -/
theorem green_tree_in_GB' (E T G B : U → Prop) :
    Tree (reading E T (𝔊 T G B) (𝔅 T G B)) (toDNF ante) (toDNF cons) ↔ Hyp E G := by
  rw [tree_is_grue]
  exact forall_congr' fun x => imp_congr_right fun _ => (green_in_GB' T G B x).symm

/-- **二つの言語の剪定樹は、同じ命題である**。GB言語で grue を剪定した `∀x(Ex→(Tx∧Gx))` と、
𝔊𝔅言語で緑を剪定した `∀x(Ex→(Tx∧𝔊x))` は同値である。違うのは、t より先への延ばし方だけである。 -/
theorem pruned_trees_coincide (E T G B : U → Prop) :
    Hyp E (fun x => T x ∧ G x) ↔ Hyp E (fun x => T x ∧ 𝔊 T G B x) :=
  forall_congr' fun _ => imp_congr_right fun _ =>
    and_congr_right fun h => (gruesome_inside h).symm

/-- 余命付きの仮説も、どちらの言語で書いても同じ命題である。 -/
theorem limited_in_both_languages (E T G B : W → U → Prop) :
    Limited E T (fun w => 𝔊 (T w) (G w) (B w)) = Limited E T G :=
  funext fun _ => propext <| forall_congr' fun _ => forall_congr' fun h => gruesome_inside h.2

/-- 二つの言語の延ばし方は、t以前には観測されないエメラルドがある限り、両立しない。 -/
theorem extensions_conflict {E T G B : U → Prop} (hGB : ∀ x, ¬ (G x ∧ B x))
    (hnew : ∃ x, E x ∧ ¬ T x) :
    ¬ (Hyp (fun x => E x ∧ ¬ T x) G ∧ Hyp (fun x => E x ∧ ¬ T x) (𝔊 T G B)) :=
  fun ⟨h₁, h₂⟩ => let ⟨x, hx, ht⟩ := hnew
    hGB x ⟨h₁ x ⟨hx, ht⟩, (gruesome_outside ht).mp (h₂ x ⟨hx, ht⟩)⟩

/-- §5.1「問いの回収は言語にアイソモルフィックに生ずる」。𝔊𝔅言語では、同じ余命付きの仮説のかわりに普遍的な grue を選ぶことで
付け加わる分は、grue を t よりも後にまで延ばすことである。`question_returns` の緑を grue に替えただけで、形は変わらない。 -/
theorem question_returns_in_GB' (E T G B : W → U → Prop) :
    Added (Limited E T G) (Universal E fun w => 𝔊 (T w) (G w) (B w)) =
      Extend E T fun w => 𝔊 (T w) (G w) (B w) :=
  limited_in_both_languages E T G B ▸ question_returns E T _
end Languages

/-- §5.1 𝔊𝔅言語でも、Hume の問いに答えが与えられれば、連動して閉じる。 -/
theorem closes_in_GB' {U τ : Type} [LE τ] [Std.IsLinearOrder τ] {w₀ : World U τ} {E : U → Prop} {o t : τ}
    (hot : o ≤ t) (h : Commitments (Experience w₀ o) E World.G) (J : (World U τ → Prop) → Prop)
    (answer : HumeAnswered J (Experience w₀ o) (fun _ => E) (fun w => w.T o) fun w => w.grue t) :
    J (Added (Limited (fun _ => E) (fun w => w.T t) World.G) (Universal (fun _ => E) fun w => w.grue t)) :=
  question_returns_in_GB' _ _ _ _ ▸ answer
    (fun w hw x hx => (gruesome_inside (evidence_inside hot hx.2)).mpr (seen_is_green h w hw x hx))
    _ (extension_is_humean h).2

/-! ## 5.9 互いを参照する立場(§6.1 末尾) -/

/-- 色の語。 -/
inductive Word | green | blue | grue | bleen

/-- §6.1「互いを参照する立場を考えると、今度は展開が循環して与式が定まらず」。
`r a b` を「b を説明(展開)すると a が現れる」とする。緑が grue で、grue が緑で説明されるなら、
展開がかならず止まるような説明の順序は存在しない。 -/
theorem mutual_reference_never_bottoms_out (r : Word → Word → Prop)
    (h₁ : r .grue .green) (h₂ : r .green .grue) : ¬ WellFounded r := by
  intro wf
  have : ∀ w, w = Word.green ∨ w = Word.grue → False := fun w => by
    induction w using wf.induction with
    | _ w ih =>
      rintro (rfl | rfl)
      · exact ih _ h₁ (.inr rfl)
      · exact ih _ h₂ (.inl rfl)
  exact this _ (.inl rfl)

end Grue

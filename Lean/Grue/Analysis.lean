import Grue.Riddle
import Grue.Procedure
/-!
# 第4部 grue の投射を解析する(論文 §4, §5.1, §3.3.3)

論文 §4 の F1–F5 を一段ずつ定理にする。そのうえで、
* 同じ結果が gruesome な述語一般について成り立つこと(`gruesome_survivors`)
* 結論が何に依存しているか(一方向性、剪定の順序、立式倫理)
を調べる。
-/

namespace Grue
open Lit

/-! ## 4.1 設定(F1) -/

/-- §2.2 の原子述語。`fst`・`snd` は二つの色の述語を表す。
**GB言語**では `fst`=緑・`snd`=青、**𝔊𝔅言語**では `fst`=𝔊(grue)・`snd`=𝔅(bleen)と読む。
計算はどちらの読みかを知らない。だから、以下の計算の定理は二つの言語について同時に成り立つ(§5.1)。 -/
inductive Sym
  /-- エメラルドである -/
  | E
  /-- t以前に観測された -/
  | T
  /-- 一つ目の色(緑/𝔊) -/
  | fst
  /-- 二つ目の色(青/𝔅) -/
  | snd
  deriving DecidableEq, Repr

instance : Atoms Sym := ⟨[.E, .T, .fst, .snd], by intro a; cases a <;> simp⟩

open Sym

/-- 𝒜={Gx→¬Bx}:二つの色は両立しない。 -/
def 𝒜 : CtxB Sym := fun v => !v fst || !v snd

/-- Σ⁺={Tx⁺}:正例が t以前に観測されたことは確認済みである。 -/
def Sig : List (RowB Sym) := [.est (· T)]

/-- 前件内容 `Ex` -/
def ante : DNFL Sym := [[pos E]]
/-- 後件内容 `(Tx∧Gx)∨(¬Tx∧Bx)`。立式倫理(§3.1.3)にしたがい、言及構造を展開して書く。 -/
def cons : DNFL Sym := [[pos T, pos fst], [neg T, pos snd]]

/-! ## 4.2 F2・F3:剪定は生じない -/

/-- F2 前件内容:`Ex` はそのまま。 -/
theorem F2_ante : IsCore 𝒜.toCtx (toFormula ante) (toFormula ante) :=
  isCore_of_coreB (by decide)

/-- F2 後件内容(選言肢ごと):`Tx∧Gx` も `¬Tx∧Bx` も、単独ではそのまま。 -/
theorem F2_cells : ∀ c, c ∈ cons → IsCore 𝒜.toCtx (toFormula [c]) (toFormula [c]) := by
  intro c hc
  simp only [cons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact isCore_of_coreB (by decide)

/-- F2 後件内容(全体):そのまま。 -/
theorem F2_cons : IsCore 𝒜.toCtx (toFormula cons) (toFormula cons) :=
  isCore_of_coreB (by decide)

/-- 第二剪定期のコンテクスト Γ=𝒜∪{Ex′}。 -/
def Γ₂ : CtxB Sym := fun v => 𝒜 v && v E

/-- F3(細胞対ごと):そのまま。 -/
theorem F3_cells : ∀ c, c ∈ cons → IsCore Γ₂.toCtx (toFormula [c]) (toFormula [c]) := by
  intro c hc
  simp only [cons, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact isCore_of_coreB (by decide)

/-- F3(枝ごと):そのまま。 -/
theorem F3_cons : IsCore Γ₂.toCtx (toFormula cons) (toFormula cons) :=
  isCore_of_coreB (by decide)

/-! ## 4.3 F4:第三剪定期 -/

/-- 細胞対 1:`Ex′∧(Tx∧Gx)` -/
def pair₁ : CaseL Sym := [pos E, pos T, pos fst]
/-- 細胞対 2:`Ex′∧(¬Tx∧Bx)` -/
def pair₂ : CaseL Sym := [pos E, neg T, pos snd]

/-- §4「2 は Γ矛盾な細胞対であり」。 -/
theorem pair₂_clash : Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase pair₂) :=
  clashB_iff.mp (by decide)

/-- 同じことを、3.1 の法則だけから言う。「t以前には観測されておらず、かつ青い」をそのまま Σ⁺={Tx⁺} と突き合わせれば、矛盾する。
使うのは、「矛盾した正例情況はありえない」と ∀X(X→X⁺) だけであり、どちらも論文(§3.3.3)に書かれている。 -/
theorem pair₂_not_adopted (R : Report 𝒜.toCtx) (hT : R.Est fun v => v T = true) :
    ¬ R.Adopt (toCase pair₂) := R.not_adopt_of_est hT fun v _ hc hv => by
  have : v T = false := hc (neg T) (.tail _ (.head _))
  rw [hv] at this; cases this

/-- 細胞対 1 は Γ矛盾ではない。 -/
theorem pair₁_no_clash : ¬ Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase pair₁) :=
  fun h => absurd (clashB_iff.mpr h) (by decide)

/-- F4「1∨2 は 1 に剪定される」。 -/
theorem F4 : thirdPhase 𝒜.toCtx (Sig.map RowB.toRow) (toDNF [pair₁, pair₂]) = toDNF [pair₁] := by
  refine DNF.ext fun c => ⟨?_, ?_⟩
  · rintro ⟨⟨l, hl, rfl⟩, hc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨_, List.mem_singleton.mpr rfl, rfl⟩
    · exact absurd pair₂_clash hc
  · rintro ⟨l, hl, rfl⟩
    cases List.mem_singleton.mp hl
    exact ⟨⟨_, List.mem_cons_self, rfl⟩, pair₁_no_clash⟩

/-- F1–F5 を通した計算。剪定樹は `∀x(Ex→(Tx∧Gx))` である。 -/
theorem grue_pruned :
    analyze 𝒜 Sig ante cons = [([[pos E]], [[[pos T, pos fst]]])] := by decide

/-- 参照元の述語(GB言語なら緑、𝔊𝔅言語なら 𝔊)の投射は、何も剪定されない。 -/
theorem referent_unpruned :
    analyze 𝒜 Sig ante [[pos fst]] = [([[pos E]], [[[pos fst]]])] := by decide

/-- 同じことを、計算ではなく、論文の手順そのもの(第2部(g) `Run`)について言う。
どの剪定期で、どの順番で剪定しても、最後に残る細胞対は、前件が `Ex`、後件が `Tx∧Gx` のものだけである。 -/
theorem grue_run {V : Case Sym → Case Sym → Prop}
    (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF ante) (toDNF cons) V) (a c : Case Sym) :
    V a c ↔ a = toCase [pos E] ∧ c = toCase [pos T, pos fst] := by
  rw [h.iff_analyze, show analyzeCells 𝒜 Sig ante cons =
    [⟨⟨[pos E], [[pos E]], false⟩, [⟨[pos T, pos fst], [[pos T, pos fst]], false⟩]⟩] by decide]
  exact hasPair_single

/-- 参照元の述語の投射では、前件が `Ex`、後件が `Gx` のものだけが残る。 -/
theorem referent_run {V : Case Sym → Case Sym → Prop}
    (h : Run 𝒜.toCtx (Sig.map RowB.toRow) (toDNF ante) (toDNF [[pos fst]]) V) (a c : Case Sym) :
    V a c ↔ a = toCase [pos E] ∧ c = toCase [pos fst] := by
  rw [h.iff_analyze, show analyzeCells 𝒜 Sig ante [[pos fst]] =
    [⟨⟨[pos E], [[pos E]], false⟩, [⟨[pos fst], [[pos fst]], false⟩]⟩] by decide]
  exact hasPair_single

/-! ## 4.4 gruesome な述語一般 -/

variable {A : Type}

/-- リテラルの否定。 -/
def Lit.flip : Lit A → Lit A
  | .pos a => .neg a
  | .neg a => .pos a

theorem Lit.flip_holds {v : Val A} {l : Lit A} : l.flip.holds v ↔ ¬ l.holds v := by
  cases l <;> simp [Lit.flip, Lit.holds]

/-- §2.2 `(Qx∧Xx)∨(¬Qx∧Yx)`。 -/
def gruesomeDNF (q x y : Lit A) : DNF A := toDNF [[q, x], [q.flip, y]]

theorem gruesomeDNF_holds {q x y : Lit A} {v : Val A} :
    (gruesomeDNF q x y).holds v ↔ (q.holds v ∧ x.holds v) ∨ (¬ q.holds v ∧ y.holds v) := by
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact .inl ⟨h q (by simp [toCase, Membership.mem]; exact .head _),
        h x (by exact .tail _ (.head _))⟩
    · exact .inr ⟨Lit.flip_holds.mp (h q.flip (.head _)), h y (.tail _ (.head _))⟩
  · rintro (⟨hq, hx⟩ | ⟨hq, hy⟩)
    · refine ⟨_, ⟨_, List.mem_cons_self, rfl⟩, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact hq
      · cases List.mem_singleton.mp hl; exact hx
    · refine ⟨_, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩, fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | hl
      · exact Lit.flip_holds.mpr hq
      · cases List.mem_singleton.mp hl; exact hy

/-- **gruesome な述語についての一般定理**(§2.2, §4, §7)。
Q・X・Y は一つの原子述語(またはその否定)で書かれているとする。コンテクスト Γ が何であれ、次の二つだけを仮定する。
* `hXY`:X と Y は Γ の下で両立しない(§2.2「X と排反する任意の述語 Y」)
* `hne`:与式は Γ必然ではない(必然なら ∅ となり、そもそも投射されない)

`(Qx∧Xx)∨(¬Qx∧Yx)` から除去だけで(=合記を経ずに)得た Γ同値な式 D について、`Q` と両立する場合は、
`Qx∧Xx` と Γ同値なものに限られる。Γ=𝒜∪{前件セル} と取れば、「Q と両立する場合」とは、
Σ⁺={Qx⁺} の第三剪定期を生き残る場合のことである。
すなわち、`Y` による恣意的な予測は、どんな Y を選んでも残らない。 -/
theorem gruesome_survivors {Γ : Ctx A} {q x y : Lit A} {D : DNF A}
    (hXY : ∀ v, Γ v → ¬ (x.holds v ∧ y.holds v))
    (hne : ¬ ∀ v, Γ v → (gruesomeDNF q x y).holds v)
    (hd : DeletesEq D (gruesomeDNF q x y)) (he : GEquiv Γ D (gruesomeDNF q x y))
    {c : Case A} (hc : c ∈ D) (hcomp : ∃ v, Γ v ∧ c.holds v ∧ q.holds v) :
    ∀ v, Γ v → (c.holds v ↔ q.holds v ∧ x.holds v) := by
  have ent : ∀ v, Γ v → c.holds v → (q.holds v ∧ x.holds v) ∨ (¬ q.holds v ∧ y.holds v) :=
    fun v hv h => gruesomeDNF_holds.mp ((he v hv).mp ⟨c, hc, h⟩)
  have hnonempty : ∃ l, l ∈ c := Classical.byContradiction fun hn => hne fun v hv =>
    (he v hv).mp ⟨c, hc, fun l hl => absurd ⟨l, hl⟩ hn⟩
  obtain ⟨_, ⟨m, hm, rfl⟩, hsub⟩ := hd.sub hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  intro v hv
  rcases hm with rfl | rfl
  · -- c は {Q, X} の部分
    constructor
    · intro h
      rcases ent v hv h with h' | ⟨hnq, hy⟩
      · exact h'
      · -- c は Q を含まないので X だけからなる。すると X と Y が両立してしまう
        obtain ⟨l, hl⟩ := hnonempty
        rcases List.mem_cons.mp (hsub l hl) with rfl | hl'
        · exact absurd (h _ hl) hnq
        · cases List.mem_singleton.mp hl'
          exact absurd ⟨h _ hl, hy⟩ (hXY v hv)
    · rintro ⟨hq, hx⟩ l hl
      rcases List.mem_cons.mp (hsub l hl) with rfl | hl'
      · exact hq
      · cases List.mem_singleton.mp hl'; exact hx
  · -- c は {¬Q, Y} の部分。Q と両立するなら矛盾する
    exfalso
    obtain ⟨w, hw, hcw, hqw⟩ := hcomp
    obtain ⟨l, hl⟩ := hnonempty
    rcases ent w hw hcw with ⟨_, hx⟩ | ⟨hnq, _⟩
    · rcases List.mem_cons.mp (hsub l hl) with rfl | hl'
      · exact Lit.flip_holds.mp (hcw _ hl) hqw
      · cases List.mem_singleton.mp hl'
        exact hXY w hw ⟨hx, hcw _ hl⟩
    · exact hnq hqw

/-- 生き残る場合は実際にある(`Q∧X` がありうる限り)。上の定理と合わせると、
第三剪定期のあとに残るのは、ちょうど `Qx∧Xx` である。 -/
theorem gruesome_survivor_exists {Γ : Ctx A} {q x y : Lit A} {D : DNF A}
    (he : GEquiv Γ D (gruesomeDNF q x y)) (hpos : ∃ v, Γ v ∧ q.holds v ∧ x.holds v) :
    ∃ c, c ∈ D ∧ ∃ v, Γ v ∧ c.holds v ∧ q.holds v := by
  obtain ⟨v, hv, hq, hx⟩ := hpos
  obtain ⟨c, hc, h⟩ := (he v hv).mpr (gruesomeDNF_holds.mpr (.inl ⟨hq, hx⟩))
  exact ⟨c, hc, v, hv, h, hq⟩

/-- 「X と Y が両立しない」という仮定は省けない。Y を X 自身にとれば(両立しすぎる場合)、
与式は X へと剪定され、境界 Q は残らない。これは §3.3.1 の「(F∧コーギー)∨(¬F∧コーギー)」の例であり、
緑を場合分けで書いただけの報告に余命が付かないことを示す。 -/
theorem case_split_green_is_green :
    analyze 𝒜 Sig ante [[pos T, pos fst], [neg T, pos fst]] = [([[pos E]], [[[pos fst]]])] := by
  decide

/-! ## 4.5 この結論は何に依存しているか -/

/-- **一方向性の役割**(§3.3.3)。もし ∀X(X→X⁺) を双方向 X↔X⁺ に替えると、Σ⁺={Tx⁺} の下で
「Tx∧Gx の採用」と「Gx の採用」が区別できなくなる。すると Tx は虚なものとして剪定され、
grue はただの緑になり、余命は消える。余命が残るのは、条件が一方向だからである。 -/
theorem two_way_would_erase_lifespan (m : Model₃ 𝒜.toCtx (Sig.map RowB.toRow))
    (two_way : ∀ c, m.Adopt c ↔ m.sit.Est fun v => c.holds v) :
    m.Adopt (toCase pair₁) ↔ m.Adopt (toCase [pos E, pos fst]) := by
  have hT : ∀ v, m.sit.isOpen v → v T = true := m.rows _ (List.mem_singleton.mpr rfl)
  rw [two_way, two_way]
  constructor
  · intro h v hv l hl
    refine h v hv l ?_
    rcases List.mem_cons.mp hl with rfl | hl
    · exact .head _
    · cases List.mem_singleton.mp hl; exact .tail _ (.tail _ (.head _))
  · intro h v hv l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact h v hv _ (.head _)
    · rcases List.mem_cons.mp hl with rfl | hl
      · exact hT v hv
      · cases List.mem_singleton.mp hl; exact h v hv _ (.tail _ (.head _))

/-- 一方向のままなら、二つの採用は区別される。 -/
theorem one_way_keeps_lifespan :
    ∃ m : Model₃ 𝒜.toCtx (Sig.map RowB.toRow),
      m.Adopt (toCase [pos E, pos fst]) ∧ ¬ m.Adopt (toCase pair₁) := by
  have h : ¬ Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase [pos E, pos fst]) :=
    fun h => absurd (clashB_iff.mpr h) (by decide)
  obtain ⟨m, hm⟩ := exists_only_of_not_clash h
  exact ⟨m, (hm _).mpr rfl, fun h' => absurd (sameCase_iff.mpr ((hm _).mp h')) (by decide)⟩

/-- **順序の役割**(§3.3, §7.4)。Tx を(確認済みの事柄としてではなく)最初から普通のコンテクストに
入れてしまうと、grue の後件はただの緑 `Gx` へと剪定され、余命は残らない。 -/
theorem sigma_too_early_erases_lifespan :
    IsCore (CtxB.toCtx fun v => 𝒜 v && v T) (toFormula cons) (toFormula [[pos fst]]) :=
  isCore_of_coreB (by decide)

/-- **立式倫理の役割**(§3.1.3, §6.1)。grue を原始述語 `𝔊x` として(定義は 𝒜 に置いて)書くと、
投射解析は何も剪定しない。論文が「体系内の規則ではなく立式の倫理である」と断るとおりである。 -/
inductive Sym'
  | E | T | G | B | gr
  deriving DecidableEq, Repr

instance : Atoms Sym' := ⟨[.E, .T, .G, .B, .gr], by intro a; cases a <;> simp⟩

/-- 𝒜={𝔊x↔((Tx∧Gx)∨(¬Tx∧Bx)), Gx→¬Bx} -/
def 𝒜' : CtxB Sym' := fun v =>
  (v .gr == ((v .T && v .G) || (!v .T && v .B))) && (!v .G || !v .B)

theorem primitive_grue_unpruned :
    analyze 𝒜' [.est (· .T)] [[pos .E]] [[pos .gr]] = [([[pos .E]], [[[pos .gr]]])] := by decide

/-- **判定は性質ではなく表現に対するもの**(§5.1, §3.2.2)。`𝔊x` と `(Tx∧Gx)∨(¬Tx∧Bx)` は 𝒜 の下で
同値だが、投射解析の結果は異なる。 -/
theorem not_a_function_of_property :
    GEquiv 𝒜'.toCtx (toDNF [[pos .gr]]) (toDNF [[pos .T, pos .G], [neg .T, pos .B]]) ∧
    analyze 𝒜' [.est (· .T)] [[pos .E]] [[pos .gr]] ≠
      analyze 𝒜' [.est (· .T)] [[pos .E]] [[pos .T, pos .G], [neg .T, pos .B]] :=
  ⟨equivB_iff.mp (by decide), by decide⟩

end Grue

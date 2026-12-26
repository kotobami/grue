import Grue.Main
/-!
# 第8部 補足命題と境界条件の検証

論証の前提や境界条件に関する補足命題を確かめる。

1. はじめから全体を与式として剪定しても、grue の剪定は変わらない(8.1)。
2. 「t以前に観測された」は、証拠の上では無害である(8.2)。
3. 「確認済み」と「採用」の違いと、トートロジーの扱い(8.3)。
4. 言語は、問いの書き方で決まっている(8.4)。
5. 暗がりの「犬か猫」(8.5)。
6. 「真偽が定まっている」を狭く読むと、どうなるか(8.6)。
-/

namespace Grue
open Lit

/-! ## 8.1 部分から剪定するか、全体から剪定するか(§3.3, §7.4) -/

section Rules
variable {A : Type} [DecidableEq A] [Atoms A]

/-- F1–F5 のうち、F2・F3 の進め方(`stage`)を取り替えられるようにしたもの。
論文は `twoStage`(選言肢ごとに剪定してから、全体を剪定する)。`wholeStage` にすると「はじめから全体を与式として剪定する」になる。 -/
def analyzeWith (stage : CtxB A → List (Cell A) → Option (List (Cell A)))
    (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) : List (List (CaseL A) × List (List (CaseL A))) :=
  List.map (fun b : Branch A => (b.ante.names, b.cons.map (·.names))) <|
    match stage 𝒜 (φ.map .plain), stage 𝒜 (ψ.map .plain) with
    | some as, some bs =>
      (as.filterMap fun a =>
        (stage (fun v => 𝒜 v && evalC v a.lits) bs).map fun cs => (⟨a, cs⟩ : Branch A))
      |>.map (fun b => { b with cons := b.cons.filter fun c => !clashB 𝒜 Sig (b.ante.lits ++ c.lits) })
      |>.filter fun b => !b.cons.isEmpty
    | _, _ => []

/-- 取り替えなければ、論文の規則そのものである。 -/
theorem analyzeWith_paper (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) :
    analyzeWith twoStage 𝒜 Sig φ ψ = analyze 𝒜 Sig φ ψ := rfl
end Rules

open Sym in
/-- 全体から剪定しても、grue の剪定樹は変わらない(`fst`・`snd` を 𝔊・𝔅 と読めば、𝔊𝔅言語の緑についても同じ)。
grue の青の選言肢が落ちるのは第三剪定期であり、F4 はもともと 1∨2 の全体を与式としているからである。 -/
theorem grue_from_the_whole :
    analyzeWith wholeStage 𝒜 Sig ante cons = [([[pos E]], [[[pos T, pos fst]]])] ∧
    analyzeWith wholeStage 𝒜 Sig ante [[pos fst]] = [([[pos E]], [[[pos fst]]])] := by
  constructor <;> decide

open Examples Zoo in
/-- 変わる例もある。「コーギーは、犬∨人懐こい」は、部分から剪定すれば「犬」だけが(コーギーについては必然なので)落ちて
「人懐こい」が残る。全体から剪定すれば、選言の全体が必然なので ∅ となり、何も投射されない。 -/
theorem corgi_dog_or_friendly :
    analyze (fun v => imp (v «コーギー») (v «犬»)) [] [[pos «コーギー»]] [[pos «犬»], [pos «人懐こい»]] =
      [([[pos «コーギー»]], [[[pos «人懐こい»]]])] ∧
    analyzeWith wholeStage (fun v => imp (v «コーギー») (v «犬»)) [] [[pos «コーギー»]]
      [[pos «犬»], [pos «人懐こい»]] = [] := by
  constructor <;> decide

/-! ## 8.2 「t以前に観測された」の無害さ(§2.2, §3.3.3) -/

section Harmless
variable {U : Type}

/-- 緑のエメラルドが grue でもあるのは、それが t以前に観測されるとき、かつそのときに限る。 -/
theorem agreement_iff_examined {T G B : U → Prop} (hGB : ∀ x, ¬ (G x ∧ B x)) {x : U} (hG : G x) :
    𝔊 T G B x ↔ T x :=
  ⟨fun h => h.elim (·.1) fun h => absurd ⟨hG, h.2⟩ (hGB x), fun h => .inl ⟨h, hG⟩⟩

/-- **問いが立つための条件**。§2.2 は、境界 Q を「その時点ではすべての証拠に成り立つ述語」から作ると定めている。
この条件は、謎を作るのに十分なだけでなく、必要でもある。緑の証拠 `Ev`(どれも緑である事例の集まり)が、
そのまま grue の証拠にもなるのは、証拠のどれもが「t以前に観測された」とき、かつそのときに限るからである。
だから、問いを立てる人は、証拠について Tx が成り立つことを、すでに認めている。 -/
theorem riddle_needs_examined {Ev T G B : U → Prop} (hGB : ∀ x, ¬ (G x ∧ B x))
    (hG : ∀ x, Ev x → G x) : (∀ x, Ev x → 𝔊 T G B x) ↔ ∀ x, Ev x → T x :=
  ⟨fun h x hx => (agreement_iff_examined hGB (hG x hx)).mp (h x hx),
   fun h x hx => (agreement_iff_examined hGB (hG x hx)).mpr (h x hx)⟩
end Harmless

/-- **Tx は、証拠の上では無害である**。Tx が確認済みなら、どんな内容 X に Tx を付け足しても、
確認済みかどうかは変わらない。(投射の上では無害でないことは、第5部の `life_limited`・`effective_class` を参照。) -/
theorem examined_is_harmless {A : Type} {𝒜 : Ctx A} (s : Situation 𝒜) {Q : Val A → Prop}
    (hQ : s.Est Q) (X : Val A → Prop) : (s.Est fun v => Q v ∧ X v) ↔ s.Est X :=
  ⟨fun h v hv => (h v hv).2, fun h v hv => ⟨hQ v hv, h v hv⟩⟩

open Sym in
/-- **Σ⁺={Tx⁺} は、別に仮定しなくてよい**。「緑であることも grue であることも、正例について確認済みである」という
問いの前提(§3.3.3)だけを Σ⁺ に入れても、同じ剪定が出る。 -/
theorem grue_pruned_from_same_evidence :
    analyze 𝒜 [.est (· fst), .est fun v => evalD v cons] ante cons =
      [([[pos E]], [[[pos T, pos fst]]])] := by decide

/-! ## 8.3 「確認済み」と「採用」

∀X(X→X⁺) には、二つの概念が出てくる。

* **確認済み**(X⁺)は、正例についての話である。観測によって消えずに残った可能性の、どれにおいても X であることをいう。
* **採用**(印のない X)は、報告が何と言っているかの話である。採用されているなら確認済みだが、逆は言えない。

同値な報告には、二種類ある(§3.4 の末尾)。

* 剪定すると同じ式になるもの(「コーギー」と「(F∧コーギー)∨(¬F∧コーギー)」など)。虚スキーマの定義と剪定によって、同じ報告に
  正規化される。トートロジーを含む報告を退けるための仮定は、どこにも置いていない(`pruning_keeps_the_report`)。
* 剪定しても同じ式にならないもの(「人」と「男∨女」)。別の報告のままである(`person_report`)。 -/

section Adoption
variable {A : Type}

open Examples Zoo in
/-- **確認済みだからといって、採用されているとは限らない**(§3.3.3 の一方向性)。「コーギーである」という報告が採用されていれば、
犬であることも確認済みになる。しかし、「犬である」という報告が採用されたことにはならない。 -/
theorem corgi_report :
    let Γ : CtxB Zoo := fun v => imp (v «コーギー») (v «犬»)
    (∀ m : Model₃ Γ.toCtx [], m.Adopt (toCase [pos «コーギー»]) → m.sit.Est fun v => v «犬» = true) ∧
    ∃ m : Model₃ Γ.toCtx [], m.Adopt (toCase [pos «コーギー»]) ∧ ¬ m.Adopt (toCase [pos «犬»]) := by
  intro Γ
  constructor
  · intro m h v hv
    have h₁ : v «コーギー» = true := m.bridge _ h v hv _ (.head _)
    have h₂ : Γ v = true := m.sit.analytic v hv
    simpa [Γ, imp, h₁] using h₂
  · have h : ¬ Clash Γ.toCtx [] (toCase [pos «コーギー»]) := fun h =>
      absurd (clashB_iff (Sig := []).mpr h) (by decide)
    obtain ⟨m, hm⟩ := exists_only_of_not_clash h
    exact ⟨m, (hm _).mpr rfl, fun h' => absurd (sameCase_iff.mpr ((hm _).mp h')) (by decide)⟩

/-- **報告 D が採用されている**。論文の理路に合わせて、D をそれ以上除けない式にまで剪定してから、採用を問う:
剪定し尽くした式に、採用されている細胞対があることである。剪定で何も残らなければ(∅)、何も報告していない(§3.2.2)。
共記があるときは、「いずれの共記項も採用されているものとして、連言の関係にあると読む」(§3.3.4)。 -/
def Model₃.Reports {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) (D : Formula A) : Prop :=
  ∀ N, PruningFrame.DeletionMinimal (𝔽 := dnfFrame 𝒜) D N → ∃ c, c ∈ N.1 ∧ (∃ l, l ∈ c) ∧ m.Adopt c

/-- **剪定は、何が報告されているかを変えない**。虚スキーマの定義と剪定だけから出る。
`m` は何でもよいので、採用については何も仮定していない。 -/
theorem pruning_keeps_the_report {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) {D P : Formula A}
    (h : PruningFrame.Prunes (𝔽 := dnfFrame 𝒜) D P) : m.Reports D ↔ m.Reports P :=
  forall_congr' fun _ => imp_congr_left h.minimal_iff

/-- **トートロジーだけの報告は、何も報告していない**。§3.2.2 の「剪定によって与式が消える場合(Γ必然)」が ∅ になることも、
剪定から出る。採用の側で「トートロジーは採用されない」と仮定しているのではない(`m` は何でもよい)。 -/
theorem tautology_alone_reports_nothing {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) {D : Formula A}
    (h : ∀ v, 𝒜 v → D.1.holds v) : ¬ m.Reports D := by
  classical
  intro hD
  obtain ⟨N, hN⟩ := PruningFrame.exists_minimal (𝔽 := dnfFrame 𝒜) D
  obtain ⟨c, hc, ⟨l, hl⟩, _⟩ := hD N hN
  -- N の細胞対 c から条件をすべて除き、残りの細胞対もすべて除いた式。それでも、まだ D と同値である
  let nothing : Case A := fun _ => False
  let E : DNF A := fun d => d = nothing
  have hdel : DeletesEq E N.1 := by
    refine ⟨fun d => if d = c then some nothing else none, ?_, ?_⟩
    · intro d e he
      dsimp only at he
      split at he
      · cases he; exact fun _ hk => hk.elim
      · cases he
    · intro d
      constructor
      · intro hd
        have hd : d = nothing := hd
        exact ⟨c, hc, by simp [hd]⟩
      · rintro ⟨e, _, he⟩
        dsimp only at he
        split at he
        · cases he; rfl
        · cases he
  have hne : E ≠ N.1 := fun e => by
    have : c ∈ E := e ▸ hc
    have : c = nothing := this
    exact (this ▸ hl : l ∈ nothing).elim
  refine hN.least ⟨E, hdel.finite N.2⟩ ⟨hdel, hne⟩ fun v hv => ?_
  exact ⟨fun _ => h v hv, fun _ => ⟨nothing, rfl, fun _ hk => hk.elim⟩⟩

/-- 実式が M なら、D が採用されているとは、M の(空でない)細胞対のどれかが採用されていることである。 -/
theorem reports_iff_core {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) {D M : Formula A}
    (h : IsCore 𝒜 D M) : m.Reports D ↔ ∃ c, c ∈ M.1 ∧ (∃ l, l ∈ c) ∧ m.Adopt c :=
  ⟨fun hD => hD M ((h M).mpr rfl), fun hM N hN => (h N).mp hN ▸ hM⟩

open Examples Zoo in
/-- §3.3.1 の例。「(F∧コーギー)∨(¬F∧コーギー)」も、矛盾を付け足した「コーギー∨(F∧¬F)」も、「コーギー」に正規化される。
だから、これらが採用されているとは、「コーギーである」が採用されていることにほかならない。
トートロジーを含む報告を退けるための仮定は、どこにも要らない。 -/
theorem tautology_is_normalised (m : Model₃ (CtxB.toCtx fun _ : Val Zoo => true) []) :
    (m.Reports (toFormula [[pos F, pos «コーギー»], [neg F, pos «コーギー»]]) ↔ m.Adopt (toCase [pos «コーギー»])) ∧
    (m.Reports (toFormula [[pos «コーギー»], [pos F, neg F]]) ↔ m.Adopt (toCase [pos «コーギー»])) := by
  have one : (∃ c, c ∈ (toFormula [[pos «コーギー»]]).1 ∧ (∃ l, l ∈ c) ∧ m.Adopt c) ↔
      m.Adopt (toCase [pos «コーギー»]) :=
    ⟨fun ⟨_, ⟨l, hl, e⟩, _, ha⟩ => by cases List.mem_singleton.mp hl; exact e ▸ ha,
     fun ha => ⟨_, ⟨_, .head _, rfl⟩, ⟨pos «コーギー», .head _⟩, ha⟩⟩
  exact ⟨(reports_iff_core m (isCore_of_coreB (by decide))).trans one,
    (reports_iff_core m (isCore_of_coreB (by decide))).trans one⟩

open Examples Person in
/-- **同値でも、実式が違えば、別の報告である**(§3.4 の末尾の例)。「人である」と「男か女である」は、𝒜={人↔(男∨女)} の下で同値なので、
一方が確認済みなら、他方も確認済みである。しかし、剪定しても同じ式にはならないので、「人である」という報告が採用されているからといって、
「男か女である」という報告まで採用されたことにはならない。 -/
theorem person_report :
    (∀ s : Situation 𝒜p.toCtx,
      (s.Est fun v => (toDNF [[pos «人»]]).holds v) ↔ s.Est fun v => (toDNF [[pos «男»], [pos «女»]]).holds v) ∧
    ∃ m : Model₃ 𝒜p.toCtx [], m.Reports (toFormula [[pos «人»]]) ∧
      ¬ m.Reports (toFormula [[pos «男»], [pos «女»]]) := by
  constructor
  · intro s
    have h := person_vs_male_or_female.1
    exact ⟨fun hs v hv => (h v (s.analytic v hv)).mp (hs v hv),
      fun hs v hv => (h v (s.analytic v hv)).mpr (hs v hv)⟩
  · have h : ¬ Clash 𝒜p.toCtx [] (toCase [pos «人»]) := fun h =>
      absurd (clashB_iff (Sig := []).mpr h) (by decide)
    obtain ⟨m, hm⟩ := exists_only_of_not_clash h
    refine ⟨m, (reports_iff_core m person_vs_male_or_female.2.1).mpr
      ⟨_, ⟨_, .head _, rfl⟩, ⟨pos «人», .head _⟩, (hm _).mpr rfl⟩, ?_⟩
    rw [reports_iff_core m person_vs_male_or_female.2.2.1]
    rintro ⟨_, ⟨l, hl, rfl⟩, _, ha⟩
    have e := sameCase_iff.mpr ((hm _).mp ha)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact absurd e (by decide)
end Adoption

/-! ## 8.4 言語は、問いの書き方で決まっている(§5.1, §6.1)

次の二つは、その次の定理のための補題である。 -/

theorem toCase_pair_inj {A : Type} {a b c : Lit A} (h : toCase [a, b] = toCase [a, c]) : b = c := by
  have m : ∀ l, l ∈ [a, b] ↔ l ∈ [a, c] := fun l => iff_of_eq (congrFun h l)
  have h₁ := (m b).mp (.tail _ (.head _))
  have h₂ := (m c).mpr (.tail _ (.head _))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with rfl | h₁
  · rcases h₂ with h₂ | h₂ <;> exact h₂.symm
  · exact h₁

theorem toCase_cross {A : Type} {q x y : Lit A} (h : toCase [q, x] = toCase [q.flip, y]) :
    x = q.flip ∧ y = q := by
  have hf : q ≠ q.flip := by cases q <;> nofun
  have m : ∀ l, l ∈ [q, x] ↔ l ∈ [q.flip, y] := fun l => iff_of_eq (congrFun h l)
  have h₁ := (m q).mp (.head _)
  have h₂ := (m q.flip).mpr (.head _)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  exact ⟨(h₂.resolve_left hf.symm).symm, (h₁.resolve_left hf).symm⟩

/-- どの述語が参照元か(言語)は、性質からは決まらない(第4部 `not_a_function_of_property`)が、
問いの書き方からは決まる。`(Qx∧Xx)∨(¬Qx∧Yx)` と書かれた式から、境界 Q の両側に置かれた X と Y は、一通りに読み取れる。
だから、言語を選ぶという課題が、問いとは別に残ることはない(§6.1)。 -/
theorem written_form_fixes_language {A : Type} {q x y x' y' : Lit A}
    (h : gruesomeDNF q x y = gruesomeDNF q x' y') : x = x' ∧ y = y' := by
  have mem : ∀ {l : CaseL A} {x y : Lit A}, toCase l ∈ gruesomeDNF q x y →
      toCase l = toCase [q, x] ∨ toCase l = toCase [q.flip, y] := by
    rintro l x y ⟨k, hk, e⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact .inl e
    · exact .inr e
  have fst : ∀ x y : Lit A, toCase [q, x] ∈ gruesomeDNF q x y := fun _ _ => ⟨_, .head _, rfl⟩
  have snd : ∀ x y : Lit A, toCase [q.flip, y] ∈ gruesomeDNF q x y :=
    fun _ _ => ⟨_, .tail _ (.head _), rfl⟩
  constructor
  · rcases mem (h ▸ fst x y) with e | e
    · exact toCase_pair_inj e
    · rcases mem (h ▸ fst x' y') with e' | e'
      · exact (toCase_pair_inj e').symm
      · exact (toCase_cross e).1.trans (toCase_cross e').1.symm
  · rcases mem (h ▸ snd x y) with e | e
    · rcases mem (h ▸ snd x' y') with e' | e'
      · exact (toCase_cross e.symm).2.trans (toCase_cross e'.symm).2.symm
      · exact (toCase_pair_inj e').symm
    · exact toCase_pair_inj e

/-! ## 8.5 暗がりの「犬か猫」(§3.3.3, §6.2)

論文にはない例である。暗がりで「犬か猫のどちらかだ」とだけ分かった場合の判定は、第6部で計算した。
* どちらとも分からなかったのが**たまたま**なら、「犬∨猫」はそのまま投射される(`Examples.dogcat_by_accident`)。
* どちらとも確かめられないことが **setup に属する**なら、「犬∨猫」は投射されない(`Examples.dogcat_not_projected`)。
  見たものを「何か動物」と報告すれば、投射される(`Examples.dogcat_as_animal`)。

次の定理は、一つ目の背後にある一般的な事実である。 -/

/-- **setup が語らないことは、第三剪定期で選言肢を落とす理由にならない**(§3.3.3、§6.2)。
Σ⁺ に「確認されていない」という行がなければ、確認済みのことと両立する選言肢は、すべて残る。 -/
theorem silent_setup_prunes_nothing {A : Type} {𝒜 : Ctx A} {Sig : List (Row A)} {D : DNF A}
    (silent : ∀ X, Row.notEst X ∉ Sig) (possible : ∀ c, c ∈ D → ∃ v, Remaining 𝒜 Sig c v) :
    thirdPhase 𝒜 Sig D = D := by
  funext c
  refine propext ⟨(·.1), fun hc => ⟨hc, fun hclash => ?_⟩⟩
  rcases (clash_iff 𝒜 Sig c).mp hclash with h | ⟨X, hX, _⟩
  · exact h (possible c hc)
  · exact silent X hX

/-! ## 8.6 「真偽が定まっている」を狭く読むと(§3.2.1, §4)

本稿の未定事例は、「前件に含まれるが、真偽が定まっていない個体」である。論文には「hの未定事例」とだけあるので、
「まだ観測されていない個体」と狭く読む読者もありうる。その読み方と比べる。 -/

section Narrow
variable {U τ : Type} [LE τ]

/-- 狭い読み方での C1–C3。未定事例は「まだ観測されていないもの」、正例と反例は「観測して、そうだと(そうでないと)分かったもの」。 -/
structure NarrowCommitments (w₀ : World U τ) (s : τ) (E : U → Prop) (K : World U τ → U → Prop) : Prop where
  C1 : ∃ x, E x ∧ ¬ w₀.T s x
  C2 : ∃ x, E x ∧ w₀.T s x ∧ K w₀ x
  C3 : ¬ ∃ x, E x ∧ w₀.T s x ∧ ¬ K w₀ x

/-- 緑については、二つの読み方は一致する。だから、違いに気づきにくい。 -/
theorem narrow_agrees_on_green {w₀ : World U τ} {s : τ} {E : U → Prop} :
    NarrowCommitments w₀ s E World.G ↔ Commitments (Experience w₀ s) E World.G := by
  have seen : ∀ {x}, E x → ¬ Undetermined (Experience w₀ s) E World.G x → w₀.T s x := fun hx h =>
    Classical.byContradiction fun hs => h (class_of_green.mpr ⟨hx, hs⟩)
  have pos : ∀ x, Positive (Experience w₀ s) E World.G x ↔ E x ∧ w₀.T s x ∧ w₀.G x := fun x =>
    ⟨fun ⟨hx, h⟩ => ⟨hx, seen hx fun hu => hu.2.1 h, h w₀ (.refl w₀ s)⟩,
     fun ⟨hx, hs, hg⟩ => ⟨hx, fun _ hw => (hw.G x hs).mpr hg⟩⟩
  have neg : ∀ x, Negative (Experience w₀ s) E World.G x ↔ E x ∧ w₀.T s x ∧ ¬ w₀.G x := fun x =>
    ⟨fun ⟨hx, h⟩ => ⟨hx, seen hx fun hu => hu.2.2 h, h w₀ (.refl w₀ s)⟩,
     fun ⟨hx, hs, hg⟩ => ⟨hx, fun _ hw h => hg ((hw.G x hs).mp h)⟩⟩
  constructor
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun _ => class_of_green.mpr, c₂.imp fun x => (pos x).mpr,
      fun h => c₃ (h.imp fun x => (neg x).mp)⟩
  · exact fun ⟨c₁, c₂, c₃⟩ => ⟨c₁.imp fun _ => class_of_green.mp, c₂.imp fun x => (pos x).mp,
      fun h => c₃ (h.imp fun x => (neg x).mpr)⟩

/-- しかし、剪定樹については食い違う。狭く読むと、t を過ぎても、新しいエメラルドが観測されるまでは C1–C3 が成り立ちつづけ、
余命が尽きない場合がある。§4 の「それを過ぎるとC3を破る」は、「真偽が定まっていない個体」と読んだときに言える(第5部 `expired_breaks_C3`)。 -/
theorem narrow_reading_outlives_t : ∃ (w₀ : World Bool Nat) (t s : Nat), t < s ∧
    NarrowCommitments w₀ s (fun _ => True) (fun w => w.pruned t) ∧
    ¬ Commitments (Experience w₀ s) (fun _ => True) fun w => w.pruned t := by
  -- `false` は時点 0 に観測された緑のエメラルド、`true` はずっと観測されないエメラルド
  let w₀ : World Bool Nat := ⟨fun x r => x = false ∧ r = 0, fun _ => True, fun _ => False, fun _ h => h.2⟩
  have hf : ∀ r, w₀.T r false := fun r => ⟨0, Nat.zero_le r, rfl, rfl⟩
  refine ⟨w₀, 1, 2, by decide, ⟨⟨true, trivial, fun ⟨_, _, h⟩ => nomatch h.1⟩,
    ⟨false, trivial, hf 2, hf 1, trivial⟩, ?_⟩, life_limited.2 (by decide)⟩
  rintro ⟨x, _, ⟨_, _, hx⟩, h⟩
  exact h ⟨hx.1 ▸ hf 1, trivial⟩
end Narrow

end Grue

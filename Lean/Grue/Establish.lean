import Grue.Deletion
/-!
# 第3部 確認済み(⁺)・正例情況 Σ⁺・第三剪定期(論文 §3.3.3)

論文の Γ=𝒜∪Σ⁺∪{∀X(X→X⁺)} を形式化する。

1. 印のない X は「X が正例内容として採用されている」と読む(論文の注意書きどおり)。
   これを `Adopt` と書く。`∀X(X→X⁺)` は、「採用されているなら確認済みである」という一方向の条件 `bridge` になる。
2. ⁺ について置く法則は、論文が明示しているもの(矛盾した正例情況はありえない)だけである(3.1)。
   §4 の細胞対 2 は、これだけで剪定される(第4部 `pair₂_not_adopted`)。
3. 第三剪定期に特別な規則はいらない。(I)–(III) の一般論に Γ₃ を入れるだけで、
   「Γ矛盾な細胞対を除くこと」が出てくる(`thirdPhase_is_pruning`)。
-/

namespace Grue
variable {A : Type}

/-! ## 3.1 ⁺ の法則 -/

/-- 「正例に具有されていることが確認済みである」(X⁺)。置く法則は、論文が明示しているものだけである:
矛盾した正例情況はありえない。つまり、確認済みのことをいくつ合わせても、𝒜 の下で矛盾しない。 -/
structure Plus (𝒜 : Ctx A) where
  Est : (Val A → Prop) → Prop
  consistent : ∀ L : List (Val A → Prop), (∀ X, X ∈ L → Est X) → ∃ v, 𝒜 v ∧ ∀ X, X ∈ L → X v

/-- 論文が例に挙げる X⁺∧(¬X)⁺ は、その特別な場合である。 -/
theorem Plus.not_both {𝒜 : Ctx A} (P : Plus 𝒜) (X : Val A → Prop) :
    ¬ (P.Est X ∧ P.Est fun v => ¬ X v) := fun ⟨h₁, h₂⟩ =>
  let ⟨_, _, h⟩ := P.consistent [X, fun v => ¬ X v] (by simp [h₁, h₂])
  h _ (.tail _ (.head _)) (h _ (.head _))

/-- 投射者の報告。`Adopt c` は「c が正例内容として採用されている」、
`bridge` は §3.3.3 の ∀X(X→X⁺)(一方向性)。 -/
structure Report (𝒜 : Ctx A) extends Plus 𝒜 where
  Adopt : Case A → Prop
  bridge : ∀ c, Adopt c → Est fun v => c.holds v

/-- §3.3.3 の対偶 ∀X(¬(X⁺)→¬(X)):「具有が確認されていない性質は採用されていない」。
¬(X) は「X は採用されていない」であって「¬X が採用されている」ではない。 -/
theorem Report.contrapositive {𝒜 : Ctx A} (R : Report 𝒜) (c : Case A)
    (h : ¬ R.Est fun v => c.holds v) : ¬ R.Adopt c := fun ha => h (R.bridge c ha)

/-- **確認済みの X と矛盾する細胞対は、採用できない**。採用されていれば、その内容も確認済みになり、X と矛盾するからである。
§4 の「Σ⁺={Tx⁺} であるから、2 は Γ矛盾な細胞対であり」の中身。 -/
theorem Report.not_adopt_of_est {𝒜 : Ctx A} (R : Report 𝒜) {X : Val A → Prop} {c : Case A}
    (hX : R.Est X) (hc : ∀ v, 𝒜 v → c.holds v → ¬ X v) : ¬ R.Adopt c := fun ha =>
  let ⟨v, h𝒜, h⟩ := R.consistent [X, fun v => c.holds v] (by simp [hX, R.bridge c ha])
  hc v h𝒜 (h _ (.tail _ (.head _))) (h _ (.head _))

/-- **「確認されていない」ことを理由に落とす場合**(§3.3.3 の「宇宙船の部品」)。このときだけは、
「P かつ X が確認済みなら、X も確認済みである」(`part`)という一歩も使う。「林檎であり、かつ宇宙船の部品である」が確認済みなら、
「宇宙船の部品である」も確認済みだ、と言ってはじめて、「宇宙船の部品であることは確認されていない」とぶつかるからである。 -/
theorem Report.not_adopt_of_not_est {𝒜 : Ctx A} (R : Report 𝒜)
    (part : ∀ P X : Val A → Prop, R.Est (fun v => P v ∧ X v) → R.Est X)
    {P X : Val A → Prop} {c : Case A} (hc : (fun v => c.holds v) = fun v => P v ∧ X v)
    (hX : ¬ R.Est X) : ¬ R.Adopt c := fun ha => hX (part P X (hc ▸ R.bridge c ha))

/-! ## 3.2 正例情況を「まだ開かれている可能性」の集まりとして表す -/

/-- 正例について、これまでに確認されたことと矛盾しない可能性の集まり。空ではなく、𝒜 を守る。
たとえば、暗がりで何かを見て「犬か猫のどちらかだ」とだけ分かったのなら、犬である可能性と猫である可能性の二つが残っている。 -/
structure Situation (𝒜 : Ctx A) where
  isOpen : Val A → Prop
  nonempty : ∃ v, isOpen v
  analytic : ∀ v, isOpen v → 𝒜 v

/-- X⁺:残っているどの可能性においても X である。上の例なら、「動物である」や「犬か猫である」は確認済みだが、
「犬である」は確認済みではない(猫である可能性が残っているから)。「犬ではない」も確認済みではない。 -/
def Situation.Est {𝒜 : Ctx A} (s : Situation 𝒜) (X : Val A → Prop) : Prop :=
  ∀ v, s.isOpen v → X v

/-- この表し方は、3.1 の法則を満たす。そのうえ、確認済みのことから帰結することも確認済みになる。
計算ツールの判定は、この表し方と一致する(3.4)。3.1 の法則だけで考えた場合との違いは、3.5 で調べる。 -/
def Situation.toPlus {𝒜 : Ctx A} (s : Situation 𝒜) : Plus 𝒜 where
  Est := s.Est
  consistent _ h := let ⟨v, hv⟩ := s.nonempty; ⟨v, s.analytic v hv, fun X hX => h X hX v hv⟩

/-- Σ⁺ の行:X⁺ か ¬(X⁺)。 -/
inductive Row (A : Type) where
  | est (X : Val A → Prop)
  | notEst (X : Val A → Prop)

/-- 正例情況が Σ⁺ のすべての行を満たす。 -/
def Situation.Satisfies {𝒜 : Ctx A} (s : Situation 𝒜) (Sig : List (Row A)) : Prop :=
  ∀ r, r ∈ Sig → match r with
    | .est X => s.Est X
    | .notEst X => ¬ s.Est X

/-- §3.3.3「Xと¬Xのいずれも確認されていないこと、即ち¬(X⁺)と¬((¬X)⁺)がともに成り立つことはありうる」。 -/
theorem both_unestablished_possible :
    ∃ (s : Situation (fun _ : Val Unit => True)) (X : Val Unit → Prop),
      ¬ s.Est X ∧ ¬ s.Est fun v => ¬ X v :=
  ⟨⟨fun _ => True, ⟨fun _ => true, trivial⟩, fun _ _ => trivial⟩, fun v => v () = true,
    fun h => by simpa using h (fun _ => false) trivial,
    fun h => h (fun _ => true) trivial rfl⟩

/-! ## 3.3 Γ₃ のモデルと第三剪定期 -/

/-- Γ₃=𝒜∪Σ⁺∪{∀X(X→X⁺)} のモデル:Σ⁺ を満たす正例情況と、それに照らして正しい採用。
採用(`Adopt`)は細胞対ごとに決まり、課せられる条件は「採用されているなら確認済み」(`bridge`)だけである。
たとえば、「人である」という報告を採用したからといって、同値な「男か女である」という報告まで採用したことにはしない(§3.4 末尾の例)。
トートロジーの付け足し(A∧⊤ など)については、ここでは何も仮定しない。それは、虚スキーマの定義と剪定によって
第一・第二剪定期までに正規化されるので、第三剪定期には来ないからである(第8部 8.3)。 -/
structure Model₃ (𝒜 : Ctx A) (Sig : List (Row A)) where
  sit : Situation 𝒜
  rows : sit.Satisfies Sig
  Adopt : Case A → Prop
  bridge : ∀ c, Adopt c → sit.Est fun v => c.holds v

/-- Γ矛盾な細胞対:Γ₃ のどのモデルでも採用されえない。 -/
def Clash (𝒜 : Ctx A) (Sig : List (Row A)) (c : Case A) : Prop :=
  ∀ m : Model₃ 𝒜 Sig, ¬ m.Adopt c

/-- 第三剪定期の与式の読み:細胞対の論理和は「どれかの細胞対が**採用されている**」と読む。
(§3.3.3「如何なる剪定期においても与式は被観測性の言及を負うからである」)。 -/
def Equiv₃ (𝒜 : Ctx A) (Sig : List (Row A)) (P S : DNF A) : Prop :=
  ∀ m : Model₃ 𝒜 Sig, (∃ c, c ∈ P ∧ m.Adopt c) ↔ (∃ c, c ∈ S ∧ m.Adopt c)

/-- 第三剪定期に、§3.1 の一般論をそのまま当てはめたもの(Γ同値を Γ₃ に関する同値にしただけ)。 -/
def frame₃ (𝒜 : Ctx A) (Sig : List (Row A)) : PruningFrame where
  F := Formula A
  del P S := Deletes P.1 S.1
  del_trans h₁ h₂ := (dnfFrame 𝒜).del_trans h₁ h₂
  del_wf := deletes_wf
  eqv P S := Equiv₃ 𝒜 Sig P.1 S.1
  eqv_refl _ _ := Iff.rfl
  eqv_symm h m := (h m).symm
  eqv_trans h₁ h₂ m := (h₁ m).trans (h₂ m)

/-- 第三剪定期の仕事:「Γ矛盾な細胞対を除くことだけ」(§3.3.3)。 -/
def thirdPhase (𝒜 : Ctx A) (Sig : List (Row A)) (D : DNF A) : DNF A :=
  fun c => c ∈ D ∧ ¬ Clash 𝒜 Sig c

/-- c だけを採用するモデル。採用に課せられる条件は `bridge` だけなので、これは正当なモデルである。 -/
def Model₃.only {𝒜 : Ctx A} {Sig : List (Row A)} (m : Model₃ 𝒜 Sig) (c : Case A)
    (h : m.sit.Est fun v => c.holds v) : Model₃ 𝒜 Sig where
  sit := m.sit
  rows := m.rows
  Adopt d := d = c
  bridge d e := by subst e; exact h

theorem exists_only_of_not_clash {𝒜 : Ctx A} {Sig : List (Row A)} {c : Case A}
    (h : ¬ Clash 𝒜 Sig c) : ∃ m : Model₃ 𝒜 Sig, ∀ d, m.Adopt d ↔ d = c := by
  simp only [Clash, Classical.not_forall, Classical.not_not] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m.only c (m.bridge c hm), fun _ => Iff.rfl⟩

theorem DeletesEq.of_subset {P S : DNF A} (h : ∀ c, c ∈ P → c ∈ S) : DeletesEq P S := by
  classical
  refine ⟨fun c => if c ∈ P then some c else none, ?_, ?_⟩
  · intro c d e
    dsimp only at e
    split at e
    · cases e; exact fun _ h => h
    · cases e
  · intro d
    constructor
    · exact fun hd => ⟨d, h d hd, by simp [hd]⟩
    · rintro ⟨c, _, e⟩
      dsimp only at e
      split at e
      · next hc => cases e; exact hc
      · cases e

theorem thirdPhase_deletesEq (𝒜 : Ctx A) (Sig : List (Row A)) (D : DNF A) :
    DeletesEq (thirdPhase 𝒜 Sig D) D := DeletesEq.of_subset fun _ h => h.1

theorem thirdPhase_equiv (𝒜 : Ctx A) (Sig : List (Row A)) (D : DNF A) :
    Equiv₃ 𝒜 Sig (thirdPhase 𝒜 Sig D) D := fun m =>
  ⟨fun ⟨c, hc, ha⟩ => ⟨c, hc.1, ha⟩, fun ⟨c, hc, ha⟩ => ⟨c, ⟨hc, fun hcl => hcl m ha⟩, ha⟩⟩

/-- Γ₃ の下で D と同値な式は、生き残る細胞対をすべて含み、それ以外には Γ矛盾なものしか含まない。 -/
theorem equiv₃_shape {𝒜 : Ctx A} {Sig : List (Row A)} {P D : DNF A} (h : Equiv₃ 𝒜 Sig P D) :
    (∀ c, c ∈ thirdPhase 𝒜 Sig D → c ∈ P) ∧
    (∀ c, c ∈ P → c ∉ thirdPhase 𝒜 Sig D → Clash 𝒜 Sig c) := by
  constructor
  · rintro c ⟨hc, hcl⟩
    obtain ⟨m, hm⟩ := exists_only_of_not_clash hcl
    obtain ⟨d, hd, ha⟩ := (h m).mpr ⟨c, hc, (hm c).mpr rfl⟩
    exact (hm d).mp ha ▸ hd
  · intro c hc hn
    refine Classical.byContradiction fun hcl => ?_
    obtain ⟨m, hm⟩ := exists_only_of_not_clash hcl
    obtain ⟨d, hd, ha⟩ := (h m).mp ⟨c, hc, (hm c).mpr rfl⟩
    exact hn ⟨(hm d).mp ha ▸ hd, hcl⟩

/-- **第三剪定期は特別な規則ではない**。虚スキーマの一般的定義 (I)–(III) に Γ₃ を当てはめると、
ただ一つの「それ以上除けない式」は、Γ矛盾な細胞対を除いた式である。
細胞対の**内側**のリテラルが削られないこと(grue の Tx が残ること)も、ここから出る。 -/
theorem thirdPhase_is_pruning (𝒜 : Ctx A) (Sig : List (Row A)) (D M : Formula A) :
    PruningFrame.DeletionMinimal (𝔽 := frame₃ 𝒜 Sig) D M ↔ M.1 = thirdPhase 𝒜 Sig D.1 := by
  have hfin : (thirdPhase 𝒜 Sig D.1).Finite := (thirdPhase_deletesEq 𝒜 Sig D.1).finite D.2
  constructor
  · intro hM
    obtain ⟨h₁, h₂⟩ := equiv₃_shape hM.eqv
    refine Classical.byContradiction fun hne => ?_
    have hlt : Deletes (thirdPhase 𝒜 Sig D.1) M.1 :=
      ⟨DeletesEq.of_subset h₁, fun e => hne e.symm⟩
    exact hM.least ⟨_, hfin⟩ hlt (thirdPhase_equiv 𝒜 Sig D.1)
  · intro e
    have hM : M = ⟨thirdPhase 𝒜 Sig D.1, hfin⟩ := Subtype.ext e
    subst hM
    refine ⟨?_, thirdPhase_equiv 𝒜 Sig D.1, fun N hN he => hN.2 ?_⟩
    · by_cases h : thirdPhase 𝒜 Sig D.1 = D.1
      · exact .inl (Subtype.ext h)
      · exact .inr ⟨thirdPhase_deletesEq 𝒜 Sig D.1, h⟩
    · obtain ⟨h₁, h₂⟩ := equiv₃_shape he
      refine DNF.ext fun c => ⟨fun hc => ?_, h₁ c⟩
      refine Classical.byContradiction fun hn => ?_
      obtain ⟨d, hd, hcd⟩ := hN.1.sub hc
      obtain ⟨m, hm⟩ := exists_only_of_not_clash hd.2
      have hEst : m.sit.Est fun v => c.holds v := fun v hv =>
        Case.holds_of_subset hcd (m.bridge d ((hm d).mpr rfl) v hv)
      exact h₂ c hc hn (m.only c hEst) rfl

/-- したがって、(I)–(III) だけにしたがって剪定すれば、どの順で除いても、止まったところが第三剪定期の結果になる。 -/
theorem thirdPhase_by_hollow_schemas (𝒜 : Ctx A) (Sig : List (Row A)) {D H : Formula A}
    (h : PruningFrame.Prunes (𝔽 := frame₃ 𝒜 Sig) D H)
    (hH : PruningFrame.Halted (𝔽 := frame₃ 𝒜 Sig) H) : H.1 = thirdPhase 𝒜 Sig D.1 := by
  have shape := fun M => (thirdPhase_is_pruning 𝒜 Sig D M).mp
  have hc : ¬ PruningFrame.CoDescribed (𝔽 := frame₃ 𝒜 Sig) D := fun ⟨M₁, M₂, h₁, h₂, hne⟩ =>
    hne (Subtype.ext ((shape M₁ h₁).trans (shape M₂ h₂).symm))
  obtain ⟨M, hM⟩ := PruningFrame.exists_minimal (𝔽 := frame₃ 𝒜 Sig) D
  exact PruningFrame.halted_eq_minimal hc h hH hM ▸ shape M hM

/-! ## 3.4 Γ矛盾の判定法 -/

/-- 細胞対 c を採用したとき、なお開かれうる可能性。 -/
def Remaining (𝒜 : Ctx A) (Sig : List (Row A)) (c : Case A) (v : Val A) : Prop :=
  𝒜 v ∧ c.holds v ∧ ∀ X, Row.est X ∈ Sig → X v

/-- Γ矛盾の判定法(計算ツールが使っている方法)は、上の定義と一致する。c が Γ矛盾であるのは、
* 𝒜・c・確認済みの行をすべて満たす可能性が残っていないか、または
* 残った可能性のすべてで、「確認されていない」はずの或る X が成り立ってしまう(=X が確認されてしまう)
ときである。 -/
theorem clash_iff (𝒜 : Ctx A) (Sig : List (Row A)) (c : Case A) :
    Clash 𝒜 Sig c ↔ (¬ ∃ v, Remaining 𝒜 Sig c v) ∨
      (∃ X, Row.notEst X ∈ Sig ∧ ∀ v, Remaining 𝒜 Sig c v → X v) := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    rw [not_or, Classical.not_not] at hn
    obtain ⟨hne, hN⟩ := hn
    let s : Situation 𝒜 := ⟨Remaining 𝒜 Sig c, hne, fun _ hv => hv.1⟩
    refine h ⟨s, ?_, fun d => d = c, fun d e v hv => by subst e; exact hv.2.1⟩ rfl
    intro r hr
    cases r with
    | est X => exact fun v hv => hv.2.2 X hr
    | notEst X => exact fun hX => hN ⟨X, hr, hX⟩
  · rintro h m ha
    have hsub : ∀ v, m.sit.isOpen v → Remaining 𝒜 Sig c v := fun v hv =>
      ⟨m.sit.analytic v hv, m.bridge c ha v hv, fun X hX => m.rows _ hX v hv⟩
    rcases h with h | ⟨X, hX, hall⟩
    · obtain ⟨v, hv⟩ := m.sit.nonempty
      exact h ⟨v, hsub v hv⟩
    · exact m.rows _ hX fun v hv => hall v (hsub v hv)

/-! ## 3.5 判定は、⁺ の表し方にどこまで依るか -/

/-- 報告 R が、Σ⁺ のすべての行を満たす。 -/
def Report.Satisfies {𝒜 : Ctx A} (R : Report 𝒜) (Sig : List (Row A)) : Prop :=
  ∀ r, r ∈ Sig → match r with
    | .est X => R.Est X
    | .notEst X => ¬ R.Est X

/-- **Σ⁺ が「確認済み」(X⁺)の行だけからなるなら、判定は ⁺ の表し方に依らない**。3.1 の法則だけで考えても、
剪定される細胞対は同じである。§4 の grue(Σ⁺={Tx⁺})はこれに当たる。 -/
theorem clash_from_consistency {𝒜 : Ctx A} {Sig : List (Row A)} (only : ∀ r, r ∈ Sig → ∃ X, r = .est X)
    (c : Case A) : (∀ R : Report 𝒜, R.Satisfies Sig → ¬ R.Adopt c) ↔ Clash 𝒜 Sig c := by
  rw [clash_iff]
  constructor
  · intro h
    refine .inl fun ⟨v, h𝒜, hc, hr⟩ => ?_
    refine h ⟨⟨fun X => X v, fun L hL => ⟨v, h𝒜, hL⟩⟩, fun d => d = c, by rintro _ rfl; exact hc⟩ ?_ rfl
    intro r hr'
    obtain ⟨X, rfl⟩ := only r hr'
    exact hr X hr'
  · rintro (h | ⟨X, hX, _⟩) R hR ha
    · let L : List (Val A → Prop) := (fun v => c.holds v) ::
        Sig.filterMap fun r => match r with | .est X => some X | .notEst _ => none
      obtain ⟨v, h𝒜, hv⟩ := R.consistent L (by
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · exact R.bridge c ha
        · obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hX
          cases r with
          | est Y => cases e; exact hR _ hr
          | notEst Y => cases e)
      exact h ⟨v, h𝒜, hv _ (.head _),
        fun X hX => hv X (.tail _ (List.mem_filterMap.mpr ⟨_, hX, rfl⟩))⟩
    · obtain ⟨Y, e⟩ := only _ hX; cases e

/-- 反対に、「確認されていない」(¬(X⁺))の行だけからなるなら、3.1 の法則だけでは何も落とせない(X と同じ内容の細胞対は別である)。
だから、`Report.not_adopt_of_not_est` の `part` は省けない。 -/
theorem unconfirmed_needs_part {𝒜 : Ctx A} {Sig : List (Row A)} (only : ∀ r, r ∈ Sig → ∃ X, r = .notEst X)
    {c : Case A} (can : ∃ v, 𝒜 v ∧ c.holds v) (diff : ∀ X, Row.notEst X ∈ Sig → X ≠ fun v => c.holds v) :
    ∃ R : Report 𝒜, R.Satisfies Sig ∧ R.Adopt c := by
  obtain ⟨w, h𝒜, hw⟩ := can
  refine ⟨⟨⟨fun X => X = fun v => c.holds v, fun L h => ⟨w, h𝒜, fun X hX => by rw [h X hX]; exact hw⟩⟩,
    fun d => d = c, by rintro _ rfl; rfl⟩, ?_, rfl⟩
  intro r hr
  obtain ⟨X, rfl⟩ := only r hr
  exact diff X hr

end Grue

import Grue.Pruning
/-!
# 第2部(b) DNF への具体化(論文 §3.1.1, §3.1.3)

論文は「DNF を場合(選言肢)の集合、各場合をリテラルの集合として考えるから、並び・括弧・重複は問わない」
とする。ここではそれを字義通りに、集合(=属するかどうかの述語)として定義する。
-/

namespace Grue

variable {A : Type}

/-! ## 式と付値 -/

/-- リテラル:原子述語かその否定。`A` は原子述語の型。 -/
inductive Lit (A : Type) where
  | pos (a : A)
  | neg (a : A)
  deriving DecidableEq, Repr

/-- 場合(選言肢)=リテラルの集合。連言として読む。 -/
def Case (A : Type) : Type := Lit A → Prop

/-- DNF=場合の集合。選言として読む。 -/
def DNF (A : Type) : Type := Case A → Prop

instance : Membership (Lit A) (Case A) := ⟨fun c l => c l⟩
instance : Membership (Case A) (DNF A) := ⟨fun D c => D c⟩
instance : HasSubset (Case A) := ⟨fun c d => ∀ l, l ∈ c → l ∈ d⟩

theorem Case.ext {c d : Case A} (h : ∀ l, l ∈ c ↔ l ∈ d) : c = d :=
  funext fun l => propext (h l)

theorem DNF.ext {D E : DNF A} (h : ∀ c, c ∈ D ↔ c ∈ E) : D = E :=
  funext fun c => propext (h c)

theorem Case.Subset.antisymm {c d : Case A} (h₁ : c ⊆ d) (h₂ : d ⊆ c) : c = d :=
  Case.ext fun l => ⟨h₁ l, h₂ l⟩

/-- 付値:任意に選んだ一つの個体 x について、各原子述語が成り立つかどうか。 -/
abbrev Val (A : Type) := A → Bool

/-- コンテクスト Γ。「Γ の許で可能な付値」の集まりとして表す。 -/
abbrev Ctx (A : Type) := Val A → Prop

def Lit.holds (v : Val A) : Lit A → Prop
  | .pos a => v a = true
  | .neg a => v a = false

/-- 場合は、すべてのリテラルが成り立つときに成り立つ(連言)。 -/
def Case.holds (v : Val A) (c : Case A) : Prop := ∀ l, l ∈ c → l.holds v

/-- DNF は、どれかの場合が成り立つときに成り立つ(選言)。 -/
def DNF.holds (v : Val A) (D : DNF A) : Prop := ∃ c, c ∈ D ∧ c.holds v

/-- 除けば除くほど場合は弱く(広く)なる。 -/
theorem Case.holds_of_subset {v : Val A} {c d : Case A} (h : d ⊆ c) (hc : c.holds v) :
    d.holds v := fun l hl => hc l (h l hl)

/-- (I) の「Γ⊢P↔S」。 -/
def GEquiv (Γ : Ctx A) (P S : DNF A) : Prop := ∀ v, Γ v → (P.holds v ↔ S.holds v)

theorem GEquiv.refl (Γ : Ctx A) (S : DNF A) : GEquiv Γ S S := fun _ _ => Iff.rfl
theorem GEquiv.symm {Γ : Ctx A} {P S : DNF A} (h : GEquiv Γ P S) : GEquiv Γ S P :=
  fun v hv => (h v hv).symm
theorem GEquiv.trans {Γ : Ctx A} {P Q S : DNF A} (h₁ : GEquiv Γ P Q) (h₂ : GEquiv Γ Q S) :
    GEquiv Γ P S := fun v hv => (h₁ v hv).trans (h₂ v hv)

/-! ## 除去 -/

/-- 「P は S から選言肢もしくはリテラルを除いて得られる」。
S の各選言肢を、丸ごと除く(`none`)か、リテラルをいくつか(0個でもよい)除いたものに替える。
何も除かない場合も含む。真に何かを除く場合は `Deletes` を使う。 -/
def DeletesEq (P S : DNF A) : Prop :=
  ∃ f : Case A → Option (Case A),
    (∀ c d, f c = some d → d ⊆ c) ∧ (∀ d, d ∈ P ↔ ∃ c, c ∈ S ∧ f c = some d)

/-- (II)「P は S から選言肢もしくはリテラルを(一つ以上)除いた式である」。 -/
def Deletes (P S : DNF A) : Prop := DeletesEq P S ∧ P ≠ S

theorem DeletesEq.refl (S : DNF A) : DeletesEq S S :=
  ⟨some, fun _ _ h => by cases h; exact fun _ h => h,
    fun d => ⟨fun h => ⟨d, h, rfl⟩, fun ⟨_, h, e⟩ => by cases e; exact h⟩⟩

theorem DeletesEq.trans {P Q S : DNF A} : DeletesEq P Q → DeletesEq Q S → DeletesEq P S := by
  rintro ⟨f, hf, hP⟩ ⟨g, hg, hQ⟩
  refine ⟨fun c => (g c).bind f, ?_, ?_⟩
  · intro c d h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hd⟩ := h
    exact fun l hl => hg c e he l (hf e d hd l hl)
  · intro d
    constructor
    · intro hd
      obtain ⟨e, he, hed⟩ := (hP d).mp hd
      obtain ⟨c, hc, hce⟩ := (hQ e).mp he
      exact ⟨c, hc, by simp [hce, hed]⟩
    · rintro ⟨c, hc, h⟩
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, hed⟩ := h
      exact (hP d).mpr ⟨e, (hQ e).mpr ⟨c, hc, he⟩, hed⟩

/-- 除いて得られた式のどの場合も、もとの式の或る場合の部分である。 -/
theorem DeletesEq.sub {P S : DNF A} (h : DeletesEq P S) {d : Case A} (hd : d ∈ P) :
    ∃ c, c ∈ S ∧ d ⊆ c := by
  obtain ⟨f, hf, hP⟩ := h
  obtain ⟨c, hc, e⟩ := (hP d).mp hd
  exact ⟨c, hc, hf c d e⟩

/-! ## 有限性:DNF は有限個の場合からなり、場合は有限個のリテラルからなる -/

/-- `L` は D の場合をすべて(有限リストとして)書き出している。余計なものがあってもよい。 -/
def Covers (L : List (List (Lit A))) (D : DNF A) : Prop :=
  ∀ c, c ∈ D → ∃ l, l ∈ L ∧ ∀ x, x ∈ c ↔ x ∈ l

/-- 書き出しの長さ(選言肢の数+リテラルの数)。 -/
def cost : List (List (Lit A)) → Nat
  | [] => 0
  | l :: L => (l.length + 1) + cost L

/-- 有限の DNF。 -/
def DNF.Finite (D : DNF A) : Prop := ∃ L, Covers L D

open Classical in
/-- 除去の仕方 `f` を書き出し `L` に適用したもの。 -/
noncomputable def applyWay (D : DNF A) (f : Case A → Option (Case A)) :
    List (List (Lit A)) → List (List (Lit A))
  | [] => []
  | l :: L =>
    if (fun x => x ∈ l : Case A) ∈ D then
      match f (fun x => x ∈ l) with
      | some d => (l.filter fun x => decide (x ∈ d)) :: applyWay D f L
      | none => applyWay D f L
    else applyWay D f L

theorem filter_length_lt {α : Type} (p : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → p x = false → (l.filter p).length < l.length
  | y :: l, x, hx, hp => by
    by_cases hy : p y = true
    · have hne : x ≠ y := fun e => by rw [e] at hp; rw [hp] at hy; cases hy
      have hx' : x ∈ l := (List.mem_cons.mp hx).resolve_left hne
      simpa [List.filter, hy] using filter_length_lt p l x hx' hp
    · have : p y = false := by simpa using hy
      simp only [List.filter, this, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p l)

theorem applyWay_cost_le (D : DNF A) (f) (L : List (List (Lit A))) :
    cost (applyWay D f L) ≤ cost L := by
  classical
  induction L with
  | nil => exact Nat.le_refl _
  | cons l L ih =>
    simp only [applyWay]
    split
    · split
      · simp only [cost]
        have := List.length_filter_le (fun x => decide (x ∈ (‹Case A› : Case A))) l
        omega
      · simp only [cost]; omega
    · simp only [cost]; omega

/-- 実際に何かが除かれていれば、書き出しの長さは真に減る。 -/
theorem applyWay_cost_lt (D : DNF A) (f : Case A → Option (Case A))
    (hf : ∀ c d, f c = some d → d ⊆ c) (L : List (List (Lit A)))
    (h : ∃ l, l ∈ L ∧ (fun x => x ∈ l : Case A) ∈ D ∧
      f (fun x => x ∈ l) ≠ some (fun x => x ∈ l)) :
    cost (applyWay D f L) < cost L := by
  classical
  induction L with
  | nil => obtain ⟨l, hl, _⟩ := h; cases hl
  | cons l L ih =>
    have hle := applyWay_cost_le D f L
    obtain ⟨m, hm, hmD, hmf⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [applyWay, hmD, ite_true]
      split
      · next d hd =>
        have hsub := hf _ _ hd
        have : ∃ x, x ∈ m ∧ ¬ x ∈ d := Classical.byContradiction fun hn => hmf <| by
          rw [hd]; congr 1
          exact Case.ext fun x => ⟨hsub x, fun hx => Classical.byContradiction fun hxd => hn ⟨x, hx, hxd⟩⟩
        obtain ⟨x, hx, hxd⟩ := this
        have := filter_length_lt (fun x => decide (x ∈ d)) m x hx (by simpa using hxd)
        simp only [cost]; omega
      · simp only [cost]; omega
    · have := ih ⟨m, hm', hmD, hmf⟩
      simp only [applyWay]
      split
      · split
        · next d _ =>
          have := List.length_filter_le (fun x => decide (x ∈ d)) l
          simp only [cost]; omega
        · simp only [cost]; omega
      · simp only [cost]; omega

theorem applyWay_covers {P S : DNF A} {f : Case A → Option (Case A)}
    (hf : ∀ c d, f c = some d → d ⊆ c) (hP : ∀ d, d ∈ P ↔ ∃ c, c ∈ S ∧ f c = some d)
    {L : List (List (Lit A))} (hL : Covers L S) : Covers (applyWay S f L) P := by
  classical
  intro d hd
  obtain ⟨c, hc, hcd⟩ := (hP d).mp hd
  obtain ⟨l, hl, hlc⟩ := hL c hc
  have hcl : c = (fun x => x ∈ l : Case A) := Case.ext hlc
  refine ⟨l.filter fun x => decide (x ∈ d), ?_, ?_⟩
  · clear hL
    induction L with
    | nil => cases hl
    | cons m L ih =>
      rcases List.mem_cons.mp hl with rfl | hl'
      · have h1 : (fun x => x ∈ l : Case A) ∈ S := hcl ▸ hc
        have h2 : f (fun x => x ∈ l) = some d := hcl ▸ hcd
        simp only [applyWay, h1, ite_true, h2]
        exact List.mem_cons_self
      · have := ih hl'
        simp only [applyWay]
        split
        · split
          · exact List.mem_cons_of_mem _ this
          · exact this
        · exact this
  · intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨(hlc x).mp (hf c d hcd x hx), hx⟩, fun h => h.2⟩

/-- 真に何かを除けば、書き出しを真に短くできる。 -/
theorem Deletes.cost_lt {P S : DNF A} (h : Deletes P S) {L} (hL : Covers L S) :
    ∃ L', Covers L' P ∧ cost L' < cost L := by
  classical
  obtain ⟨⟨f, hf, hP⟩, hne⟩ := h
  refine ⟨applyWay S f L, applyWay_covers hf hP hL, applyWay_cost_lt S f hf L ?_⟩
  refine Classical.byContradiction fun hn => hne (DNF.ext fun d => ?_)
  have key : ∀ c, c ∈ S → f c = some c := fun c hc => by
    obtain ⟨l, hl, hlc⟩ := hL c hc
    have hcl : c = (fun x => x ∈ l : Case A) := Case.ext hlc
    refine Classical.byContradiction fun hfc => hn ⟨l, hl, hcl ▸ hc, ?_⟩
    rw [← hcl]; exact hfc
  rw [hP d]
  constructor
  · rintro ⟨c, hc, e⟩
    have := (key c hc).symm.trans e
    cases this; exact hc
  · exact fun hd => ⟨d, hd, key d hd⟩

theorem DeletesEq.finite {P S : DNF A} (h : DeletesEq P S) (hS : S.Finite) : P.Finite := by
  obtain ⟨f, hf, hP⟩ := h
  obtain ⟨L, hL⟩ := hS
  exact ⟨_, applyWay_covers hf hP hL⟩

/-- 除去は堂々巡りしない:互いに相手から除いて得られる二つの(有限の)式は同じ式である。 -/
theorem DeletesEq.antisymm {P S : DNF A} (hS : S.Finite) (h₁ : DeletesEq P S)
    (h₂ : DeletesEq S P) : P = S := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨L, hL⟩ := hS
  suffices ∀ n L, Covers L S → cost L ≤ n → False from this _ L hL (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro L hL hn
    obtain ⟨L', _, hlt⟩ := Deletes.cost_lt ⟨h₁, hne⟩ hL
    omega
  | succ n ih =>
    intro L hL hn
    obtain ⟨L', hL', hlt⟩ := Deletes.cost_lt ⟨h₁, hne⟩ hL
    obtain ⟨L'', hL'', hlt'⟩ := Deletes.cost_lt ⟨h₂, fun e => hne e.symm⟩ hL'
    exact ih L'' hL'' (by omega)

/-! ## DNF は `PruningFrame` をなす -/

/-- 有限の DNF 全体。 -/
def Formula (A : Type) : Type := { D : DNF A // D.Finite }

theorem deletes_wf : WellFounded (fun P S : Formula A => Deletes P.1 S.1) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨L, hL⟩ := S.2
  suffices ∀ n (S : Formula A) L, Covers L S.1 → cost L ≤ n →
      Acc (fun P S : Formula A => Deletes P.1 S.1) S from this _ S L hL (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro S L hL hn
    refine ⟨S, fun P hP => ?_⟩
    obtain ⟨_, _, hlt⟩ := hP.cost_lt hL
    omega
  | succ n ih =>
    intro S L hL hn
    refine ⟨S, fun P hP => ?_⟩
    obtain ⟨L', hL', hlt⟩ := hP.cost_lt hL
    exact ih P L' hL' (by omega)

/-- 論文の設定:式は有限の DNF、除去は選言肢・リテラルの除去、同値は Γ同値。
これで §3.4 のメタ定理(`Grue.Pruning`)がすべて DNF について成り立つ。 -/
def dnfFrame (Γ : Ctx A) : PruningFrame where
  F := Formula A
  del P S := Deletes P.1 S.1
  del_trans {_ _ S} h₁ h₂ :=
    ⟨h₁.1.trans h₂.1, fun e => h₂.2 (DeletesEq.antisymm S.2 h₂.1 (e ▸ h₁.1))⟩
  del_wf := deletes_wf
  eqv P S := GEquiv Γ P.1 S.1
  eqv_refl S := GEquiv.refl Γ S.1
  eqv_symm h := h.symm
  eqv_trans h₁ h₂ := h₁.trans h₂

end Grue

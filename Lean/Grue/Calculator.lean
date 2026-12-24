import Grue.Unit
import Grue.Establish
/-!
# 第2部(f) 計算できる投射解析(論文 §3.3)

ここまでの定義は「集合」で書いてあるので、そのままでは計算できない。ここでは有限リストで計算する版を書き、
その要となる部分(それ以上除けない式の列挙・第三剪定期の判定)が、論文どおりの定義と一致することを証明する。

* `forms`:それ以上除けない式をすべて列挙する。正しさは `forms_correct`、単位があるときは `forms_correctU`
* `clashB`:Γ矛盾な細胞対の判定。正しさは `clashB_iff`
* `analyze`:F1–F5 を通した計算(共記・合記・単位・△ の扱いを含む)。正しさは、次の `Procedure.lean` で証明する
-/

namespace Grue
variable {A : Type}

/-! ## 有限個の原子述語と、すべての付値 -/

/-- 扱う原子述語は有限個で、リスト `all` に尽くされている。 -/
class Atoms (A : Type) where
  all : List A
  complete : ∀ a, a ∈ all

def allValsOn [DecidableEq A] : List A → List (Val A)
  | [] => [fun _ => false]
  | a :: as => (allValsOn as).flatMap fun v => [v, fun b => if b = a then true else v b]

theorem allValsOn_complete [DecidableEq A] (v : Val A) : ∀ as : List A,
    ∃ w, w ∈ allValsOn as ∧ ∀ a, (a ∈ as → w a = v a) ∧ (a ∉ as → w a = false)
  | [] => ⟨_, List.mem_singleton.mpr rfl, fun _ => ⟨(nomatch ·), fun _ => rfl⟩⟩
  | a :: as => by
    obtain ⟨w, hw, h⟩ := allValsOn_complete v as
    by_cases hva : v a = true
    · refine ⟨fun b => if b = a then true else w b,
        List.mem_flatMap.mpr ⟨w, hw, by simp⟩, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
      · by_cases e : b = a
        · subst e; simp [hva]
        · simp only [e, ite_false]
          exact (h b).1 ((List.mem_cons.mp hb).resolve_left e)
      · have e : b ≠ a := fun e => hb (e ▸ List.mem_cons_self)
        simp only [e, ite_false]
        exact (h b).2 fun h' => hb (List.mem_cons_of_mem _ h')
    · refine ⟨w, List.mem_flatMap.mpr ⟨w, hw, by simp⟩, fun b => ⟨fun hb => ?_, fun hb => ?_⟩⟩
      · by_cases hbs : b ∈ as
        · exact (h b).1 hbs
        · have e : b = a := (List.mem_cons.mp hb).resolve_right hbs
          subst e
          rw [(h b).2 hbs]; simpa using hva
      · exact (h b).2 fun h' => hb (List.mem_cons_of_mem _ h')

section
variable [DecidableEq A] [Atoms A]

/-- すべての付値。 -/
def vals (A : Type) [DecidableEq A] [Atoms A] : List (Val A) := allValsOn (Atoms.all (A := A))

theorem mem_vals (v : Val A) : v ∈ vals A := by
  obtain ⟨w, hw, h⟩ := allValsOn_complete v (Atoms.all (A := A))
  have : w = v := funext fun a => (h a).1 (Atoms.complete a)
  exact this ▸ hw

def allV (p : Val A → Bool) : Bool := (vals A).all p
def anyV (p : Val A → Bool) : Bool := (vals A).any p

theorem allV_iff {p : Val A → Bool} : allV p = true ↔ ∀ v, p v = true := by
  simp only [allV, List.all_eq_true]
  exact ⟨fun h v => h v (mem_vals v), fun h v _ => h v⟩

theorem anyV_iff {p : Val A → Bool} : anyV p = true ↔ ∃ v, p v = true := by
  simp only [anyV, List.any_eq_true]
  exact ⟨fun ⟨v, _, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨v, mem_vals v, h⟩⟩

/-! ## リストで書いた式 -/

/-- リストで書いた場合・DNF。 -/
abbrev CaseL (A : Type) := List (Lit A)
abbrev DNFL (A : Type) := List (CaseL A)

/-- リストを、集合としての場合・DNF に戻す。並びや重複はここで忘れられる。 -/
def toCase (l : CaseL A) : Case A := fun x => x ∈ l
def toDNF (L : DNFL A) : DNF A := fun c => ∃ l, l ∈ L ∧ c = toCase l

/-- 計算用のコンテクスト。 -/
abbrev CtxB (A : Type) := Val A → Bool
def CtxB.toCtx (Γ : CtxB A) : Ctx A := fun v => Γ v = true

def Lit.eval (v : Val A) : Lit A → Bool
  | .pos a => v a
  | .neg a => !v a

def evalC (v : Val A) (l : CaseL A) : Bool := l.all (Lit.eval v)
def evalD (v : Val A) (L : DNFL A) : Bool := L.any (evalC v)

omit [DecidableEq A] [Atoms A] in
theorem Lit.eval_iff {v : Val A} {l : Lit A} : l.eval v = true ↔ l.holds v := by
  cases l <;> simp [Lit.eval, Lit.holds]

omit [DecidableEq A] [Atoms A] in
theorem evalC_iff {v : Val A} {l : CaseL A} : evalC v l = true ↔ (toCase l).holds v := by
  simp only [evalC, List.all_eq_true, Lit.eval_iff]; exact Iff.rfl

omit [DecidableEq A] [Atoms A] in
theorem evalD_iff {v : Val A} {L : DNFL A} : evalD v L = true ↔ (toDNF L).holds v := by
  simp only [evalD, List.any_eq_true, evalC_iff]
  exact ⟨fun ⟨l, hl, h⟩ => ⟨_, ⟨l, hl, rfl⟩, h⟩, fun ⟨_, ⟨l, hl, e⟩, h⟩ => ⟨l, hl, e ▸ h⟩⟩

omit [DecidableEq A] [Atoms A] in
theorem toDNF_finite (L : DNFL A) : (toDNF L).Finite :=
  ⟨L, fun _ ⟨l, hl, e⟩ => ⟨l, hl, fun _ => by rw [e]; exact Iff.rfl⟩⟩

/-- リストで書いた式を、論文の意味での式(有限の DNF)とみなす。 -/
def toFormula (L : DNFL A) : Formula A := ⟨toDNF L, toDNF_finite L⟩

def sameCase (a b : CaseL A) : Bool := a.all (fun x => decide (x ∈ b)) && b.all (fun x => decide (x ∈ a))
def sameDNF (P Q : DNFL A) : Bool :=
  P.all (fun c => Q.any (sameCase c)) && Q.all (fun c => P.any (sameCase c))

omit [Atoms A] in
theorem sameCase_iff {a b : CaseL A} : sameCase a b = true ↔ toCase a = toCase b := by
  simp only [sameCase, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · exact fun ⟨h₁, h₂⟩ => Case.ext fun x => ⟨h₁ x, h₂ x⟩
  · intro h
    have : ∀ x, x ∈ a ↔ x ∈ b := fun x => iff_of_eq (congrFun h x)
    exact ⟨fun x hx => (this x).mp hx, fun x hx => (this x).mpr hx⟩

omit [Atoms A] in
theorem sameDNF_iff {P Q : DNFL A} : sameDNF P Q = true ↔ toDNF P = toDNF Q := by
  simp only [sameDNF, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, sameCase_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine DNF.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨l, hl, rfl⟩; exact h₁ l hl
    · rintro ⟨l, hl, rfl⟩; exact h₂ l hl
  · intro h
    constructor
    · intro l hl
      have : toCase l ∈ toDNF Q := by rw [← h]; exact ⟨l, hl, rfl⟩
      exact this
    · intro l hl
      have : toCase l ∈ toDNF P := by rw [h]; exact ⟨l, hl, rfl⟩
      exact this

/-! ## それ以上除けない式の列挙 -/

def entailsB (Γ : CtxB A) (s : CaseL A) (L : DNFL A) : Bool :=
  allV fun v => !(Γ v && evalC v s) || evalD v L

def equivB (Γ : CtxB A) (P L : DNFL A) : Bool :=
  allV fun v => !(Γ v) || (evalD v P == evalD v L)

theorem equivB_iff {Γ : CtxB A} {P L : DNFL A} :
    equivB Γ P L = true ↔ GEquiv Γ.toCtx (toDNF P) (toDNF L) := by
  simp only [equivB, allV_iff, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · intro h v hv
    rw [← evalD_iff, ← evalD_iff]
    rcases h v with h | h
    · rw [CtxB.toCtx, h] at hv; cases hv
    · rw [h]
  · intro h v
    by_cases hv : Γ v = true
    · refine .inr (Bool.eq_iff_iff.mpr ?_)
      rw [evalD_iff, evalD_iff]; exact h v hv
    · exact .inl (by simpa using hv)

def dropL (c : CaseL A) (l : Lit A) : CaseL A := c.filter fun x => decide (x ≠ l)

omit [Atoms A] in
theorem toCase_dropL (c : CaseL A) (l : Lit A) : toCase (dropL c l) = (toCase c).drop l :=
  Case.ext fun x => by
    show x ∈ dropL c l ↔ x ∈ c ∧ x ≠ l
    simp [dropL]

/-- 余分がないことの判定。`u` は「分割できない単位」の印。 -/
def irredB (Γ : CtxB A) (u : CaseL A → Bool) (P : DNFL A) : Bool :=
  P.all fun c =>
    (anyV fun v => Γ v && evalC v c && P.all fun c' => !evalC v c' || sameCase c' c) &&
    (u c || c.all fun l => anyV fun v => Γ v && evalC v (dropL c l) && !evalD v P)

/-- 計算用の印 `u` が、集合としての印 `U` を正しく表している。 -/
def Marks (u : CaseL A → Bool) (U : Mark A) : Prop := ∀ l, u l = true ↔ U (toCase l)

/-- 単位がないときの印。 -/
def noUnit : CaseL A → Bool := fun _ => false

omit [DecidableEq A] [Atoms A] in
theorem noUnit_marks : Marks (noUnit (A := A)) noUnits := fun _ => ⟨(nomatch ·), False.elim⟩

theorem irredB_iff {Γ : CtxB A} {u : CaseL A → Bool} {U : Mark A} (hu : Marks u U) {P : DNFL A} :
    irredB Γ u P = true ↔ IrredundantU Γ.toCtx U (toDNF P) := by
  simp only [irredB, List.all_eq_true, Bool.and_eq_true, anyV_iff, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    constructor
    · rintro c ⟨l, hl, rfl⟩
      obtain ⟨⟨v, ⟨hv, hc⟩, hpriv⟩, _⟩ := h l hl
      refine ⟨v, hv, evalC_iff.mp hc, ?_⟩
      rintro c' ⟨l', hl', rfl⟩ hc'
      rcases hpriv l' hl' with h' | h'
      · rw [evalC_iff.mpr hc'] at h'; cases h'
      · exact sameCase_iff.mp h'
    · rintro c ⟨l, hl, rfl⟩ hU x hx
      obtain ⟨v, ⟨hv, hc⟩, hD⟩ := (h l hl).2.resolve_left (fun h => hU ((hu l).mp h)) x hx
      refine ⟨v, hv, ?_, fun hD' => ?_⟩
      · rw [← toCase_dropL]; exact evalC_iff.mp hc
      · rw [evalD_iff.mpr hD'] at hD; cases hD
  · intro h l hl
    constructor
    · obtain ⟨v, hv, hc, hpriv⟩ := h.case (toCase l) ⟨l, hl, rfl⟩
      refine ⟨v, ⟨hv, evalC_iff.mpr hc⟩, fun l' hl' => ?_⟩
      by_cases h' : evalC v l' = true
      · exact .inr (sameCase_iff.mpr (hpriv _ ⟨l', hl', rfl⟩ (evalC_iff.mp h')))
      · exact .inl (by simpa using h')
    · by_cases hU : u l = true
      · exact .inl hU
      · refine .inr fun x hx => ?_
        obtain ⟨v, hv, hc, hD⟩ := h.lit (toCase l) ⟨l, hl, rfl⟩ (fun h => hU ((hu l).mpr h)) x hx
        refine ⟨v, ⟨hv, ?_⟩, ?_⟩
        · rw [evalC_iff, toCase_dropL]; exact hc
        · refine Bool.eq_false_iff.mpr fun h' => hD (evalD_iff.mp h')

/-- 各選言肢の候補(除く、または候補のどれかに替える)から、組み合わせをすべて作る。 -/
def pick {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | os :: rest => pick rest ++ os.flatMap fun s => (pick rest).map (s :: ·)

/-- 選言肢 c から得られる候補:c の部分で、与式全体を含意するもの。単位は分割しない。 -/
def cands (Γ : CtxB A) (u : CaseL A → Bool) (L : DNFL A) (c : CaseL A) : List (CaseL A) :=
  if u c then [c] else (subs c).filter fun s => entailsB Γ s L

/-- 与式 L の「それ以上除けない式」の列挙。 -/
def forms (Γ : CtxB A) (u : CaseL A → Bool) (L : DNFL A) : List (DNFL A) :=
  (pick (L.map (cands Γ u L))).filter fun P => equivB Γ P L && irredB Γ u P

omit [DecidableEq A] [Atoms A] in
theorem mem_of_mem_subs : ∀ {l s : CaseL A}, s ∈ subs l → ∀ x, x ∈ s → x ∈ l
  | [], s, hs, x, hx => by simp [subs] at hs; subst hs; cases hx
  | a :: l, s, hs, x, hx => by
    simp only [subs, List.mem_append, List.mem_map] at hs
    rcases hs with hs | ⟨s', hs', rfl⟩
    · exact List.mem_cons_of_mem _ (mem_of_mem_subs hs x hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_subs hs' x hx)

omit [DecidableEq A] [Atoms A] in
open Classical in
/-- 場合 l の部分は、かならず `subs l` に現れる。 -/
theorem exists_sub_of_subset {l : CaseL A} {d : Case A} (h : d ⊆ toCase l) :
    ∃ s, s ∈ subs l ∧ toCase s = d :=
  ⟨l.filter fun x => decide (x ∈ d), filter_mem_subs _ _, Case.ext fun x => by
    show x ∈ l.filter _ ↔ _
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨h x hx, hx⟩⟩⟩

omit [DecidableEq A] [Atoms A] in
/-- `pick` は、選言肢ごとの候補 `os` から作れる除き方をすべて尽くす。 -/
theorem pick_complete {os : CaseL A → List (CaseL A)} {f : Case A → Option (Case A)} :
    ∀ K : DNFL A,
      (∀ l, l ∈ K → ∀ d, f (toCase l) = some d → ∃ s, s ∈ os l ∧ toCase s = d) →
      ∃ P, P ∈ pick (K.map os) ∧ ∀ d, d ∈ toDNF P ↔ ∃ l, l ∈ K ∧ f (toCase l) = some d
  | [], _ => ⟨[], List.mem_singleton.mpr rfl,
      fun d => ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨_, h, _⟩ => (nomatch h)⟩⟩
  | l :: K, h => by
    obtain ⟨P, hP, hPd⟩ := pick_complete K fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    cases hfl : f (toCase l) with
    | none =>
      refine ⟨P, List.mem_append.mpr (.inl hP), fun d => ?_⟩
      rw [hPd d]
      constructor
      · rintro ⟨l', hl', e⟩; exact ⟨l', List.mem_cons_of_mem _ hl', e⟩
      · rintro ⟨l', hl', e⟩
        rcases List.mem_cons.mp hl' with rfl | hl'
        · rw [hfl] at e; cases e
        · exact ⟨l', hl', e⟩
    | some d₀ =>
      obtain ⟨s, hs, rfl⟩ := h l List.mem_cons_self d₀ hfl
      refine ⟨s :: P, List.mem_append.mpr (.inr (List.mem_flatMap.mpr
        ⟨s, hs, List.mem_map.mpr ⟨P, hP, rfl⟩⟩)), fun d => ⟨?_, ?_⟩⟩
      · rintro ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hl' with rfl | hl'
        · exact ⟨l, List.mem_cons_self, hfl⟩
        · obtain ⟨l'', h', e⟩ := (hPd _).mp ⟨l', hl', rfl⟩
          exact ⟨l'', List.mem_cons_of_mem _ h', e⟩
      · rintro ⟨l', hl', e⟩
        rcases List.mem_cons.mp hl' with rfl | hl'
        · rw [hfl] at e; cases e
          exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨l'', h', e'⟩ := (hPd _).mpr ⟨l', hl', e⟩
          exact ⟨l'', List.mem_cons_of_mem _ h', e'⟩

/-- リスト L に(集合として)同じ場合が二度現れない。 -/
def NodupCases (L : DNFL A) : Prop := L.Pairwise fun a b => toCase a ≠ toCase b

omit [DecidableEq A] [Atoms A] in
open Classical in
/-- `pick` で作ったものは、どれも(単位を守って)「除いて得られる式」である。 -/
theorem pick_soundU {U : Mark A} {os : CaseL A → List (CaseL A)}
    (hos : ∀ l s, s ∈ os l → toCase s ⊆ toCase l ∧ (U (toCase l) → toCase s = toCase l)) :
    ∀ K : DNFL A, NodupCases K → ∀ P, P ∈ pick (K.map os) → DeletesEqU U (toDNF P) (toDNF K)
  | [], _, P, hP => by
    cases List.mem_singleton.mp hP
    exact ⟨fun _ => none, fun _ _ h => (nomatch h),
      fun d => ⟨fun ⟨_, h, _⟩ => (nomatch h), fun ⟨_, _, h⟩ => (nomatch h)⟩⟩
  | l :: K, hK, P, hP => by
    obtain ⟨hl, hK'⟩ := List.pairwise_cons.mp hK
    have hne : ∀ c, c ∈ toDNF K → c ≠ toCase l := by
      rintro _ ⟨l', hl', rfl⟩ e; exact hl l' hl' e.symm
    rcases List.mem_append.mp hP with hP | hP
    · obtain ⟨f, hf, hPd⟩ := pick_soundU hos K hK' P hP
      refine ⟨fun c => if c = toCase l then none else f c, ?_, fun d => ?_⟩
      · intro c d h; dsimp only at h; split at h
        · cases h
        · exact hf c d h
      · rw [hPd d]
        constructor
        · rintro ⟨c, hc, e⟩
          obtain ⟨l', hl', rfl⟩ := id hc
          exact ⟨_, ⟨l', List.mem_cons_of_mem _ hl', rfl⟩, by simp [hne _ hc, e]⟩
        · rintro ⟨c, ⟨l', hl', rfl⟩, e⟩
          dsimp only at e
          split at e
          · cases e
          · next h =>
            rcases List.mem_cons.mp hl' with rfl | hl'
            · exact absurd rfl h
            · exact ⟨_, ⟨l', hl', rfl⟩, e⟩
    · obtain ⟨s, hs, hP⟩ := List.mem_flatMap.mp hP
      obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
      obtain ⟨f, hf, hPd⟩ := pick_soundU hos K hK' P' hP'
      refine ⟨fun c => if c = toCase l then some (toCase s) else f c, ?_, fun d => ⟨?_, ?_⟩⟩
      · intro c d h; dsimp only at h; split at h
        · next e => cases h; subst e; exact hos l s hs
        · exact hf c d h
      · rintro ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hl' with rfl | hl'
        · exact ⟨_, ⟨l, List.mem_cons_self, rfl⟩, by simp⟩
        · obtain ⟨c, hc, e⟩ := (hPd _).mp ⟨l', hl', rfl⟩
          obtain ⟨l'', hl'', rfl⟩ := id hc
          exact ⟨_, ⟨l'', List.mem_cons_of_mem _ hl'', rfl⟩, by simp [hne _ hc, e]⟩
      · rintro ⟨c, ⟨l', hl', rfl⟩, e⟩
        dsimp only at e
        split at e
        · cases e; exact ⟨s, List.mem_cons_self, rfl⟩
        · next h =>
          rcases List.mem_cons.mp hl' with rfl | hl'
          · exact absurd rfl h
          · obtain ⟨l'', h', e'⟩ := (hPd d).mpr ⟨_, ⟨l', hl', rfl⟩, e⟩
            exact ⟨l'', List.mem_cons_of_mem _ h', e'⟩

omit [DecidableEq A] [Atoms A] in
theorem pick_sound {os : CaseL A → List (CaseL A)} (hos : ∀ l s, s ∈ os l → toCase s ⊆ toCase l)
    (K : DNFL A) (hK : NodupCases K) (P) (hP : P ∈ pick (K.map os)) : DeletesEq (toDNF P) (toDNF K) :=
  (pick_soundU (U := noUnits) (fun l s hs => ⟨hos l s hs, False.elim⟩) K hK P hP).plain

/-- 論文の意味での「それ以上除けない式」は、かならず列挙に現れる(単位があってもよい)。 -/
theorem forms_completeU {Γ : CtxB A} {u : CaseL A → Bool} {U : Mark A} (hu : Marks u U) {L : DNFL A}
    {N : Formula A} (hN : TermU Γ.toCtx U (toFormula L) N) : ∃ P, P ∈ forms Γ u L ∧ toFormula P = N := by
  have hd : DeletesEqU U N.1 (toDNF L) := by
    rcases hN.below with e | hlt
    · rw [e]
      exact ⟨some, fun _ _ h => by cases h; exact ⟨fun _ h => h, fun _ => rfl⟩,
        fun d => ⟨fun h => ⟨d, h, rfl⟩, fun ⟨_, h, e⟩ => by cases e; exact h⟩⟩
    · exact hlt.1
  obtain ⟨f, hf, hM⟩ := hd
  obtain ⟨P, hP, hPd⟩ := pick_complete (os := cands Γ u L) (f := f) L fun l hl d hd => by
    by_cases hul : u l = true
    · exact ⟨l, by simp [cands, hul], ((hf _ _ hd).2 ((hu l).mp hul)).symm⟩
    · obtain ⟨s, hs, rfl⟩ := exists_sub_of_subset (hf _ _ hd).1
      refine ⟨s, ?_, rfl⟩
      simp only [cands, hul, Bool.false_eq_true, ite_false, List.mem_filter]
      refine ⟨hs, ?_⟩
      simp only [entailsB, allV_iff, Bool.or_eq_true, Bool.not_eq_true']
      intro v
      by_cases h : (Γ v && evalC v s) = true
      · rw [Bool.and_eq_true] at h
        exact .inr (evalD_iff.mpr ((hN.eqv v h.1).mp
          ⟨_, (hM _).mpr ⟨_, ⟨l, hl, rfl⟩, hd⟩, evalC_iff.mp h.2⟩))
      · exact .inl (by simpa using h)
  have hPM : toDNF P = N.1 := DNF.ext fun d => by
    rw [hPd d, hM d]
    exact ⟨fun ⟨l, hl, e⟩ => ⟨_, ⟨l, hl, rfl⟩, e⟩, fun ⟨_, ⟨l, hl, h⟩, e⟩ => ⟨l, hl, h ▸ e⟩⟩
  refine ⟨P, List.mem_filter.mpr ⟨hP, ?_⟩, Subtype.ext hPM⟩
  rw [Bool.and_eq_true, equivB_iff, irredB_iff hu, hPM]
  exact ⟨hN.eqv, hN.irredundant⟩

/-- **列挙の正しさ(単位があるとき)**。計算で得た一覧は、単位を守って剪定するときの
「それ以上除けない式」の全体と、過不足なく一致する。 -/
theorem forms_correctU {Γ : CtxB A} {u : CaseL A → Bool} {U : Mark A} (hu : Marks u U) {L : DNFL A}
    (hL : NodupCases L) (N : Formula A) :
    TermU Γ.toCtx U (toFormula L) N ↔ ∃ P, P ∈ forms Γ u L ∧ toFormula P = N := by
  refine ⟨forms_completeU hu, ?_⟩
  rintro ⟨P, hP, rfl⟩
  obtain ⟨hpick, hB⟩ := List.mem_filter.mp hP
  rw [Bool.and_eq_true, equivB_iff, irredB_iff hu] at hB
  have hdel : DeletesEqU U (toDNF P) (toDNF L) := pick_soundU (fun l s hs => by
    simp only [cands] at hs
    split at hs
    · cases List.mem_singleton.mp hs; exact ⟨fun _ h => h, fun _ => rfl⟩
    · next h =>
      exact ⟨mem_of_mem_subs (List.mem_filter.mp hs).1, fun hU => absurd ((hu l).mpr hU) h⟩) L hL P hpick
  refine ⟨?_, hB.1, fun N hN he => hN.2 (hB.2.eq_of_equiv hN.1 (he.trans hB.1.symm))⟩
  by_cases e : toDNF P = toDNF L
  · exact .inl (Subtype.ext e)
  · exact .inr ⟨hdel, e⟩

/-- **列挙の正しさ**。計算で得た一覧は、論文の意味での「それ以上除けない式」の全体と過不足なく一致する。 -/
theorem forms_correct {Γ : CtxB A} {L : DNFL A} (hL : NodupCases L) (N : Formula A) :
    PruningFrame.DeletionMinimal (𝔽 := dnfFrame Γ.toCtx) (toFormula L) N ↔
      ∃ P, P ∈ forms Γ noUnit L ∧ toFormula P = N :=
  termU_noUnits.symm.trans (forms_correctU noUnit_marks hL N)

/-- 与式 D の実式は M である(共記がない場合):それ以上除けない式は M ただ一つである。 -/
def IsCore (Γ : Ctx A) (D M : Formula A) : Prop :=
  ∀ N, PruningFrame.DeletionMinimal (𝔽 := dnfFrame Γ) D N ↔ N = M

omit [DecidableEq A] [Atoms A] in
/-- 実式が M なら、どの順で剪定しても、止まった式は M である(§3.4 の一意性)。 -/
theorem IsCore.halts_at {Γ : Ctx A} {D M H : Formula A} (h : IsCore Γ D M)
    (hp : PruningFrame.Prunes (𝔽 := dnfFrame Γ) D H)
    (hh : PruningFrame.Halted (𝔽 := dnfFrame Γ) H) : H = M := by
  refine PruningFrame.halted_eq_minimal (𝔽 := dnfFrame Γ) ?_ hp hh ((h M).mpr rfl)
  rintro ⟨M₁, M₂, h₁, h₂, hne⟩
  exact hne (((h M₁).mp h₁).trans ((h M₂).mp h₂).symm)

/-- 列挙されたものがすべて(集合として)M と同じかどうか。 -/
def coreB (Γ : CtxB A) (L M : DNFL A) : Bool := (forms Γ noUnit L).all fun P => sameDNF P M

/-- **計算から定理へ**。計算で確かめれば、論文の意味での実式が決まる。 -/
theorem isCore_of_coreB {Γ : CtxB A} {L M : DNFL A} (h : coreB Γ L M = true) :
    IsCore Γ.toCtx (toFormula L) (toFormula M) := by
  simp only [coreB, List.all_eq_true, sameDNF_iff] at h
  have key : ∀ N, PruningFrame.DeletionMinimal (𝔽 := dnfFrame Γ.toCtx) (toFormula L) N →
      N = toFormula M := fun N hN => by
    obtain ⟨P, hP, rfl⟩ := forms_completeU noUnit_marks (termU_noUnits.mpr hN)
    exact Subtype.ext (h P hP)
  intro N
  constructor
  · exact key N
  · rintro rfl
    obtain ⟨N, hN⟩ := PruningFrame.exists_minimal (𝔽 := dnfFrame Γ.toCtx) (toFormula L)
    exact key N hN ▸ hN

/-! ## Γ矛盾の判定 -/

/-- 計算用の Σ⁺ の行。 -/
inductive RowB (A : Type) where
  | est (X : Val A → Bool)
  | notEst (X : Val A → Bool)

def RowB.toRow : RowB A → Row A
  | .est X => .est fun v => X v = true
  | .notEst X => .notEst fun v => X v = true

def remainingB (𝒜 : CtxB A) (Sig : List (RowB A)) (c : CaseL A) (v : Val A) : Bool :=
  𝒜 v && evalC v c && Sig.all fun | .est X => X v | .notEst _ => true

/-- 細胞対 c は Γ矛盾か。 -/
def clashB (𝒜 : CtxB A) (Sig : List (RowB A)) (c : CaseL A) : Bool :=
  !(anyV (remainingB 𝒜 Sig c)) ||
    Sig.any fun | .est _ => false | .notEst X => allV fun v => !remainingB 𝒜 Sig c v || X v

omit [DecidableEq A] [Atoms A] in
theorem remainingB_iff {𝒜 : CtxB A} {Sig : List (RowB A)} {c : CaseL A} {v : Val A} :
    remainingB 𝒜 Sig c v = true ↔ Remaining 𝒜.toCtx (Sig.map RowB.toRow) (toCase c) v := by
  simp only [remainingB, Bool.and_eq_true, evalC_iff, List.all_eq_true, Remaining, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h X hX
    obtain ⟨r, hr, e⟩ := List.mem_map.mp hX
    cases r with
    | est Y => simp only [RowB.toRow, Row.est.injEq] at e; subst e; exact h _ hr
    | notEst Y => simp [RowB.toRow] at e
  · intro h r hr
    cases r with
    | est Y => exact h _ (List.mem_map.mpr ⟨_, hr, rfl⟩)
    | notEst Y => rfl

/-- **判定の正しさ**:計算による判定は、論文の意味での Γ矛盾と一致する。 -/
theorem clashB_iff {𝒜 : CtxB A} {Sig : List (RowB A)} {c : CaseL A} :
    clashB 𝒜 Sig c = true ↔ Clash 𝒜.toCtx (Sig.map RowB.toRow) (toCase c) := by
  rw [clash_iff]
  simp only [clashB, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true]
  refine or_congr ?_ ?_
  · rw [Bool.eq_false_iff, Ne, anyV_iff]
    simp only [remainingB_iff]
  · constructor
    · rintro ⟨r, hr, h⟩
      cases r with
      | est X => cases h
      | notEst X =>
        refine ⟨_, List.mem_map.mpr ⟨_, hr, rfl⟩, fun v hv => ?_⟩
        rcases Bool.or_eq_true _ _ ▸ allV_iff.mp h v with h | h
        · rw [remainingB_iff.mpr hv] at h; cases h
        · exact h
    · rintro ⟨X, hX, h⟩
      obtain ⟨r, hr, e⟩ := List.mem_map.mp hX
      cases r with
      | est Y => simp [RowB.toRow] at e
      | notEst Y =>
        simp only [RowB.toRow, Row.notEst.injEq] at e
        subst e
        refine ⟨_, hr, allV_iff.mpr fun v => ?_⟩
        by_cases hv : remainingB 𝒜 Sig c v = true
        · rw [h v (remainingB_iff.mp hv), Bool.or_true]
        · rw [Bool.not_eq_true] at hv; rw [hv]; rfl

/-! ## F1–F5 -/

/-- 剪定の途中で扱う場合。
* `lits`:内容
* `names`:その場合の名前(二つ以上なら △ で結ばれる)
* `unit`:単位(以後の全体の剪定で分割しない)かどうか -/
structure Cell (A : Type) where
  lits : CaseL A
  names : List (CaseL A)
  unit : Bool := false
  deriving DecidableEq, Repr

def Cell.plain (l : CaseL A) : Cell A := { lits := l, names := [l] }

/-- Γ矛盾な場合。 -/
def voidB (Γ : CtxB A) (l : CaseL A) : Bool := allV fun v => !(Γ v && evalC v l)
/-- Γ必然な式。 -/
def idleB (Γ : CtxB A) (L : DNFL A) : Bool := allV fun v => !Γ v || evalD v L

/-- 場合 l を単独で剪定したときの名前(その場合の「それ以上除けない式」)。 -/
def namesOf (Γ : CtxB A) (l : CaseL A) : List (CaseL A) := (forms Γ noUnit [l]).filterMap List.head?

/-- 場合 l を単独で剪定した結果:名前をすべて合わせたもの。`unit` は単位の印。 -/
def trimCell (Γ : CtxB A) (l : CaseL A) (unit : Bool) : Cell A :=
  let ns := namesOf Γ l
  { lits := l.filter fun x => ns.any fun n => decide (x ∈ n), names := ns, unit := unit }

/-- 選言肢を一つ、単独の与式として剪定する。Γ必然・Γ矛盾なら ∅(`none`)。 -/
def caseStage (Γ : CtxB A) (c : Cell A) : Option (Cell A) :=
  if voidB Γ c.lits || idleB Γ [c.lits] then none else some (trimCell Γ c.lits c.unit)

def dedupBy {α : Type} (same : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => a :: (dedupBy same l).filter fun b => !same a b

/-- 同じ場合を一つにまとめる(§3.1.1「並び・括弧・重複は問わない」)。まとめたもののどれかが単位なら、単位とする。
「以後の全体の剪定でも、単位はそのように扱う」(§3.3.4)からである。 -/
def mergeCells (cs : List (Cell A)) : List (Cell A) :=
  (dedupBy (fun a b => sameCase a.lits b.lits) cs).map fun c =>
    { c with unit := cs.any fun d => d.unit && sameCase d.lits c.lits }

/-- 剪定後の場合 s に、もとの選言肢の情報(名前と単位の印)を引き継ぐ。 -/
def relabel (cs : List (Cell A)) (s : CaseL A) : Cell A :=
  (cs.find? fun c => sameCase c.lits s).getD (Cell.plain s)

/-- §3.3.4 合記。`fs` が共記項。 -/
def overlayL (Γ : CtxB A) (cs : List (Cell A)) (fs : List (DNFL A)) : List (Cell A) :=
  let S := dedupBy (fun a b => sameCase a.lits b.lits) (fs.flatMap fun P => P.map (relabel cs))
  let Ds := ((vals A).filter fun v => Γ v && evalD v (cs.map (·.lits))).map
    fun v => S.filter fun c => evalC v c.lits
  let mins := dedupBy (fun a b => decide (a = b)) <|
    Ds.filter fun D => Ds.all fun D' => !(D'.all fun c => decide (c ∈ D)) || D.all fun c => decide (c ∈ D')
  mins.map fun D =>
    let g := dedupBy (fun a b => decide (a = b)) (D.flatMap (·.lits))
    trimCell Γ g (D.any fun c => c.unit || !equivB Γ [c.lits] [g])

/-- 選言肢の論理和を与式として剪定する。共記があれば合記に進む。Γ必然なら ∅。 -/
def wholeStage (Γ : CtxB A) (cs : List (Cell A)) : Option (List (Cell A)) :=
  let cs := (mergeCells cs).filter fun c => !voidB Γ c.lits
  let L := cs.map (·.lits)
  if cs.isEmpty || idleB Γ L then none
  else
    let u : CaseL A → Bool := fun l => cs.any fun c => c.unit && sameCase c.lits l
    match dedupBy sameDNF (forms Γ u L) with
    | [P] => some (P.map (relabel cs))
    | fs => some (overlayL Γ cs fs)

/-- F2・F3 に共通の手順:まず選言肢ごと、次に全体。 -/
def twoStage (Γ : CtxB A) (cs : List (Cell A)) : Option (List (Cell A)) :=
  wholeStage Γ (cs.filterMap (caseStage Γ))

/-- 枝:前件セルと、その後件セルたち。 -/
structure Branch (A : Type) where
  ante : Cell A
  cons : List (Cell A)
  deriving DecidableEq, Repr

/-- F1–F5。結果は剪定樹の枝のリスト。空リストは「投射されない」。 -/
def analyzeCells (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) : List (Branch A) :=
  match twoStage 𝒜 (φ.map .plain), twoStage 𝒜 (ψ.map .plain) with            -- F2
  | some as, some bs =>
    (as.filterMap fun a =>
      (twoStage (fun v => 𝒜 v && evalC v a.lits) bs).map fun cs => (⟨a, cs⟩ : Branch A))  -- F3
    |>.map (fun b => { b with cons := b.cons.filter fun c => !clashB 𝒜 Sig (b.ante.lits ++ c.lits) })  -- F4
    |>.filter fun b => !b.cons.isEmpty                                          -- F5
  | _, _ => []

/-- 剪定樹を、名前だけのリストとして読みやすく取り出す。
各枝は(前件セルの名前, 後件セルの名前のリスト)。 -/
def analyze (𝒜 : CtxB A) (Sig : List (RowB A)) (φ ψ : DNFL A) :
    List (List (CaseL A) × List (List (CaseL A))) :=
  (analyzeCells 𝒜 Sig φ ψ).map fun b => (b.ante.names, b.cons.map (·.names))

end
end Grue

/-!
# 第2部(a) 虚スキーマと剪定の一般論(論文 §3.1.1, §3.1.2, §3.4)

論文 §3.4 のメタ定理(停止性・健全性・完全性・一意性)を証明する。
証明に必要なのは、DNF の具体的な形ではなく、次の三つだけである。

* 「除いて得られる」が推移的であること
* 無限には除き続けられないこと
* 「Γ同値」が同値関係であること

これを `PruningFrame` としてまとめ、その上で一般に証明する。DNF への具体化は `Grue.DNF` で行う。
-/

namespace Grue

/-- 剪定の理論が「式」について必要とすることのすべて。 -/
structure PruningFrame where
  /-- 式 -/
  F : Type
  /-- `del P S`:P は S から選言肢かリテラルを(一つ以上)除いて得られる -/
  del : F → F → Prop
  del_trans : ∀ {P Q S}, del P Q → del Q S → del P S
  /-- 無限には除き続けられない -/
  del_wf : WellFounded del
  /-- `eqv P S`:P と S は Γ同値である -/
  eqv : F → F → Prop
  eqv_refl : ∀ S, eqv S S
  eqv_symm : ∀ {P S}, eqv P S → eqv S P
  eqv_trans : ∀ {P Q S}, eqv P Q → eqv Q S → eqv P S

namespace PruningFrame
variable {𝔽 : PruningFrame}

/-! ## 定義(§3.1.1, §3.1.2) -/

/-- 「与式か、与式から除いて得られる式」。 -/
def Below (P S : 𝔽.F) : Prop := P = S ∨ 𝔽.del P S

/-- §3.4「それ以上除けない式」:与式か、与式から除いて得られる式であって、与式と Γ同値であり、
それ以上の何を除いても Γ同値でなくなるもの。 -/
structure DeletionMinimal (S M : 𝔽.F) : Prop where
  below : Below M S
  eqv : 𝔽.eqv M S
  least : ∀ N, 𝔽.del N M → ¬ 𝔽.eqv N S

/-- §3.1.1 共記:それ以上除けない式が複数ある。そのそれぞれを共記項と呼ぶ。 -/
def CoDescribed (S : 𝔽.F) : Prop :=
  ∃ M₁ M₂, DeletionMinimal S M₁ ∧ DeletionMinimal S M₂ ∧ M₁ ≠ M₂

/-- §3.1.1 虚スキーマの三条件。`S` が 𝕊[ℙ/X]、`P` が ℙ。 -/
structure HollowSchema (S P : 𝔽.F) : Prop where
  /-- (I) Γ⊢ℙ↔𝕊[ℙ/X] -/
  I : 𝔽.eqv P S
  /-- (II) ℙ は 𝕊[ℙ/X] から選言肢もしくはリテラルを除いた式である -/
  II : 𝔽.del P S
  /-- (III) 𝕊[ℙ/X] が共記を持つならば、その共記項は、いずれも ℙ から除いて得られる -/
  III : CoDescribed S → ∀ M, DeletionMinimal S M → 𝔽.del M P

/-- §3.1.2 剪定の反復 `𝕊[ℙ/X] ⟹ ℙ`。 -/
inductive Prunes : 𝔽.F → 𝔽.F → Prop
  | refl (S) : Prunes S S
  | step {S P H} : HollowSchema S P → Prunes P H → Prunes S H

/-- 剪定が止まった式:もう虚スキーマが現れていない。 -/
def Halted (S : 𝔽.F) : Prop := ∀ P, ¬ HollowSchema S P

/-! ## 補題 -/

theorem Below.trans {P Q S : 𝔽.F} (h₁ : Below P Q) (h₂ : Below Q S) : Below P S := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact .inr h₁
    · exact .inr (𝔽.del_trans h₁ h₂)

theorem del_of_del_of_below {P Q S : 𝔽.F} (h₁ : 𝔽.del P Q) (h₂ : Below Q S) : 𝔽.del P S := by
  rcases h₂ with rfl | h₂
  · exact h₁
  · exact 𝔽.del_trans h₁ h₂

/-- どの式にも、それ以上除けない式が少なくとも一つある。 -/
theorem exists_minimal (S : 𝔽.F) : ∃ M, DeletionMinimal S M := by
  induction S using 𝔽.del_wf.induction with
  | _ S ih =>
    by_cases h : ∃ N, 𝔽.del N S ∧ 𝔽.eqv N S
    · obtain ⟨N, hd, he⟩ := h
      obtain ⟨M, hM⟩ := ih N hd
      exact ⟨M, hM.below.trans (.inr hd), 𝔽.eqv_trans hM.eqv he,
        fun K hK hKS => hM.least K hK (𝔽.eqv_trans hKS (𝔽.eqv_symm he))⟩
    · exact ⟨S, .inl rfl, 𝔽.eqv_refl S, fun N hN he => h ⟨N, hN, he⟩⟩

/-- §3.4「ℙのそれ以上除けない式は𝕊[ℙ/X]のそれでもある」。使うのは (I) と (II) だけ。 -/
theorem HollowSchema.minimal_up {S P M : 𝔽.F} (h : HollowSchema S P)
    (hM : DeletionMinimal P M) : DeletionMinimal S M :=
  ⟨hM.below.trans (.inr h.II), 𝔽.eqv_trans hM.eqv h.I,
    fun N hN he => hM.least N hN (𝔽.eqv_trans he (𝔽.eqv_symm h.I))⟩

/-- §3.4「逆向きは、共記がなければ与式のそれがただ一つであることから、共記があれば(III)から従う」。 -/
theorem HollowSchema.minimal_down {S P M : 𝔽.F} (h : HollowSchema S P)
    (hM : DeletionMinimal S M) : DeletionMinimal P M := by
  by_cases hc : CoDescribed S
  · exact ⟨.inr (h.III hc M hM), 𝔽.eqv_trans hM.eqv (𝔽.eqv_symm h.I),
      fun N hN he => hM.least N hN (𝔽.eqv_trans he h.I)⟩
  · obtain ⟨M', hM'⟩ := exists_minimal P
    have : M' = M := Classical.byContradiction fun hne =>
      hc ⟨M', M, h.minimal_up hM', hM, hne⟩
    exact this ▸ hM'

/-- **剪定は「それ以上除けない式」の集まりを変えない**(§3.4 の要)。 -/
theorem HollowSchema.minimal_iff {S P M : 𝔽.F} (h : HollowSchema S P) :
    DeletionMinimal S M ↔ DeletionMinimal P M :=
  ⟨h.minimal_down, h.minimal_up⟩

theorem Prunes.minimal_iff {S H M : 𝔽.F} (h : Prunes S H) :
    DeletionMinimal S M ↔ DeletionMinimal H M := by
  induction h with
  | refl => exact Iff.rfl
  | step h _ ih => exact h.minimal_iff.trans ih

/-- 共記の有無も剪定で変わらない。 -/
theorem Prunes.coDescribed_iff {S H : 𝔽.F} (h : Prunes S H) :
    CoDescribed S ↔ CoDescribed H :=
  ⟨fun ⟨M₁, M₂, h₁, h₂, hne⟩ => ⟨M₁, M₂, h.minimal_iff.mp h₁, h.minimal_iff.mp h₂, hne⟩,
   fun ⟨M₁, M₂, h₁, h₂, hne⟩ => ⟨M₁, M₂, h.minimal_iff.mpr h₁, h.minimal_iff.mpr h₂, hne⟩⟩

theorem Prunes.result_below {S H : 𝔽.F} (h : Prunes S H) : Below H S := by
  induction h with
  | refl => exact .inl rfl
  | step h _ ih => exact ih.trans (.inr h.II)

/-! ## §3.4 のメタ定理 -/

/-- **停止性**(その1)。無限に剪定し続けることはできない。 -/
theorem terminates : WellFounded (fun P S : 𝔽.F => HollowSchema S P) :=
  Subrelation.wf (fun h => h.II) 𝔽.del_wf

/-- **停止性**(その2)。どの式からも、剪定はかならずどこかで止まる。 -/
theorem exists_halted (S : 𝔽.F) : ∃ H, Prunes S H ∧ Halted H := by
  induction S using (terminates (𝔽 := 𝔽)).induction with
  | _ S ih =>
    by_cases h : ∃ P, HollowSchema S P
    · obtain ⟨P, hP⟩ := h
      obtain ⟨H, hH, hh⟩ := ih P hP
      exact ⟨H, .step hP hH, hh⟩
    · exact ⟨S, .refl S, fun P hP => h ⟨P, hP⟩⟩

/-- **健全性**。剪定は Γ同値性を保つ。 -/
theorem sound {S H : 𝔽.F} (h : Prunes S H) : 𝔽.eqv H S := by
  induction h with
  | refl S => exact 𝔽.eqv_refl S
  | step h _ ih => exact 𝔽.eqv_trans ih h.I

/-- **健全性**(「虚なものだけを除く」)。剪定で除かれたものは、どの「それ以上除けない式」にも要らない。
すなわち、剪定後の式からも、もとの「それ以上除けない式」がすべて得られる。 -/
theorem sound_only_hollow {S H M : 𝔽.F} (h : Prunes S H) (hM : DeletionMinimal S M) :
    Below M H :=
  (h.minimal_iff.mp hM).below

/-- **完全性**(「残らず除く」)。止まった式からさらに何かを除いて Γ同値を保てたとしても、
或る「それ以上除けない式」が得られなくなる。合記まで合わせた完全性は `whole_complete`(Procedure.lean)で証明する。 -/
theorem complete {H P : 𝔽.F} (hH : Halted H) (hd : 𝔽.del P H) (he : 𝔽.eqv P H) :
    ∃ M, DeletionMinimal H M ∧ ¬ 𝔽.del M P :=
  Classical.byContradiction fun h =>
    hH P ⟨he, hd, fun _ M hM => Classical.byContradiction fun hn => h ⟨M, hM, hn⟩⟩

/-- **一意性**(共記がない場合)。どの順で剪定しても、止まった式はただ一つの「それ以上除けない式」である。 -/
theorem halted_eq_minimal {S H M : 𝔽.F} (hc : ¬ CoDescribed S)
    (h : Prunes S H) (hH : Halted H) (hM : DeletionMinimal S M) : H = M := by
  rcases sound_only_hollow h hM with rfl | hlt
  · rfl
  · exact absurd ⟨(h.minimal_iff.mp hM).eqv, hlt, fun hc' => absurd (h.coDescribed_iff.mpr hc') hc⟩
      (hH M)

/-- **一意性**(順序によらないこと)。 -/
theorem confluent {S H₁ H₂ : 𝔽.F} (hc : ¬ CoDescribed S)
    (h₁ : Prunes S H₁) (hH₁ : Halted H₁) (h₂ : Prunes S H₂) (hH₂ : Halted H₂) : H₁ = H₂ :=
  let ⟨_, hM⟩ := exists_minimal S
  (halted_eq_minimal hc h₁ hH₁ hM).trans (halted_eq_minimal hc h₂ hH₂ hM).symm

/-- §3.1.2「共記があるときは、剪定はどの共記項にも至らずに止まり」。 -/
theorem coDescribed_never_reaches_term {S H : 𝔽.F} (hc : CoDescribed S)
    (h : Prunes S H) : ¬ DeletionMinimal S H := by
  intro hH
  obtain ⟨M₁, M₂, h₁, h₂, hne⟩ := hc
  have key : ∀ M, DeletionMinimal S M → M = H := fun M hM => by
    rcases sound_only_hollow h hM with rfl | hlt
    · rfl
    · exact absurd hM.eqv (hH.least M hlt)
  exact hne ((key M₁ h₁).trans (key M₂ h₂).symm)

/-- §3.4「共記があれば、止まった式は順序によって異なりうるが、その共記項は与式のそれと変わらない」。 -/
theorem coDescribed_terms_invariant {S H₁ H₂ M : 𝔽.F}
    (h₁ : Prunes S H₁) (h₂ : Prunes S H₂) :
    DeletionMinimal H₁ M ↔ DeletionMinimal H₂ M :=
  h₁.minimal_iff.symm.trans h₂.minimal_iff

/-- 共記がなく、しかも与式がすでに「それ以上除けない式」なら、剪定は何も起こさない。 -/
theorem halted_of_minimal_self {S : 𝔽.F} (hS : DeletionMinimal S S) : Halted S :=
  fun P h => hS.least P h.II h.I

/-- すでに止まっている式を剪定しても、何も変わらない。 -/
theorem Halted.eq_of_prunes {S H : 𝔽.F} (hS : Halted S) (h : Prunes S H) : H = S := by
  cases h with
  | refl => rfl
  | step h _ => exact absurd h (hS _)

/-- 与式がそれ自身「それ以上除けない式」なら、それがただ一つの「それ以上除けない式」である。 -/
theorem not_coDescribed_of_minimal_self {S : 𝔽.F} (hS : DeletionMinimal S S) :
    ¬ CoDescribed S := by
  rintro ⟨M₁, M₂, h₁, h₂, hne⟩
  have key : ∀ M, DeletionMinimal S M → M = S := fun M hM =>
    hM.below.elim id fun hlt => absurd hM.eqv (hS.least M hlt)
  exact hne ((key M₁ h₁).trans (key M₂ h₂).symm)

end PruningFrame
end Grue

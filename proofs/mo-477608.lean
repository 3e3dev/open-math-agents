import OMAStatements.S_mo_477608
import Mathlib

open OMA.S_mo_477608

/-- A two-element type. -/
inductive OMA.T : Type
  | xx : OMA.T
  | yy : OMA.T

open OMA.T

/-- The two-element antichain. -/
instance OMA.antichainT : PartialOrder OMA.T where
  le := Eq
  lt := fun _ _ => False
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h1 h2 => h1.trans h2
  le_antisymm := fun _ _ h _ => h
  lt_iff_le_not_ge := fun a b => ⟨fun h => h.elim, fun h => h.2 h.1.symm⟩

instance OMA.finiteT : Finite OMA.T :=
  Finite.of_injective (fun a : OMA.T => match a with | .xx => false | .yy => true)
    (fun a b h => by cases a <;> cases b <;> simp_all)

theorem OMA.solution : type_of% @OMA.S_mo_477608.main := by
  have hle : ∀ a b : OMA.T, a ≤ b → a = b := fun a b h => h
  have hlt : ∀ a b : OMA.T, ¬ a < b := fun a b h => (ne_of_lt h) (hle a b (le_of_lt h))
  refine ⟨OMA.T, inferInstance, inferInstance, xx, yy, by simp, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact (hle _ _ hb) ▸ le_refl _
  · intro b hb
    exact (hle _ _ hb) ▸ le_refl _
  · rintro ⟨z, hz, -⟩
    exact hlt _ _ hz.lt
  · -- e(P - x) ≤ 1
    have h1 : numLinExt {a : OMA.T // a ≠ xx} ≤ 1 := by
      unfold numLinExt
      have hc : Nat.card {a : OMA.T // a ≠ xx} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (by
          have ha := a.2; have hb := b.2
          revert ha hb; cases a.1 <;> cases b.1 <;> simp)⟩, ⟨⟨yy, by simp⟩⟩⟩
      have : Subsingleton {f : {a : OMA.T // a ≠ xx} → ℕ //
          StrictMono f ∧ Function.Injective f ∧ ∀ a, f a < Nat.card {a : OMA.T // a ≠ xx}} := by
        refine ⟨fun f g => Subtype.ext (funext fun a => ?_)⟩
        have hf : f.1 a < 1 := lt_of_lt_of_eq (f.2.2.2 a) hc
        have hg : g.1 a < 1 := lt_of_lt_of_eq (g.2.2.2 a) hc
        omega
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have h2 : numLinExt {a : OMA.T // a ≠ yy} ≤ 1 := by
      unfold numLinExt
      have hc : Nat.card {a : OMA.T // a ≠ yy} = 1 := by
        rw [Nat.card_eq_one_iff_unique]
        exact ⟨⟨fun a b => Subtype.ext (by
          have ha := a.2; have hb := b.2
          revert ha hb; cases a.1 <;> cases b.1 <;> simp)⟩, ⟨⟨xx, by simp⟩⟩⟩
      have : Subsingleton {f : {a : OMA.T // a ≠ yy} → ℕ //
          StrictMono f ∧ Function.Injective f ∧ ∀ a, f a < Nat.card {a : OMA.T // a ≠ yy}} := by
        refine ⟨fun f g => Subtype.ext (funext fun a => ?_)⟩
        have hf : f.1 a < 1 := lt_of_lt_of_eq (f.2.2.2 a) hc
        have hg : g.1 a < 1 := lt_of_lt_of_eq (g.2.2.2 a) hc
        omega
      exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have h3 : 1 ≤ numLinExt {a : OMA.T // a ≠ xx ∧ a ≠ yy} := by
      unfold numLinExt
      have : IsEmpty {a : OMA.T // a ≠ xx ∧ a ≠ yy} :=
        ⟨fun a => by have ha := a.2; revert ha; cases a.1 <;> simp⟩
      have : Subsingleton {f : {a : OMA.T // a ≠ xx ∧ a ≠ yy} → ℕ //
          StrictMono f ∧ Function.Injective f ∧
            ∀ a, f a < Nat.card {a : OMA.T // a ≠ xx ∧ a ≠ yy}} :=
        ⟨fun f g => Subtype.ext (funext fun a => isEmptyElim a)⟩
      have : Nonempty {f : {a : OMA.T // a ≠ xx ∧ a ≠ yy} → ℕ //
          StrictMono f ∧ Function.Injective f ∧
            ∀ a, f a < Nat.card {a : OMA.T // a ≠ xx ∧ a ≠ yy}} :=
        ⟨⟨fun a => isEmptyElim a, fun a => isEmptyElim a, fun a => isEmptyElim a,
          fun a => isEmptyElim a⟩⟩
      exact Nat.card_pos
    have h4 : 2 ≤ numLinExt OMA.T := by
      unfold numLinExt
      have hc : Nat.card OMA.T = 2 := by
        rw [Nat.card_eq_two_iff]
        exact ⟨xx, yy, by simp, by ext a; cases a <;> simp⟩
      have : Finite {f : OMA.T → ℕ //
          StrictMono f ∧ Function.Injective f ∧ ∀ a, f a < Nat.card OMA.T} :=
        Finite.of_injective
          (fun f => fun a => (⟨f.1 a, f.2.2.2 a⟩ : Fin (Nat.card OMA.T)))
          (fun f g h => Subtype.ext (funext fun a => by
            have := congrFun h a
            exact Fin.mk.inj_iff.mp this))
      have hsm : ∀ f : OMA.T → ℕ, StrictMono f := fun f a b hab => absurd hab (hlt a b)
      let f1 : {f : OMA.T → ℕ //
          StrictMono f ∧ Function.Injective f ∧ ∀ a, f a < Nat.card OMA.T} :=
        ⟨fun b => match b with | .yy => 1 | .xx => 0, hsm _, by
          intro a b; cases a <;> cases b <;> simp, by
          intro a; rw [hc]; cases a <;> simp⟩
      let f2 : {f : OMA.T → ℕ //
          StrictMono f ∧ Function.Injective f ∧ ∀ a, f a < Nat.card OMA.T} :=
        ⟨fun b => match b with | .yy => 0 | .xx => 1, hsm _, by
          intro a b; cases a <;> cases b <;> simp, by
          intro a; rw [hc]; cases a <;> simp⟩
      have hne : f1 ≠ f2 := by
        intro h
        have := congrFun (congrArg Subtype.val h) yy
        simp [f1, f2] at this
      have : Nontrivial {f : OMA.T → ℕ //
          StrictMono f ∧ Function.Injective f ∧ ∀ a, f a < Nat.card OMA.T} := ⟨⟨f1, f2, hne⟩⟩
      exact Finite.one_lt_card
    have h1' : (numLinExt {a : OMA.T // a ≠ xx} : ℚ) ≤ 1 := by exact_mod_cast h1
    have h2' : (numLinExt {a : OMA.T // a ≠ yy} : ℚ) ≤ 1 := by exact_mod_cast h2
    have h3' : (1 : ℚ) ≤ numLinExt {a : OMA.T // a ≠ xx ∧ a ≠ yy} := by exact_mod_cast h3
    have h4' : (2 : ℚ) ≤ numLinExt OMA.T := by exact_mod_cast h4
    have h0a : (0 : ℚ) ≤ numLinExt {a : OMA.T // a ≠ xx} := Nat.cast_nonneg _
    have h0b : (0 : ℚ) ≤ numLinExt {a : OMA.T // a ≠ yy} := Nat.cast_nonneg _
    nlinarith [mul_le_one₀ h1' h0b h2', mul_le_mul h4' h3' (by norm_num) (by linarith)]

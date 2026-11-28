import OMAStatements.S_mo_201232
import Mathlib

/-!
# MathOverflow 201232: chain lifting fails for graph face posets

Counterexample: `P` is two disjoint edges on four vertices, `Q` is a path with two edges
on three vertices. The map sends the first edge to the first edge identically, and
collapses both vertices of the second edge of `P` to the vertex 2 while sending the edge
to the second edge of `Q`. The incidence of vertex 1 in the second edge of `Q` has no lift.
-/

namespace OMA.S_mo_201232

def cexP : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}}

def cexQ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}}

def cexG (s : Finset (Fin 4)) : Finset (Fin 3) :=
  if s = {0} then {0} else if s = {1} then {1} else if s = {0, 1} then {0, 1}
  else if s = {2} then {2} else if s = {3} then {2} else if s = {2, 3} then {1, 2} else ∅

theorem cexG_mem : ∀ x ∈ faces cexP, cexG x ∈ faces cexQ := by decide

def cexF (x : Face cexP) : Face cexQ := ⟨cexG x.val, cexG_mem x.val x.property⟩

theorem cexG_surj : ∀ y ∈ faces cexQ, ∃ x ∈ faces cexP, cexG x = y := by decide

theorem cexG_mono : ∀ x ∈ faces cexP, ∀ y ∈ faces cexP, x ⊆ y → cexG x ⊆ cexG y := by decide

theorem cexG_card : ∀ x ∈ faces cexP, (cexG x).card = x.card := by decide

theorem cexG_no_lift : ∀ x ∈ faces cexP, ∀ y ∈ faces cexP,
    x ⊆ y → cexG x = {1} → cexG y = {1, 2} → False := by decide

theorem cexP_pure : PureGraph cexP := by
  refine ⟨by decide, by decide, by decide⟩

theorem cexQ_pure : PureGraph cexQ := by
  refine ⟨by decide, by decide, by decide⟩

end OMA.S_mo_201232

open OMA.S_mo_201232 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201232.main) := by
  intro h
  have hv : ({1} : Finset (Fin 3)) ∈ faces cexQ := by decide
  have he : ({1, 2} : Finset (Fin 3)) ∈ faces cexQ := by decide
  obtain ⟨x, y, hxy, hx, hy⟩ := h 4 3 cexP cexQ cexP_pure cexQ_pure cexF
    (by
      intro y
      obtain ⟨x, hx, hxy⟩ := cexG_surj y.val y.property
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)
    (fun x y hxy => cexG_mono x.val x.property y.val y.property hxy)
    (fun x => cexG_card x.val x.property)
    ⟨{1}, hv⟩ ⟨{1, 2}, he⟩ (show ({1} : Finset (Fin 3)).card = 1 by decide)
    (show ({1, 2} : Finset (Fin 3)).card = 2 by decide)
    (show ({1} : Finset (Fin 3)) ⊆ {1, 2} by decide)
  exact cexG_no_lift x.val x.property y.val y.property hxy
    (congrArg Subtype.val hx) (congrArg Subtype.val hy)

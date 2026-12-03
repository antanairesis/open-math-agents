import OMAStatements.S_mo_366014
import Mathlib.SetTheory.ZFC.Basic

open OMA.S_mo_366014

universe u

private theorem urelement_model : type_of% @OMA.S_mo_366014.main.{u} := by
  let m (z x : ZFSet.{u}) : Prop := ∃ A : ZFSet.{u}, x = {A} ∧ z ∈ A
  let e : ZFSet.{u} := {∅}
  let box (x : ZFSet.{u}) : ZFSet.{u} := {∅, ({x} : ZFSet.{u})}
  have mem_code (z A : ZFSet.{u}) : m z {A} ↔ z ∈ A := by
    constructor
    · rintro ⟨B, h, hz⟩
      obtain rfl := ZFSet.singleton_inj.mp h
      exact hz
    · intro hz
      exact ⟨A, rfl, hz⟩
  have set_code (x : ZFSet.{u}) : IsSet m e x ↔ ∃ A : ZFSet.{u}, x = {A} := by
    constructor
    · rintro (rfl | ⟨z, A, h, _⟩)
      · exact ⟨∅, rfl⟩
      · exact ⟨A, h⟩
    · rintro ⟨A, rfl⟩
      rcases ZFSet.eq_empty_or_nonempty A with rfl | ⟨z, hz⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨z, (mem_code z A).mpr hz⟩
  have singleton_ne_empty (x : ZFSet.{u}) : ({x} : ZFSet.{u}) ≠ ∅ := by
    intro h
    have hx : x ∈ ({x} : ZFSet.{u}) := ZFSet.mem_singleton.mpr rfl
    rw [h] at hx
    exact ZFSet.notMem_empty x hx
  refine ⟨ZFSet.{u}, m, e, box, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply ZFSet.mem_wf.transGen.mono
    rintro z x ⟨A, rfl, hz⟩
    exact Relation.TransGen.tail (Relation.TransGen.single hz) (ZFSet.mem_singleton.mpr rfl)
  · intro z hz
    exact ZFSet.notMem_empty z ((mem_code z ∅).mp hz)
  · intro x y hx hy h
    obtain ⟨A, rfl⟩ := (set_code x).mp hx
    obtain ⟨B, rfl⟩ := (set_code y).mp hy
    apply ZFSet.singleton_inj.mpr
    exact ZFSet.ext (fun z => (mem_code z A).symm.trans ((h z).trans (mem_code z B)))
  · intro x
    let embed : {z // m z x} → (x.sUnion : ZFSet.{u}) := fun z =>
      ⟨z.val, by
        obtain ⟨A, h, hz⟩ := z.property
        have hAx : A ∈ x := h.symm ▸ ZFSet.mem_singleton.mpr rfl
        exact ZFSet.mem_sUnion_of_mem hz hAx⟩
    apply small_of_injective (f := embed)
    intro a b h
    apply Subtype.ext
    exact congrArg (fun z : (x.sUnion : ZFSet.{u}) => z.val) h
  · intro I f
    refine ⟨{ZFSet.range f}, (set_code _).mpr ⟨_, rfl⟩, fun z => ?_⟩
    exact (mem_code z (ZFSet.range f)).trans ZFSet.mem_range
  · intro x _ hx
    obtain ⟨A, hA⟩ := (set_code (box x)).mp hx
    obtain ⟨he, hs⟩ := ZFSet.pair_eq_singleton_iff.mp hA
    exact singleton_ne_empty x (hs.trans he.symm)
  · intro x y _ _ h
    have hx : ({x} : ZFSet.{u}) ∈ box x := ZFSet.mem_pair.mpr (Or.inr rfl)
    rw [h] at hx
    rcases ZFSet.mem_pair.mp hx with he | hs
    · exact (singleton_ne_empty x he).elim
    · exact ZFSet.singleton_inj.mp hs

theorem OMA.solution : type_of% @OMA.S_mo_366014.main := by
  exact urelement_model

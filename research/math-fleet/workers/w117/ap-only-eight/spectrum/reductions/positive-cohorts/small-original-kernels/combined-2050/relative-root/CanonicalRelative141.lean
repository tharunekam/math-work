import Relative141
import EndpointReflection
import CaseTree

namespace W117Relative141
open Green17Bridge Green17Bridge.Historical W117Relative

private theorem from_ap (f : Nat → Bool) (m : Nat) (b : Bool) (a d : Nat)
    (h : ∃ t, t ≤ m ∧ f (a+t*d) = b) : Sat f (apClause m b a d) := by
  obtain ⟨t, ht, v⟩ := h
  exact ⟨(a+t*d,b), List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), rfl⟩, v⟩

def SourceExclusions : Prop :=
  ∀ i, i < 263 → ExcludesCube counterexampleCNF ((premise i).map W117Relative.flip)

theorem original_unsat (hs : SourceExclusions) : counterexampleCNF.Unsat := by
  intro f
  cases he : counterexampleCNF.eval f with
  | false => rfl
  | true =>
    apply False.elim
    have packet := (W117EndpointReflection.packet_iff f).mp he
    have hp : ∀ i, i < 263 → Sat f (premise i) := by
      intro i hi
      classical
      by_contra h
      apply hs i hi f he
      intro l hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      exact flip_of_not fun eq => h ⟨p, hp, eq⟩
    have h1 : Sat f r1 :=
      from_ap f 2 false 232 13 (packet.red3 232 13 (by decide) (by decide))
    have h2 : Sat f r2 :=
      from_ap f 2 false 235 13 (packet.red3 235 13 (by decide) (by decide))
    have h3 : Sat f r3 :=
      from_ap f 2 false 248 13 (packet.red3 248 13 (by decide) (by decide))
    have h4 : Sat f r4 :=
      from_ap f 2 false 229 16 (packet.red3 229 16 (by decide) (by decide))
    have h5 : Sat f r5 :=
      from_ap f 2 false 241 17 (packet.red3 241 17 (by decide) (by decide))
    have h6 : Sat f r6 :=
      from_ap f 2 false 210 19 (packet.red3 210 19 (by decide) (by decide))
    have h7 : Sat f r7 :=
      from_ap f 16 true 258 1 (packet.blue17 258 1 (by decide) (by decide))
    have h8 : Sat f r8 :=
      from_ap f 16 true 244 2 (packet.blue17 244 2 (by decide) (by decide))
    have h9 : Sat f r9 :=
      from_ap f 16 true 205 3 (packet.blue17 205 3 (by decide) (by decide))
    have h10 : Sat f r10 :=
      from_ap f 16 true 211 3 (packet.blue17 211 3 (by decide) (by decide))
    have h11 : Sat f r11 :=
      from_ap f 16 true 214 3 (packet.blue17 214 3 (by decide) (by decide))
    have h12 : Sat f r12 :=
      from_ap f 16 true 229 3 (packet.blue17 229 3 (by decide) (by decide))
    have h13 : Sat f r13 :=
      from_ap f 16 true 165 5 (packet.blue17 165 5 (by decide) (by decide))
    have h14 : Sat f r14 := by
      rcases packet.endpoint 17 (by decide) (by decide) with h | h
      · exact ⟨(244,false), by decide, h⟩
      · exact ⟨(261,false), by decide, h⟩
    have h15 : Sat f r15 := by
      rcases packet.endpoint 20 (by decide) (by decide) with h | h
      · exact ⟨(238,false), by decide, h⟩
      · exact ⟨(258,false), by decide, h⟩
    have h16 : Sat f r16 := by
      rcases packet.endpoint 49 (by decide) (by decide) with h | h
      · exact ⟨(180,false), by decide, h⟩
      · exact ⟨(229,false), by decide, h⟩
    have h17 : Sat f r17 := ⟨(277,false), by decide, packet.last⟩
    have h18 : Sat f r18 := ⟨(276,false), by decide, packet.previous⟩
    have all_rows : ∀ c ∈ W117EndpointReflection.Rows, Sat f c := by
      change W117EndpointReflection.Rows.toArray.all (fun c => c.any (fun l => f l.1 == l.2)) = true at he
      simpa [Sat, Atom, List.any_eq_true] using he
    have h19 : Sat f r19 := all_rows witnessClause (by simp [W117EndpointReflection.Rows])
    exact relative_root f h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 hp

theorem canonical_H4 (hs : SourceExclusions) :
  ∀ r : Fin 278 → Bool,
    (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    r (Fin.ofNat 278 277) = false →
    r (Fin.ofNat 278 276) = false →
    (∃ k : ℕ, 261 ≤ k ∧ k ≤ 275 ∧ r (Fin.ofNat 278 k) = true) →
    ∃ d : Fin 140, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 278 (278 - (2 - t.val) * d.val)) = true := Green17Bridge.h4_of_unsat (original_unsat hs)


end W117Relative141
#print axioms W117Relative141.original_unsat
#print axioms W117Relative141.canonical_H4

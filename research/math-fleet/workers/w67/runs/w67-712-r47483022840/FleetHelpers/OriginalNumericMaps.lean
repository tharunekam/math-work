import FleetHelpers.NumericRegistrationDerive
import FleetHelpers.OriginalNumericC0P0
import FleetHelpers.OriginalNumericC0P1
import FleetHelpers.OriginalNumericC0P2
import FleetHelpers.OriginalNumericC0P3
import FleetHelpers.OriginalNumericC0P4
import FleetHelpers.OriginalNumericC0P5
import FleetHelpers.OriginalNumericC0P6
import FleetHelpers.OriginalNumericC1P0
import FleetHelpers.OriginalNumericC1P1
import FleetHelpers.OriginalNumericC1P2
import FleetHelpers.OriginalNumericC1P3
import FleetHelpers.OriginalNumericC1P4
import FleetHelpers.OriginalNumericC2P0
import FleetHelpers.OriginalNumericC2P1
import FleetHelpers.OriginalNumericC2P2
import FleetHelpers.OriginalNumericC3P0
import FleetHelpers.OriginalNumericC3P1
import FleetHelpers.OriginalNumericC5P0
import FleetHelpers.OriginalNumericC7P0
import FleetHelpers.OriginalNumericC9P0

namespace FleetHelpers.OriginalNumericMaps
open FleetHelpers.NumericRegistration FleetHelpers.LinkCases
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem all_cons {α : Type*} {p : α → Prop} {a : α} {rest : List α}
    (ha : p a) (ht : ∀ b ∈ rest, p b) : ∀ b ∈ a :: rest, p b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact ha
  · exact ht b hb

private theorem all_nil {α : Type*} {p : α → Prop} : ∀ a ∈ ([] : List α), p a := by simp

theorem coherent0 : ∀ r ∈ (stage .c0).maps, Coherent (stage .c0).vertices (stage .c0).base r.link r.target r.permutation :=
  (all_cons c0r0 (all_cons c0r1 (all_cons c0r2 (all_cons c0r3 (all_cons c0r4 (all_cons c0r5 (all_cons c0r6 (all_cons c0r7 (all_cons c0r8 (all_cons c0r9 (all_cons c0r10 (all_cons c0r11 (all_cons c0r12 (all_cons c0r13 (all_cons c0r14 (all_cons c0r15 (all_cons c0r16 (all_cons c0r17 (all_cons c0r18 (all_cons c0r19 (all_cons c0r20 (all_cons c0r21 (all_cons c0r22 (all_cons c0r23 (all_cons c0r24 all_nil)))))))))))))))))))))))))

theorem coherent1 : ∀ r ∈ (stage .c1).maps, Coherent (stage .c1).vertices (stage .c1).base r.link r.target r.permutation :=
  (all_cons c1r0 (all_cons c1r1 (all_cons c1r2 (all_cons c1r3 (all_cons c1r4 (all_cons c1r5 (all_cons c1r6 (all_cons c1r7 (all_cons c1r8 (all_cons c1r9 (all_cons c1r10 (all_cons c1r11 (all_cons c1r12 (all_cons c1r13 (all_cons c1r14 (all_cons c1r15 (all_cons c1r16 (all_cons c1r17 (all_cons c1r18 (all_cons c1r19 all_nil))))))))))))))))))))

theorem coherent2 : ∀ r ∈ (stage .c2).maps, Coherent (stage .c2).vertices (stage .c2).base r.link r.target r.permutation :=
  (all_cons c2r0 (all_cons c2r1 (all_cons c2r2 (all_cons c2r3 (all_cons c2r4 (all_cons c2r5 (all_cons c2r6 (all_cons c2r7 (all_cons c2r8 all_nil)))))))))

theorem coherent3 : ∀ r ∈ (stage .c3).maps, Coherent (stage .c3).vertices (stage .c3).base r.link r.target r.permutation :=
  (all_cons c3r0 (all_cons c3r1 (all_cons c3r2 (all_cons c3r3 (all_cons c3r4 all_nil)))))

theorem coherent4 : ∀ r ∈ (stage .c4).maps, Coherent (stage .c4).vertices (stage .c4).base r.link r.target r.permutation :=
  all_nil

theorem coherent5 : ∀ r ∈ (stage .c5).maps, Coherent (stage .c5).vertices (stage .c5).base r.link r.target r.permutation :=
  (all_cons c5r0 all_nil)

theorem coherent6 : ∀ r ∈ (stage .c6).maps, Coherent (stage .c6).vertices (stage .c6).base r.link r.target r.permutation :=
  all_nil

theorem coherent7 : ∀ r ∈ (stage .c7).maps, Coherent (stage .c7).vertices (stage .c7).base r.link r.target r.permutation :=
  (all_cons c7r0 all_nil)

theorem coherent8 : ∀ r ∈ (stage .c8).maps, Coherent (stage .c8).vertices (stage .c8).base r.link r.target r.permutation :=
  all_nil

theorem coherent9 : ∀ r ∈ (stage .c9).maps, Coherent (stage .c9).vertices (stage .c9).base r.link r.target r.permutation :=
  (all_cons c9r0 all_nil)

theorem coherent10 : ∀ r ∈ (stage .c10).maps, Coherent (stage .c10).vertices (stage .c10).base r.link r.target r.permutation :=
  all_nil

theorem coherent11 : ∀ r ∈ (stage .c11).maps, Coherent (stage .c11).vertices (stage .c11).base r.link r.target r.permutation :=
  all_nil

theorem coherent12 : ∀ r ∈ (stage .c12).maps, Coherent (stage .c12).vertices (stage .c12).base r.link r.target r.permutation :=
  all_nil

theorem all (id : CaseID) : ∀ r ∈ (stage id).maps,
    Coherent (stage id).vertices (stage id).base r.link r.target r.permutation := by
  cases id
  · exact coherent0
  · exact coherent1
  · exact coherent2
  · exact coherent3
  · exact coherent4
  · exact coherent5
  · exact coherent6
  · exact coherent7
  · exact coherent8
  · exact coherent9
  · exact coherent10
  · exact coherent11
  · exact coherent12

theorem registered (id : CaseID) (basis : FleetHelpers.RegistrationBasis.Basis (stage id).vertices) :
    FleetHelpers.RegisteredLinks.Registered (stage id) :=
  registered_of_numeric id basis (all id)

#print axioms registered

end FleetHelpers.OriginalNumericMaps

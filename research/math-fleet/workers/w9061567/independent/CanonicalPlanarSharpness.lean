import PlanarSharpness
import CanonicalSharpness

/-! Necessity of all fifteen endpoint profiles for the registered finite-set
predicates, even for colorings of noncollinear integer points. -/
namespace H3CanonicalPlanar

open SharpSpanCertificates H3CanonicalSharpness

def IntegerPlane (g : H3Reflection.Coloring) : Prop :=
  ∃ X Y : Fin 16 → Int, StrictMono X ∧ ∀ a b c, a < b → b < c →
    let d := (X b - X a) * (Y c - Y a) - (X c - X a) * (Y b - Y a)
    d ≠ 0 ∧ g a b c = decide (0 < d)

theorem restrict_plane {g : SharpSpanCertificates.Coloring}
    (h : H3PlanarProfiles.IntegerPlane g) : IntegerPlane (restrict g) := by
  obtain ⟨X,Y,increasing,geom⟩ := h
  exact ⟨fun a => X a.val,fun a => Y a.val,
    fun _ b ab => increasing _ _ ab b.isLt,
    fun a b c ab bc => geom a.val b.val c.val ab bc c.isLt⟩

def Sufficient (S : Nat → Kind → Prop) : Prop :=
  ∀ g : H3Reflection.Coloring, IntegerPlane g → H3Reflection.Packet g →
    ¬ H3Reflection.HasMono g true 5 → H3Reflection.HasMono g false 5 →
    ¬ H3Reflection.HasMono g false 6 → H3Reflection.Pins g →
    (∃ lo hi, H3Reflection.JoinedAt g lo hi 4 4 ∧ S (hi.val-lo.val) .fourFour) ∨
    (∃ lo hi, H3Reflection.JoinedAt g lo hi 5 3 ∧ S (hi.val-lo.val) .fiveThree)

theorem all_fifteen_necessary (S : Nat → Kind → Prop) (hs : Sufficient S) :
    (∀ n, 5 ≤ n → n ≤ 11 → S n .fourFour ∧ S n .fiveThree) ∧ S 12 .fiveThree := by
  apply H3PlanarProfiles.all_fifteen_planar_necessary
  intro g plane hg
  obtain ⟨hp,hu,no5,no6,q,hq⟩ := hg
  have packet := restrict_packet hp
  rcases hs (restrict g) (restrict_plane plane) packet (no_large_mono no5)
      (false_five_finset q hq) (no_large_mono no6) (restrict_pins hu) with h | h
  · obtain ⟨lo,hi,joined,allowed⟩ := h
    exact ⟨_,.fourFour,⟨lo.val,hi.val,rfl,joined_to_paths (f:=2) (t:=2) packet joined⟩,allowed⟩
  · obtain ⟨lo,hi,joined,allowed⟩ := h
    exact ⟨_,.fiveThree,⟨lo.val,hi.val,rfl,joined_to_paths (f:=3) (t:=1) packet joined⟩,allowed⟩

end H3CanonicalPlanar

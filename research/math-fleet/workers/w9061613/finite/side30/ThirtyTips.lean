import SeventeenModel
namespace PentominoThirty.Tips
open PentominoSeventeen
def frame (k : Nat) : Local.Shape := ⟨14,14,k,by decide,by decide⟩
def point (vertical : Bool) (x y : Nat) := if vertical then 16*x+y else 16*y+x
def tip (v : Bool) (j : Nat) := point v 15 j
def middle (v : Bool) (r : Fin 2) := point v 13 (r.val+1)
def lacks (v : Bool) (r : Fin 2) (m : Nat) : Prop :=
  m.testBit (tip v (r.val+2))=false ∧ (r.val=1 → m.testBit (tip v 0)=false)
instance (v : Bool) (r : Fin 2) (m : Nat) : Decidable (lacks v r m) := by unfold lacks; infer_instance

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem tile_geometry : ∀ (v : Bool) (r : Fin 2) (t : Local.Tile (frame 0)),
    let m := Local.tileAt (S:=frame 0) t
    lacks v r m →
    (m.testBit (tip v r.val)=true ∨ m.testBit (tip v (r.val+1))=true) →
    m.testBit (middle v r)=true ∧
      (m.testBit (tip v r.val)=true → m.testBit (tip v (r.val+1))=false) := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem holes_miss : ∀ (v : Bool) (r : Fin 2) (p : Local.Position (frame 0)),
    let m := Local.holeAt (frame 0) p
    m.testBit (tip v r.val)=false ∧ m.testBit (tip v (r.val+1))=false := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem addresses : ∀ (v : Bool) (r : Fin 2),
    tip v r.val <256 ∧ tip v (r.val+1)<256 ∧ tip v (r.val+2)<256 ∧ tip v 0<256 ∧
      middle v r<256 := by decide +kernel

theorem impossible {k full : Nat} (d : Local.Data (frame k) full) (v : Bool) (r : Fin 2)
    (no : lacks v r full) (l : full.testBit (tip v r.val)=true)
    (rr : full.testBit (tip v (r.val+1))=true) : False := by
  obtain ⟨b₀,b₁,b₂,b₃,b₄⟩ := addresses v r
  obtain ⟨a,ha,la⟩ := (d.represents _ b₀).mp l
  obtain ⟨b,hb,rb⟩ := (d.represents _ b₁).mp rr
  have carry (key : Local.Key (frame k)) (hc : Local.chosen d.tiles key) (p : Nat)
      (bp : p<256) (empty : full.testBit p=false) :
      (Local.piece d.positions key).testBit p=false := by
    cases e : (Local.piece d.positions key).testBit p with
    | false => rfl
    | true => have hit := (d.represents p bp).mpr ⟨key,hc,e⟩; simp [empty] at hit
  have geom (key : Local.Key (frame k)) (hc : Local.chosen d.tiles key)
      (hit : (Local.piece d.positions key).testBit (tip v r.val)=true ∨
        (Local.piece d.positions key).testBit (tip v (r.val+1))=true) :
      (Local.piece d.positions key).testBit (middle v r)=true ∧
        ((Local.piece d.positions key).testBit (tip v r.val)=true →
          (Local.piece d.positions key).testBit (tip v (r.val+1))=false) := by
    have miss : lacks v r (Local.piece d.positions key) :=
      ⟨carry key hc _ b₂ no.1,fun e=>carry key hc _ b₃ (no.2 e)⟩
    cases key with
    | inl t => exact tile_geometry v r t miss hit
    | inr h =>
      obtain ⟨e₀,e₁⟩ := holes_miss v r (d.positions h)
      change (Local.holeAt (frame 0) (d.positions h)).testBit _=true ∨
        (Local.holeAt (frame 0) (d.positions h)).testBit _=true at hit
      simp [e₀,e₁] at hit
  obtain ⟨ma,opposite⟩ := geom a ha (Or.inl la)
  have mb := (geom b hb (Or.inr rb)).1
  have ne : a≠b := by
    intro eq
    subst b
    have e := opposite la
    simp [rb] at e
  have e := d.separates a b ha hb ne _ b₄ ma
  simp [mb] at e

def edge (v : Bool) (m : Nat) := if v then Box.vertical 14 14 m else Box.horizontal 14 14 m
def good (q : Nat) : Bool :=
  !(q.testBit 14 && q.testBit 15 && !(q.testBit 16) ||
    !(q.testBit 14) && q.testBit 15 && q.testBit 16 && !(q.testBit 17))

theorem gather_bit (f : Nat → Bool) (n j : Nat) :
    (Box.gather f n).testBit j = (decide (j<n) && f j) := by
  induction n with
  | zero => simp [Box.gather]
  | succ n ih =>
    by_cases below : j<n
    · have extra : j<n+1 := by omega
      have ne : n≠j := by omega
      cases choice : f n <;> simp [Box.gather,ih,below,extra,choice,Nat.testBit_two_pow,ne]
    · by_cases equal : j=n
      · subst j
        cases choice : f n <;> simp [Box.gather,ih,choice,Nat.testBit_two_pow]
      · have large : ¬j<n+1 := by omega
        have ne : n≠j := by omega
        cases choice : f n <;> simp [Box.gather,ih,below,choice,Nat.testBit_two_pow,ne,large]

theorem outer_bits (v : Bool) (m : Nat) :
    (edge v m).testBit 14=m.testBit (tip v 0) ∧ (edge v m).testBit 15=m.testBit (tip v 1) ∧
    (edge v m).testBit 16=m.testBit (tip v 2) ∧ (edge v m).testBit 17=m.testBit (tip v 3) := by
  cases v <;> simp only [edge, Bool.false_eq_true, if_false, if_true,Box.horizontal,Box.vertical,
    gather_bit] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem real_edge_good {k full : Nat} (d : Local.Data (frame k) full) (v : Bool) :
    good (edge v full)=true := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := outer_bits v full
  have forbid₀ : full.testBit (tip v 0)=true → full.testBit (tip v 1)=true →
      full.testBit (tip v 2)=false → False :=
    fun a b c=>impossible d v 0 ⟨c,by decide⟩ a b
  have forbid₁ : full.testBit (tip v 1)=true → full.testBit (tip v 2)=true →
      full.testBit (tip v 3)=false → full.testBit (tip v 0)=false → False :=
    fun a b c e=>impossible d v 1 ⟨c,fun _=>e⟩ a b
  unfold good
  rw [h₀,h₁,h₂,h₃]
  cases a : full.testBit (tip v 0) <;> cases b : full.testBit (tip v 1) <;>
    cases c : full.testBit (tip v 2) <;> cases e : full.testBit (tip v 3) <;>
    simp_all

end PentominoThirty.Tips
#print axioms PentominoThirty.Tips.real_edge_good

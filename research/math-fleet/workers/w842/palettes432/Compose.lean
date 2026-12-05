import FamilySpec

namespace EricksonFamily

/-- A palette-count witness with a specified saving over a rainbow clique. -/
def Supports (model : Nat → Nat → Prop) (n loss : Nat) : Prop :=
  ∃ k, model n k ∧ k+loss=triangle n

theorem supports_join {model : Nat → Nat → Prop}
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    {n L m M : Nat} (hn : Supports model n L) (hm : Supports model m M) :
    Supports model (n+m) (L+M) := by
  obtain ⟨k,pk,ek⟩ := hn
  obtain ⟨l,pl,el⟩ := hm
  exact ⟨k+l+n*m,join pk pl,by rw [triangle_sum]; omega⟩

theorem supports_repeat {model : Nat → Nat → Prop} (empty : model 0 0)
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    {n loss : Nat} (block : Supports model n loss) (copies : Nat) :
    Supports model (n*copies) (loss*copies) := by
  induction copies with
  | zero => exact ⟨0,by simpa using empty,by simp [triangle]⟩
  | succ i ih =>
    simpa only [Nat.mul_succ] using supports_join join ih block

/-- Realize every allowed count by joining the four block shapes and the
unused singleton vertices. This lemma is independent of the graph encoding. -/
theorem compose_spec {model : Nat → Nat → Prop} (empty : model 0 0) (one : model 1 0)
    (join : ∀ {n k m l}, model n k → model m l → model (n+m) (k+l+n*m))
    (four : model 4 3) (six : model 6 7) (seven : model 7 7) (eight : model 8 7)
    {n k : Nat} (h : Spec n k) : model n k := by
  obtain ⟨a,b,e,d,cap,total⟩ := h
  have ha := supports_repeat empty join (show Supports model 4 3 from ⟨3,four,rfl⟩) a
  have hb := supports_repeat empty join (show Supports model 6 8 from ⟨7,six,rfl⟩) b
  have he := supports_repeat empty join (show Supports model 7 14 from ⟨7,seven,rfl⟩) e
  have hd := supports_repeat empty join (show Supports model 8 21 from ⟨7,eight,rfl⟩) d
  have hp := supports_repeat empty join (show Supports model 1 0 from ⟨0,one,rfl⟩)
    (n-(4*a+6*b+7*e+8*d))
  simp only [Nat.one_mul,Nat.zero_mul] at hp
  have hs := supports_join join (supports_join join (supports_join join (supports_join join ha hb) he) hd) hp
  rw [Nat.add_sub_of_le cap,Nat.add_zero] at hs
  obtain ⟨t,ht,eq⟩ := hs
  unfold triangle at eq
  have same : t=k := by omega
  simpa only [same] using ht

end EricksonFamily

import Gate24
import Affine138
import Parity139

/-! Every optional window inequality in the sparse even-class feasibility check follows from the original progressions. -/
namespace Green17ParityCNF
open Green17Prefix204 Green17Tight139

def pref (f : Nat → Bool) (s k : Nat) := gate f 0 s k

theorem step (f : Nat → Bool) (s k : Nat) :
    pref f (s+1) (k+1) = (pref f s (k+1) || (f (2*s) && pref f s k)) :=
  threshold_step (even f) s k

theorem prev (f : Nat → Bool) (s k : Nat) (a : pref f s (k+1)=true)
    (b : pref f (s+1) (k+1)=false) : False := by
  have eqn := step f s k
  simp [a,b] at eqn

theorem increase (f : Nat → Bool) (s k : Nat) (x : f (2*s)=true) (a : pref f s k=true)
    (b : pref f (s+1) (k+1)=false) : False := by
  have eqn := step f s k
  simp [x,a,b] at eqn

theorem no_bit (f : Nat → Bool) (s k : Nat) (b : pref f (s+1) (k+1)=true)
    (a : pref f s (k+1)=false) (x : f (2*s)=false) : False := by
  have eqn := step f s k
  simp [x,a,b] at eqn

theorem low_prev (f : Nat → Bool) (s k : Nat) (b : pref f (s+1) (k+1)=true)
    (a : pref f s (k+1)=false) (x : pref f s k=false) : False := by
  have eqn := step f s k
  simp [x,a,b] at eqn

theorem initial (f : Nat → Bool) (k : Nat) (pos : 0<k) : pref f 0 k=false :=
  too_large f 0 0 k pos

theorem base_zero (f : Nat → Bool) (i : Nat) : pref f i 0=true := zero f 0 i

theorem packet_count {g : Nat → Bool} {s w b : Nat} (h : Green17Affine138.Packet g s w b) :
    b≤count g s w := by
  obtain ⟨xs,len,distinct,pts⟩ := h
  have n := Green17Prefix138.count_of_original_points g s w xs distinct pts
  simpa only [len] using n

def Rules : List (Nat × Nat) := [(17,1),(34,2),(51,3),(68,4),(73,5),(85,6),(102,8)]

theorem density (f : Nat → Bool) (m : Original278 f) (s w b : Nat)
    (shape : (w,b)∈Rules) (fit : s+w≤139) : b≤count (even f) s w := by
  have u := Green17Orientation139.original_parity f m 0 (by decide)
  simp only [Nat.add_zero] at u
  have ar : Green17Affine138.Free (even f) 139 := u.free
  have ab : Green17Affine138.Hit (even f) 139 := u.hit
  simp only [Rules,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at shape
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Green17Affine138.blocks _ ab s 1 (by omega)
  · exact Green17Affine138.blocks _ ab s 2 (by omega)
  · exact Green17Affine138.blocks _ ab s 3 (by omega)
  · exact Green17Affine138.blocks _ ab s 4 (by omega)
  · exact packet_count (Green17Affine138.five _ ar ab s fit)
  · exact packet_count (Green17Affine138.six _ ar ab s fit)
  · exact Green17Affine138.eight _ ar ab s fit

theorem window (f : Nat → Bool) (m : Original278 f) (s w b k : Nat)
    (shape : (w,b)∈Rules) (fit : s+w≤139) (prior : pref f s k=true)
    (after : pref f (s+w) (k+b)=false) : False := by
  have next : pref f (s+w) (k+b)=true := window_step (even f) s w k b (density f m s w b shape fit) prior
  rw [after] at next
  contradiction

theorem overflow (f : Nat → Bool) (m : Original278 f) (cap : count (even f) 0 139≤11)
    (s w b k : Nat) (shape : (w,b)∈Rules) (fit : s+w≤139) (over : 12<k+b)
    (prior : pref f s k=true) : False := by
  have next : pref f (s+w) (k+b)=true := window_step (even f) s w k b (density f m s w b shape fit) prior
  have lo := ge_of_true next
  have split := count_join (even f) 0 (s+w) (139-(s+w))
  rw [show s+w+(139-(s+w))=139 by omega] at split
  omega

#print axioms step
#print axioms density
#print axioms overflow
end Green17ParityCNF

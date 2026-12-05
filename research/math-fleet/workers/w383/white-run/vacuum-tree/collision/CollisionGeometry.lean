import Init

/-! Local geometry of distinct periodic collisions of the actual Rule 30
map. Every common black site or a pair of agreements propagates left. -/
namespace Rule30Collision

def step (x : Int → Bool) (i : Int) := x (i-1) ^^ (x i || x (i+1))
def Per (x : Int → Bool) (p : Nat) := ∀i, x (i+(p:Int))=x i
def WhiteAt (u v : Int → Bool) (i : Int) := u i=false ∧ v i=false

private theorem xor_cancel (a b c : Bool) : a ^^ c=b ^^ c → a=b := by
  cases a <;> cases b <;> cases c <;> decide

theorem retreat {u v : Int → Bool} (same : ∀i,step u i=step v i) (j : Int)
    (a : u j=v j) (b : u (j+1)=v (j+1)) : u (j-1)=v (j-1) := by
  have e:=same j
  unfold step at e
  rw [a,b] at e
  exact xor_cancel _ _ _ e

private theorem back {u v : Int → Bool} (same : ∀i,step u i=step v i)
    (j : Int) (a : u j=v j) (b : u (j+1)=v (j+1)) (n : Nat) :
    u (j-(n:Int))=v (j-(n:Int)) ∧ u (j-(n:Int)+1)=v (j-(n:Int)+1) := by
  induction n with
  | zero => simpa using And.intro a b
  | succ n ih =>
    rw [show j-((n+1:Nat):Int)=j-(n:Int)-1 by omega,
      show j-(n:Int)-1+1=j-(n:Int) by omega]
    exact ⟨retreat same _ ih.1 ih.2,ih.1⟩

private theorem many {u : Int → Bool} {p : Nat} (per : Per u p) (j : Int) (n : Nat) :
    u (j+((n*p:Nat):Int))=u j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,Int.ofNat_add,←Int.add_assoc,per,ih]

theorem eq_of_adjacent {u v : Int → Bool} {p : Nat} (hp : 0<p) (pu : Per u p)
    (pv : Per v p) (same : ∀i,step u i=step v i) (j : Int)
    (a : u j=v j) (b : u (j+1)=v (j+1)) : u=v := by
  funext k
  let n:=(k-j).toNat
  let s:=j+((n*p:Nat):Int)
  have grow : n≤n*p := by
    have e:=Nat.mul_le_mul_left n (show 1≤p by omega)
    simpa only [Nat.mul_one] using e
  have high : k≤s := by dsimp [s,n] at *; omega
  have sa : u s=v s := (many pu j n).trans (a.trans (many pv j n).symm)
  have sb : u (s+1)=v (s+1) := by
    have t : s+1=(j+1)+((n*p:Nat):Int) := by dsimp [s]; omega
    rw [t,many pu,many pv,b]
  have prev:=(back same s sa sb (s-k).toNat).1
  rwa [show s-(((s-k).toNat:Nat):Int)=k by omega] at prev

theorem no_shared_black {u v : Int → Bool} {p : Nat} (hp : 0<p) (pu : Per u p)
    (pv : Per v p) (same : ∀i,step u i=step v i) (ne : u≠v) (j : Int)
    (on : u j=true) : v j=false := by
  cases h : v j with
  | false => rfl
  | true =>
    have e:=same j
    unfold step at e
    rw [on,h] at e
    have left : u (j-1)=v (j-1) := xor_cancel _ _ true (by simpa using e)
    exfalso
    apply ne (eq_of_adjacent hp pu pv same (j-1) left ?_)
    rw [show j-1+1=j by omega,on,h]

theorem no_nearby_common_whites {u v : Int → Bool} {p : Nat}
    (hp : 0<p) (pu : Per u p) (pv : Per v p)
    (same : ∀i,step u i=step v i) (ne : u≠v) (j : Int) (off : WhiteAt u v j) :
    ¬WhiteAt u v (j+1) ∧ ¬WhiteAt u v (j+2) := by
  constructor
  · intro next
    exact ne (eq_of_adjacent hp pu pv same j (off.1.trans off.2.symm)
      (next.1.trans next.2.symm))
  · intro next
    have e:=same (j+1)
    unfold step at e
    rw [show j+1-1=j by omega,show j+1+1=j+2 by omega,off.1,off.2,next.1,next.2] at e
    have mid : u (j+1)=v (j+1) := by simpa using e
    exact ne (eq_of_adjacent hp pu pv same j (off.1.trans off.2.symm) mid)


def shifted (u : Int → Bool) (h : Int) := fun i => u (i+h)

theorem shifted_per {u : Int → Bool} {p : Nat} (pu : Per u p) (h : Int) :
    Per (shifted u h) p := by
  intro i
  unfold shifted
  rw [show i+(p:Int)+h=i+h+(p:Int) by omega,pu]

theorem output_shifted (u : Int → Bool) (h i : Int) :
    step (shifted u h) i=step u (i+h) := by
  unfold step shifted
  rw [show i-1+h=i+h-1 by omega,show i+1+h=i+h+1 by omega]

/-- At a genuine period drop, no antecedent black can coincide with its
half-period shift, while coincident white positions have spacing ≥3. -/
theorem dyadic_collision {u : Int → Bool} {p : Nat} (hp : 0<p)
    (period : Per u (2*p)) (drop : Per (step u) p) (fresh : u≠shifted u (p:Int))
    (j : Int) :
    (u j=true → u (j+(p:Int))=false) ∧
      (WhiteAt u (shifted u (p:Int)) j →
        ¬WhiteAt u (shifted u (p:Int)) (j+1) ∧ ¬WhiteAt u (shifted u (p:Int)) (j+2)) := by
  have same (i : Int) : step u i=step (shifted u (p:Int)) i := by
    rw [output_shifted,drop]
  exact ⟨no_shared_black (by omega) period (shifted_per period _) same fresh j,
    no_nearby_common_whites (by omega) period (shifted_per period _) same fresh j⟩

end Rule30Collision
#print axioms Rule30Collision.retreat
#print axioms Rule30Collision.eq_of_adjacent
#print axioms Rule30Collision.no_shared_black
#print axioms Rule30Collision.no_nearby_common_whites
#print axioms Rule30Collision.dyadic_collision

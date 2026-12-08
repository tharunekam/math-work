import SeventeenBox
namespace PentominoCyclicBound

structure Table where
  terminals : Nat
  depth : Nat
  roots : Array Nat
  nodes : Array Nat

def read (T : Table) (edge : Nat) : Nat → Nat → Nat
  | 0,q => q%T.terminals
  | fuel+1,q =>
    if q<T.terminals then q else
      let word := (T.nodes[q-T.terminals]?).getD 0
      let next := if edge.testBit (word%64) then word/67108864 else word/64%1048576
      read T edge fuel next

def charge (T : Table) (s edge : Nat) := read T edge T.depth ((T.roots[s]?).getD 0)

theorem read_lt (T : Table) (pos : 0<T.terminals) (e fuel q : Nat) : read T e fuel q<T.terminals := by
  induction fuel generalizing q with
  | zero => exact Nat.mod_lt _ pos
  | succ k ih =>
    unfold read
    split
    · assumption
    · apply ih

theorem charge_lt (T : Table) (pos : 0<T.terminals) (s e : Nat) : charge T s e<T.terminals :=
  read_lt T pos e T.depth _

def check (T : Table) (scale target lo hi side k h v : Nat) :=
  let i := (side+1)%4
  let w := if i<2 then lo else hi
  let incoming := if side%2=0 then v else h
  let outgoing := if side%2=0 then h else v
  decide (target + charge T side incoming ≤ scale*k + charge T i (PentominoSeventeen.Box.mate w outgoing))

theorem high {T : Table} {scale target lo hi s k h v : Nat} (pos : 0<T.terminals)
    (enough : target+T.terminals≤scale*k+1) : check T scale target lo hi s k h v=true := by
  unfold check
  apply decide_eq_true
  have upper := charge_lt T pos s (if s%2=0 then v else h)
  omega

theorem total {t a b c d u v w x : Nat}
    (nw : t+u≤a+v) (ne : t+v≤b+w) (se : t+w≤c+x) (sw : t+x≤d+u) :
    4*t≤a+b+c+d := by omega

end PentominoCyclicBound
#print axioms PentominoCyclicBound.charge_lt
#print axioms PentominoCyclicBound.total

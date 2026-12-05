import FaceHalfBasis
import Init.Data.Fin.Basic

namespace VegaThreePentagons
open VegaFaceHalves
noncomputable section

def four {T : Type} (a b c d : T) : Fin 4 → T :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

structure Simplex (cap : Fin 4 → Atom) where
  point : Fin 4 → Point
  fit : ∀ i, fits (cap i) (point i) = true
  bound : ∀ i j, checkPair (point i, point j) = true

def directCaps (a b c : Nat) : Fin 4 → Atom :=
  four .uniform (.cycle a) (.cycle b) (.cycle c)

def midCaps (corner kept i j : Nat) : Fin 4 → Atom :=
  four .uniform (.cycle corner) (.cycle kept) (.middle i j)

inductive Cover (a b c : Nat) : Type where
  | direct (t : Simplex (directCaps a b c))
  | splitAB (left : Simplex (midCaps a c a b)) (right : Simplex (midCaps b c a b))
  | splitAC (left : Simplex (midCaps a b a c)) (right : Simplex (midCaps c b a c))
  | splitBC (left : Simplex (midCaps b a b c)) (right : Simplex (midCaps c a b c))

private theorem at_four {P : Fin 4 → Prop}
    (a : P 0) (b : P 1) (c : P 2) (d : P 3) : ∀ i, P i :=
  Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))

/-- Ten checked unordered pairs supply all sixteen ordered bounds. -/
def ofChecked {a b c d : Atom} {p q r s : Point}
    (fp : fits a p = true) (fq : fits b q = true)
    (fr : fits c r = true) (fs : fits d s = true)
    (pp : checkPair (p,p) = true) (pq : checkPair (p,q) = true)
    (pr : checkPair (p,r) = true) (ps : checkPair (p,s) = true)
    (qq : checkPair (q,q) = true) (qr : checkPair (q,r) = true)
    (qs : checkPair (q,s) = true) (rr : checkPair (r,r) = true)
    (rs : checkPair (r,s) = true) (ss : checkPair (s,s) = true) :
    Simplex (four a b c d) where
  point := four p q r s
  fit := at_four fp fq fr fs
  bound := at_four (at_four pp pq pr ps)
    (at_four (reverse_pair pq) qq qr qs)
    (at_four (reverse_pair pr) (reverse_pair qr) rr rs)
    (at_four (reverse_pair ps) (reverse_pair qs) (reverse_pair rs) ss)

end
end VegaThreePentagons
#print axioms VegaThreePentagons.ofChecked

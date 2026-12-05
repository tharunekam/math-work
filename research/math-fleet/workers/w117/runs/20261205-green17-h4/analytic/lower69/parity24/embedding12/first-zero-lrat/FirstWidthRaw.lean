import FirstZeroRaw

namespace Green17FirstZero

def geometricAt (width m : Nat) (p : Bool) : List Clause :=
  (List.range ((width-1)/m)).flatMap fun q =>
    (List.range (width-m*(q+1))).map fun a =>
      (List.range (m+1)).map fun j => (.cell (a+j*(q+1)),p)

def prefixAt (width : Nat) : List Clause :=
  (List.range width).flatMap fun i => (List.range 13).flatMap fun k => transition (i+1) (k+1)

def endsAt (width : Nat) : List Clause :=
  [[pos .top],[neg .bot],[neg (.count width 13)],[pos (.cell 0)],[pos (.cell 1)]]

def rowsAt (width : Nat) : List Clause :=
  geometricAt width 2 false ++ geometricAt width 16 true ++ prefixAt width ++ endsAt width

def sourceAt (width : Nat) : Std.Sat.CNF Nat :=
  ⟨(((rowsAt width).map encode).filter keep).toArray⟩

end Green17FirstZero

module
prelude
public import Init.Prelude
public section
namespace Erdos132.PaletteFiniteCore

def all (f : Bool → Bool) : Bool := Bool.and (f Bool.false) (f Bool.true)
def eqB (a b : Bool) : Bool := match a with
  | Bool.false => Bool.not b
  | Bool.true => b

def five (a b c d e : Bool) : Bool :=
  (Bool.or (Bool.and (eqB a b) (eqB a c)) (Bool.or (Bool.and (eqB a b) (eqB a d)) (Bool.or (Bool.and (eqB a b) (eqB a e)) (Bool.or (Bool.and (eqB a c) (eqB a d)) (Bool.or (Bool.and (eqB a c) (eqB a e)) (Bool.or (Bool.and (eqB a d) (eqB a e)) (Bool.or (Bool.and (eqB b c) (eqB b d)) (Bool.or (Bool.and (eqB b c) (eqB b e)) (Bool.or (Bool.and (eqB b d) (eqB b e)) (Bool.and (eqB c d) (eqB c e)))))))))))

theorem five_table : Eq (all (fun a => (all (fun b => (all (fun c => (all (fun d => (all (fun e => (five a b c d e))))))))))) Bool.true := Eq.refl Bool.true

def cross (r a b c d : Bool) : Bool :=
  Bool.or (Bool.not (Bool.and (Bool.or (eqB a r) (eqB c r)) (Bool.and (Bool.or (eqB b r) (eqB d r)) (Bool.and (Bool.or (eqB a (Bool.not r)) (eqB b (Bool.not r))) (Bool.or (eqB c (Bool.not r)) (eqB d (Bool.not r)))))))
    (Bool.and (Bool.or (eqB a (Bool.not r)) (eqB c (Bool.not r))) (Bool.or (eqB b (Bool.not r)) (eqB d (Bool.not r))))

theorem cross_table : Eq (all (fun r => (all (fun a => (all (fun b => (all (fun c => (all (fun d => (cross r a b c d))))))))))) Bool.true := Eq.refl Bool.true

end Erdos132.PaletteFiniteCore
#print axioms Erdos132.PaletteFiniteCore.five_table
#print axioms Erdos132.PaletteFiniteCore.cross_table

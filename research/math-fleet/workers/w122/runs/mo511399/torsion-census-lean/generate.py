"""Emit Lean code containing plain integer witnesses; the kernel checks every one."""
from pathlib import Path
import sympy as sp
D=Path(__file__).resolve().parent
c=sp.Symbol('c')
def coefficients(a,b,x):
    A=a*b*c;B=a*b+(a+b)*c;C=a+b+c
    F=A*x**3+B*x*x+C*x+1
    N=A**2*x**4-2*A*C*x*x-8*A*x+C**2-4*B
    D=4*A*F
    yield '6',3*A**2*N**4+4*A*B*N**3*D+6*A*C*N**2*D**2+12*A*N*D**3+(4*B-C**2)*D**4
    for name,i,j,k in [('8a',a,b,c),('8b',b,a,c),('8c',c,a,b)]:
        yield name,A*N**2+2*j*k*N*D+(j+k-i)*D**2

def witnesses():
    for a in range(1,7):
        for b in range(a+1,100):
            for x in range(1,5):
                h=a*b*x-b-2*a
                if h>0 and h*h>=16*a*b:
                    continue
                for label,p in coefficients(a,b,x):
                    d,factors=sp.Poly(p,c).factor_list()
                    cert=[]
                    for f,n in factors:
                        v=list(map(int,reversed(f.all_coeffs())))
                        m=0
                        if f.degree()>1:
                            m=next(prime for prime in sp.primerange(2,10000)
                                    if all(int(f.eval(r))%prime for r in range(prime)))
                        cert.extend([(v,m)]*n)
                    yield a,b,x,label,int(d),cert
data=list(witnesses())
def factor(f):
    v,m=f
    return '⟨['+','.join(map(str,v))+'],'+str(m)+'⟩'
def emit(s):
    a,b,x,k,c,fs=s
    return f'⟨{a},{b},{x},{["6","8a","8b","8c"].index(k)},{c},['+','.join(map(factor,fs))+']⟩'
batches=[data[i:i+48] for i in range(0,len(data),48)]
for i,ss in enumerate(batches):
    name=f'chunk{i:02}'
    s='import Cert\n\nnamespace MO511399.Census\nset_option maxRecDepth 10000\nset_option maxHeartbeats 0\n\n'
    if i in (7,10,11,12,13,14,15):
        groups=[ss[j:j+6] for j in range(0,len(ss),6)]
        names=[]
        for j,g in enumerate(groups):
            part=f'{name}_{j}'
            names.append(part)
            s+=f'def {part} : List Row := [\n'+',\n'.join('  '+emit(q) for q in g)+']\n'
            s+=f'theorem {part}_checked : {part}.all checkRow=true := by decide\n\n'
        s+=f'def {name} := '+' ++ '.join(names)+'\n'
        s+=f'theorem {name}_checked : {name}.all checkRow=true := by\n'
        s+='  simp only ['+name+',List.all_append,'+','.join(n+'_checked' for n in names)+'] <;> rfl\n'
    else:
        s+=f'def {name} : List Row := [\n'+',\n'.join('  '+emit(q) for q in ss)+']\n\n'
        s+=f'theorem {name}_checked : {name}.all checkRow=true := by decide\n'
    s+='end MO511399.Census\n'
    (D/f'Chunk{i:02}.lean').write_text(s)
cs=[f'chunk{i:02}' for i in range(len(batches))]
imports='\n'.join(f'import Chunk{i:02}' for i in range(len(cs)))
source='import Cutoff\n'+imports+'''

namespace MO511399.Census
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def allRows := '''+' ++ '.join(cs)+'''

def coord (s : Row) : Nat × Nat × Nat × Nat := (s.a,s.b,s.x,s.o)
def admissible (a b x : Nat) : Bool :=
  let h : Int := (a:Int)*b*x-b-2*a
  0<a && a<b && 0<x && (h≤0 || h*h<16*(a:Int)*b)
def triples : List (Nat × Nat × Nat) := (List.range 7).flatMap fun a =>
  (List.range 100).flatMap fun b =>
    ((List.range 5).filter fun x => admissible a b x).map fun x => (a,b,x)
def keys : List (Nat × Nat × Nat × Nat) := triples.flatMap fun (a,b,x) =>
  (List.range 4).map fun o => (a,b,x,o)

theorem count_triples : triples.length=187 := by decide
theorem cover : allRows.map coord=keys := by decide
theorem checked : allRows.all checkRow=true := by
  simp only [allRows,List.all_append,'''+','.join(c+'_checked' for c in cs)+'''] <;> rfl

theorem exhaustive (a b x o c : Nat) (ha : a<7) (hb : b<100) (hx : x<5)
    (ho : o<4) (ht : admissible a b x=true) (hc : b<c)
    (h : evalE (c:Int) (expr a b x o)=0) : exception a b x o c := by
  have hm : (a,b,x) ∈ triples := by
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr ha,List.mem_flatMap.mpr ?_⟩
    refine ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ?_⟩
    exact ⟨x,List.mem_filter.mpr ⟨List.mem_range.mpr hx,ht⟩,rfl⟩
  have hk : (a,b,x,o)∈keys :=
    List.mem_flatMap.mpr ⟨(a,b,x),hm,List.mem_map.mpr ⟨o,List.mem_range.mpr ho,rfl⟩⟩
  rw [← cover] at hk
  obtain ⟨s,hmem,heq⟩ := List.mem_map.mp hk
  have hh := List.all_eq_true.mp checked s hmem
  obtain ⟨a',b',x',o',d,fs⟩ := s
  simp [coord] at heq
  rcases heq with ⟨rfl,rfl,rfl,rfl⟩
  exact row_sound _ c hc hh h


theorem exhaustive_under_pruning (a b x o c : Nat) (hb : b<100) (ho : o<4)
    (ht : admissible a b x=true) (hc : b<c)
    (h : evalE (c:Int) (expr a b x o)=0) : exception a b x o c := by
  have h' := ht
  simp only [admissible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h'
  obtain ⟨⟨⟨ha,hab⟩,hx⟩,hgap⟩ := h'
  have cut := cutoff (a := (a:Int)) (b := (b:Int)) (x := (x:Int))
    (by omega) (by omega) (by omega) (by grind)
  exact exhaustive a b x o c (by omega) hb (by omega) ho ht hc h


theorem positive_controls :
    evalE 9 (expr 1 4 1 0)=0 ∧ evalE 35 (expr 3 8 1 3)=0 ∧
    (1*1+1)*(4*1+1)*(9*1+1)=(10:Nat)^2 ∧
    (3*1+1)*(8*1+1)*(35*1+1)=(36:Nat)^2 := by decide

theorem complete_root_list (a b x o c : Nat) (hb : b<100) (ho : o<4)
    (ht : admissible a b x=true) (hc : b<c) :
    evalE (c:Int) (expr a b x o)=0 ↔ exception a b x o c := by
  constructor
  · exact exhaustive_under_pruning a b x o c hb ho ht hc
  · intro h
    obtain h | h := h
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact positive_controls.1
    · rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact positive_controls.2.1

#print axioms complete_root_list
#print axioms positive_controls

#print axioms exhaustive_under_pruning

#print axioms exhaustive
end MO511399.Census
'''
(D/'Census.lean').write_text(source)

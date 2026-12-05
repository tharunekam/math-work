"""Factor sorted finite-set triple membership without generating n^3 simultaneous tactics branches."""
from itertools import combinations
import re
HELPERS = """
private abbrev Row (g : Coloring) (t : Bool) (a : Point) (s : Finset Point) : Prop :=
  ∀ y ∈ s, ∀ z ∈ s, y < z → g a y z = t

private theorem all_single {p : Point → Prop} {a : Point} (h : p a) :
    ∀ u ∈ ({a} : Finset Point), p u := by
  intro u hu
  rw [Finset.mem_singleton] at hu
  exact hu.symm ▸ h

private theorem all_cons {p : Point → Prop} {a : Point} {s : Finset Point}
    (ha : p a) (hs : ∀ u ∈ s, p u) : ∀ u ∈ insert a s, p u := by
  intro u hu
  rcases Finset.mem_insert.mp hu with e | mem
  · exact e.symm ▸ ha
  · exact hs u mem

private theorem row_single {g : Coloring} {t : Bool} {a b : Point} : Row g t a {b} := by
  intro y hy z hz yz
  rw [Finset.mem_singleton] at hy hz
  exact False.elim ((ne_of_lt yz) (hy.trans hz.symm))

private theorem on_single {g : Coloring} {t : Bool} {a : Point} : On g t {a} := by
  intro x hx y hy z hz xy yz
  rw [Finset.mem_singleton] at hx hy
  exact False.elim ((ne_of_lt xy) (hx.trans hy.symm))

private theorem row_cons {g : Coloring} {t : Bool} {a b : Point} {s : Finset Point}
    (low : ∀ z ∈ s, b < z) (values : ∀ z ∈ s, g a b z = t) (tail : Row g t a s) :
    Row g t a (insert b s) := by
  intro y hy z hz yz
  rcases Finset.mem_insert.mp hy with ey | ys
  · subst y
    exact values z ((Finset.mem_insert.mp hz).resolve_left (ne_of_gt yz))
  · have nz : z ≠ b := (ne_of_gt ((low y ys).trans yz))
    exact tail y ys z ((Finset.mem_insert.mp hz).resolve_left nz) yz

private theorem on_cons {g : Coloring} {t : Bool} {a : Point} {s : Finset Point}
    (low : ∀ z ∈ s, a < z) (row : Row g t a s) (tail : On g t s) : On g t (insert a s) := by
  intro x hx y hy z hz xy yz
  rcases Finset.mem_insert.mp hx with ex | xs
  · subst x
    exact row y ((Finset.mem_insert.mp hy).resolve_left (ne_of_gt xy))
      z ((Finset.mem_insert.mp hz).resolve_left (ne_of_gt (xy.trans yz))) yz
  · have ay := (low x xs).trans xy
    exact tail x xs y ((Finset.mem_insert.mp hy).resolve_left (ne_of_gt ay))
      z ((Finset.mem_insert.mp hz).resolve_left (ne_of_gt (ay.trans yz))) xy yz
"""
def fact(a,b):
 if ord(b)==ord(a)+1:return a+b
 k=chr(ord(b)-1);return '('+fact(a,k)+'.trans '+k+b+')'
def all_terms(values):
 if len(values)==1:return '(all_single '+values[0]+')'
 return '(all_cons '+values[0]+' '+all_terms(values[1:])+')'
def rewrite(header):
 ins=header.index('private theorem spread');header=header[:ins]+HELPERS+'\n'+header[ins:]
 for n in range(3,7):
  ps='abcdef'[:n];section=header.index('private theorem on'+str(n));a=header.index('  have naa :',section)
  m=re.search(r'(?m)^private theorem card\d|^private abbrev Mono|\Z',header[a:]);b=a+m.start();lines=[]
  def set_(tail):return '{'+','.join(tail)+'}'
  for i in range(n-2,-1,-1):
   tail=ps[i+1:];x=ps[i]
   lines.append('  have low'+x+' : ∀ z ∈ ('+set_(tail)+' : Finset Point), '+x+' < z := '+all_terms([fact(x,z) for z in tail]))
  suffix='on_single'
  for i in range(n-2,-1,-1):
   x=ps[i];row='row_single'
   for j in range(n-2,i,-1):
    y=ps[j];ys=ps[j+1:];row='(row_cons low'+y+' '+all_terms(['s'+x+y+z for z in ys])+' '+row+')'
   lines.append('  have row'+x+' : Row g t '+x+' '+set_(ps[i+1:])+' := '+row)
   result='on_cons low'+x+' row'+x+' '+suffix
   if i==0:lines.append('  exact '+result)
   else:
    suffix='on'+x;lines.append('  have '+suffix+' : On g t '+set_(ps[i:])+' := '+result)
  header=header[:a]+'\n'.join(lines)+'\n\n'+header[b:]
 return header


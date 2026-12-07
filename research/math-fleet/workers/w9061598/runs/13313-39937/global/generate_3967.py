from pathlib import Path
from fractions import Fraction as F
from itertools import product,combinations
from functools import lru_cache
from math import ceil
import json,sympy as sp
dest=Path(__file__).resolve().parent
T=3968;C=2**26;D=10**15
B=[31,223,607];A=[13313,39937]
P62=93461639715357977769163558199606896584051237541638188580280321
reject={}
def possible(q):
 if sp.isprime(q):return True
 if q not in reject:
  f=int(next(iter(sp.factorint(q)))); assert 1<f<q and q%f==0;reject[q]=f
 return False
def up(n,d):return (n+d-1)//d
def full(q):return up(D*(2*q-1),q*(q-1))
@lru_cache(maxsize=None)
def mass(q,depth):
 if depth==0:return full(q)
 choices=[full(62*q-1)]
 for x in [2*q-1,8*q-1,32*q-1]:
  if possible(x):choices.append(mass(x,depth-1))
 return up(D,q)+max(choices)
rows={t:[] for t in B};pure=[]
for b in range(8):
 d=1
 for i,r in enumerate(B):
  if b>>i&1:d*=r
 for a in (1,*A):
  for e in range(1,27):
   q=(2**e)*d*a-1
   if T<=q<C and q%3==1 and possible(q):
    if b==0:pure.append(q)
    else:
     for i,r in enumerate(B):
      if b>>i&1:rows[r].append(q)
for q in set(pure+sum(rows.values(),[])):mass(q,4)
wm={t:max([0]+[mass(q,4) for q in qs]) for t,qs in rows.items()};puremass=sum(mass(q,4) for q in pure)
def bounds(k,special=False):
 known=sum(F(1,p) for p in A);uk=F(2101,2097)/(F(13314,13311-k)*F(39938,39935-k))-1
 u=uk/(k+3);zfloor=ceil(k+2+1/u); amp=F(2*T-1,T-1)
 if special:
  un=(1+F(1,T))*(u/3+F(1,3*P62)+F(2,3)*(u/((1-known-u)*(1-known))-u))
 else:un=(1+F(1,T))*F(2,3)*u/((1-known-u)*(1-known))
 high=(1+F(1,T))*F(2,3)*known**2/(1-known)
 top=sum(max(wm[t],ceil(amp*D/min(C,2*t*zfloor-1))) for t in B)
 tail=amp*(F(4,C)+un+high)
 return dict(k=k,special=special,floor=zfloor,top=top,pure=puremass,tailScaled=ceil(tail*D),boundScaled=top+puremass+ceil(tail*D),R=str(u),tail=str(tail),upper=str((top+puremass)/F(D)+tail))
results=[bounds(5,True)]+[bounds(k) for k in range(6,17)]
assert all(x['boundScaled']*1_000_000<449*D for x in results)
def tree(v):
 if not v:return '.nil'
 n=len(v)//2;x,d=v[n];return f'(.node {x} {d} {tree(v[:n])} {tree(v[n+1:])})'
raw='''prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas
/-! Four-level simple-prime path bounds for @ApolloLaboratory's two-marked valuation-six branch. -/
namespace E1052Force3967
private inductive Reject where
  | nil
  | node (n divisor : Nat) (below above : Reject)
private def valid : Reject → Bool
  | .nil => true
  | .node x d l r => decide (1 < d ∧ d < x ∧ x%d = 0) && valid l && valid r
private def rejected : Reject → Nat → Bool
  | .nil, _ => false
  | .node x _ l r, n =>
    if n < x then rejected l n else if x < n then rejected r n else true
private theorem genuine (t : Reject) (h : valid t = true) (n : Nat) (hn : rejected t n = true) :
    ∃ d, 1 < d ∧ d < n ∧ n%d = 0 := by
  induction t with
  | nil => simp [rejected] at hn
  | node x d l r il ir =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases lt : n < x
    · exact il h.1.2 (by simpa [rejected,lt] using hn)
    by_cases gt : x < n
    · exact ir h.2 (by simpa [rejected,lt,gt] using hn)
    have eq : x = n := by omega
    exact ⟨d,eq ▸ h.1.1⟩
private def table : Reject := TABLE
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem table_good : valid table = true := by decide +kernel

def primePass (p : Nat) : Bool := !rejected table p
theorem false_has_divisor {p : Nat} (h : primePass p = false) :
    ∃ d, 1 < d ∧ d < p ∧ p%d = 0 := by
  apply genuine table table_good p
  simpa [primePass] using h

private def scale : Nat := 1000000000000000
private def threshold : Nat := 3968
private def cutoff : Nat := 2^26
private def ceilDiv (n d : Nat) := (n+d-1)/d
private def full (q : Nat) := ceilDiv (scale*(2*q-1)) (q*(q-1))
private def mass : Nat → Nat → Nat
  | 0, q => full q
  | d+1, q => ceilDiv scale q +
      [2*q-1,8*q-1,32*q-1].foldl
        (fun best x => if primePass x then max best (mass d x) else best) (full (62*q-1))
private def cells (m : Nat) : List Nat :=
  (List.range 26).foldl (fun acc j =>
    let n := 2^(j+1)*m-1
    if threshold ≤ n ∧ n < cutoff ∧ n%3 = 1 ∧ primePass n = true then n::acc else acc) []
private def rootMass (m : Nat) : Nat :=
  (cells m).foldl (fun a q => a+mass 4 q) 0
private def topMass (labels : List Nat) : Nat :=
  labels.foldl (fun x d => [1,13313,39937].foldl (fun y m =>
    (cells (d*m)).foldl (fun a q => max a (mass 4 q)) y) x) 0
private def pureMass : Nat := [1,13313,39937].foldl (fun s m => s+rootMass m) 0
private def small31 := topMass [31,31*223,31*607,31*223*607]
private def small223 := topMass [223,31*223,223*607,31*223*607]
private def small607 := topMass [607,31*607,223*607,31*223*607]
'''
raw=raw.replace('TABLE',tree(sorted(reject.items())))
for n,v in [('pureMass',puremass),('small31',wm[31]),('small223',wm[223]),('small607',wm[607])]:
 raw+=f'set_option maxHeartbeats 0 in\nset_option maxRecDepth 20000 in\ntheorem {n}_verified : {n} = {v} := by decide +kernel\n'
raw+='\n#print axioms false_has_divisor\n#print axioms pureMass_verified\n#print axioms small31_verified\n#print axioms small223_verified\n#print axioms small607_verified\nend E1052Force3967\n'
(dest/'SeedMass3967.lean').write_text(raw)
(dest/'force-3967.json').write_text(json.dumps({'scale':D,'threshold':T,'largeCutoff':C,'rejectionCertificateSize':len(reject),'individualPureRoots':sorted(pure),'pureScaled':puremass,'topBounds':wm,'knownTopRoots':{k:sorted(v) for k,v in rows.items()},'allCardinalityBounds':results,'specialFiveRequiresP62':str(P62),'method':'Exact fractions for algebraic tails; per-node ceiling at fixed positive scale for finite four-step paths. Each rejected putative prime has a checked proper divisor.'},indent=2)+'\n')
print('rejects',len(reject),'pure',puremass,'top',wm,'results',[(r['k'],r['boundScaled']) for r in results])

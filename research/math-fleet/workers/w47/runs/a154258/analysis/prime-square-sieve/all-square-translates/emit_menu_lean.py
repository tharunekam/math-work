"""Emit exact kernel certificates for one whole prime-square shell from a verified prime menu."""
import argparse,gzip,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('menus',type=Path);p.add_argument('certificate',type=Path)
p.add_argument('root',type=int);p.add_argument('out',type=Path);args=p.parse_args()
m=args.root;out=args.out;out.mkdir(exist_ok=True,parents=True)
ds=next(v[1:] for v in (list(map(int,l.split())) for l in args.menus.read_text().splitlines()) if v[0]==m)
menu=[m*m-d for d in ds]
f=[0,1]
while f[-1]<(m+1)**2:f.append(sum(f[-2:]))
a=next(i for i,x in enumerate(f) if x>2*m);b=next(i for i,y in enumerate(f) if y*y>2*m)
possible={}
for i,x in enumerate(f[2:],2):
    for j,y in enumerate(f[2:],2):
        if x%2 or y%2:possible.setdefault(x+y*y,(i,j))
cells=[]
for i in range(a):
    for j in range(b):
        h=f[i]+f[j]**2
        if i<2 or j<2 or h>2*m or not(f[i]%2 or f[j]%2):cells.append((0,0));continue
        cells.append(next(possible[h+d] for d in ds if h+d in possible))
tag='SunMenu'+str(m);ns='SunA154258.Shell'+str(m)
head='module\nprelude\npublic import FiniteSunMenu\n@[expose] public section\nnamespace '+ns+'\nopen SunA154258.FiniteMenu\nopen SunA154258.FiniteUpper\n'
def save(n,s):
    (out/(n+'.lean')).write_text(s)
def close(s):return s+'\nend '+ns+'\n'
save(tag+'Data',close(head+'\ndef primes : List Nat := ['+', '.join(map(str,menu))+']\n\ndef indices : Array (Nat × Nat) := #[\n    '+',\n    '.join(', '.join(f'({s},{t})' for s,t in cells[i*b:(i+1)*b]) for i in range(a))+']\n'))
rows=[]
for i in range(a):
    name=tag+f'Row{i:02d}';rows.append(name)
    save(name,close(head.replace('public import FiniteSunMenu','public import '+tag+'Data')+
          f'\nset_option maxRecDepth 16000\nset_option maxHeartbeats 12000000\n\ntheorem row{i} : ∀ j : Fin {b}, SunA154258.FiniteMenu.check {m} {b} primes indices {i} j.val = true := by decide +kernel\n'))
def tree(l,h,space):
    if h==l+1:return [space+f'have eq : i.val = {l} := by omega',space+'rw [eq]',space+f'exact row{l} j']
    mid=(l+h)//2
    return [space+f'by_cases c{mid} : i.val < {mid}',space+'·']+tree(l,mid,space+'  ')+[space+'·']+tree(mid,h,space+'  ')
s=head.replace('public import FiniteSunMenu','\n'.join('public import '+n for n in rows))
s+=f'''\nprivate theorem grid : ∀ i : Fin {a}, ∀ j : Fin {b}, SunA154258.FiniteMenu.check {m} {b} primes indices i.val j.val = true := by
  intro i j
  have top := i.isLt
'''+'\n'.join(tree(0,a,'  '))+f'''\n
theorem all_shifts (f : Nat → Nat) (z : f 0=0) (o : f 1=1)
    (rec : ∀ k, f (k+2) = f k + f (k+1)) (prime : Nat → Prop)
    (known : ∀ p, p∈primes → prime p) (i j : Nat) (hi : 1<i) (hj : 1<j)
    (parity : f i%2=1 ∨ f j%2=1) (bound : f i+(f j)^2≤2*{m}) :
    Below f prime {m} (f i+(f j)^2) :=
  shell f z o rec prime {m} {a} {b} primes indices known (by decide +kernel) (by decide +kernel)
    grid i j hi hj parity bound

#print axioms all_shifts\n'''
save(tag+'Coverage',close(s))
cert={}
with gzip.open(args.certificate,'rt') as stream:
    for l in stream:
        q,g,*factors=map(int,l.split());cert[q]=(g,factors)
closure=set()
def visit(q):
    if q in closure:return
    closure.add(q)
    if q>97:
        for t in cert[q][1]:visit(t)
for q in [m,*menu]:visit(q)
def tupleterm(xs):
    return xs[0] if len(xs)==1 else '⟨'+', '.join(xs)+'⟩'
s='import SquareCertificate\n\nnamespace '+ns+'\nopen SunA154258.SquareCertificate\nset_option maxRecDepth 16000\nset_option maxHeartbeats 12000000\n'
for q in sorted(closure):
    s+=f'\ntheorem prime_{q} : Nat.Prime {q} :=\n'
    if q<=97:s+='  by decide +kernel\n'
    else:
        g,factors=cert[q]
        s+=f'  certified {q} {g} {q.bit_length()} ['+', '.join(map(str,factors))+']\n    '+tupleterm(['prime_'+str(x) for x in factors])+' (by decide +kernel)\n'
save(tag+'Primes',close(s))
s='import '+tag+'Coverage\nimport '+tag+'Primes\n\nnamespace '+ns+'\nopen SunA154258.FiniteMenu\n\n'
s+=f'''/-- The registered prime-square exceptional clause at the first prime root above √(3·10¹²). -/
theorem registered_square_clause (n i j : ℕ) (_large : 450<n) (_mp : Nat.Prime {m})
    (cap : n<({m}+1)^2) (hi : 1<i) (hj : 1<j)
    (eligible : Odd (Nat.fib i) ∨ Odd (Nat.fib j))
    (eq : {m}^2 + Nat.fib i + (Nat.fib j)^2 = n) :
    ∃ r s t : ℕ, r≠{m}^2 ∧ 3≤r ∧ Odd r ∧ 1<s ∧ 1<t ∧
      (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ r+Nat.fib s+(Nat.fib t)^2=n ∧
      ∀ d : ℕ, 1<d → d<r → d∣r → {m}≤d := by
  have supply : Every Nat.Prime primes := {tupleterm(['prime_'+str(x) for x in menu]+['True.intro'])}
  have bound : Nat.fib i+(Nat.fib j)^2 ≤ 2*{m} := by omega
  obtain ⟨r,s,t,hp,hodd,hs,ht,par,hr,lt⟩ := all_shifts Nat.fib (by rfl) (by rfl)
    (fun k => by rw [Nat.fib_add_two] <;> omega) Nat.Prime (fun p hp => of_mem supply hp)
    i j hi hj (eligible.imp Nat.odd_iff.mp Nat.odd_iff.mp) bound
  refine ⟨r,s,t,by omega,by have h:=hp.two_le; omega,Nat.odd_iff.mpr hodd,hs,ht,
    par.imp Nat.odd_iff.mpr Nat.odd_iff.mpr,by omega,?_⟩
  intro d hd small dvd
  rcases (Nat.dvd_prime hp).mp dvd with bad|bad <;> omega

#print axioms registered_square_clause\n'''
save(tag+'Registered',close(s))
(out/(tag+'-plan.json')).write_text(json.dumps({'root':m,'ordinary_bound':a,'square_bound':b,'menu_size':len(menu),'prime_nodes':len(closure),'kernel_order':[tag+'Data',*rows,tag+'Coverage'],'mathlib_order':['PrattCore','SquareCertificate',tag+'Primes',tag+'Registered']},indent=2)+'\n')
print(m,a,b,len(menu),len(closure))

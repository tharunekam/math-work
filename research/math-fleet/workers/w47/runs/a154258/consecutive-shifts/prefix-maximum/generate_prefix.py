import json, sys
from pathlib import Path
from bisect import bisect_left
f=[0,1]
while len(f)<36:f.append(f[-1]+f[-2])
reps={f[s]+f[t]**2:(s,t) for s in range(2,33) for t in range(2,17) if s%3 or t%3}
points=sorted(reps)
ids={v:i for i,v in enumerate(points)}
props=[ids.get(f[s]+f[t]**2,0) for s in range(2,33) for t in range(2,17)]
rep=[f"({s},{t})" for s,t in (reps[x] for x in points)]
def lookup(name,typ,values):
    def body(lo,hi,indent):
        if hi-lo<=4:
            return ('match n%4 with\n'+''.join(' '*indent+f'| {j-lo} => {values[j]}\n' for j in range(lo,hi))+' '*indent+'| _ => '+str(values[lo]))
        mid=lo+4*((hi-lo+7)//8)
        return f'if n < {mid} then\n'+' '*(indent+2)+body(lo,mid,indent+2)+'\n'+' '*indent+'else\n'+' '*(indent+2)+body(mid,hi,indent+2)
    return f'def {name} (n : Nat) : {typ} :=\n  '+body(0,len(values),2)+'\n'
std='set_option maxRecDepth 20000\nset_option maxHeartbeats 0\nnamespace SunA154258.ConsecutiveShifts.PrefixRectangle\nopen SunA154258.HardRectangle\n'
def header(*deps):
    return 'module\nprelude\n'+''.join('public import '+d+'\n' for d in deps)+'@[expose] public section\n'+std
out=Path(sys.argv[1]);out.mkdir(parents=True,exist_ok=True)
def put(n,d): (out/(n+'.lean')).write_text(d+'\nend SunA154258.ConsecutiveShifts.PrefixRectangle\n')
b=header('ShiftDigits','Init.Data.List.Nat.Range','Init.Data.List.Lemmas','Init.ByCases')
b+='\n'.join([lookup('entry','Nat',points),lookup('indexOfPair','Nat',props),lookup('representative','Nat × Nat',rep)])
b+=r'''
def allowed (s t : Nat) : Bool := s%3 != 0 || t%3 != 0
def value (s t : Nat) : Nat := fastFib s + (fastFib t)^2

def testPair (i : Nat) : Bool :=
  let s := i/15+2
  let t := i%15+2
  let n := indexOfPair i
  !allowed s t || (n < 394 && entry n == value s t)

def testEntry (i : Nat) : Bool :=
  let (s,t) := representative i
  (2 ≤ s && s ≤ 32 && 2 ≤ t && t ≤ 16 && allowed s t && entry i == value s t)

def gapTest (i k : Nat) : Bool :=
  i+k ≥ 394 || entry (i+k) + 2 ≥ entry i + entry k

def certRow (i : Nat) : Bool :=
  testPair i && (i ≥ 394 || (testEntry i && (i == 393 || entry i < entry (i+1)) &&
    (List.range 48).all (gapTest i)))

def scan (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => scan lo n && certRow (lo+n)

theorem scan_at (lo n i : Nat) (range : lo ≤ i ∧ i < lo+n) (h : scan lo n = true) :
    certRow i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨pre,last⟩ := Bool.and_eq_true_iff.mp h
    exact if e : i=lo+n then by simpa [e] using last else ih (by omega) pre

theorem combine (lo n m : Nat) (a : scan lo n = true) (b : scan (lo+n) m = true) :
    scan lo (n+m) = true := by
  induction m with
  | zero => exact a
  | succ m ih =>
    obtain ⟨pre,last⟩ := Bool.and_eq_true_iff.mp b
    exact Bool.and_eq_true_iff.mpr ⟨ih pre,by simpa [Nat.add_assoc] using last⟩
'''
put('PrefixData',b)
order=['PrefixData']; blocks=[]
for lo in range(0,465,8):
    name=f'PrefixRow{lo:03d}'; n=min(8,465-lo); th=f'checked{lo:03d}'
    put(name,header('PrefixData')+f'theorem {th} : scan {lo} {n} = true := by decide +kernel\n#print axioms {th}\n')
    blocks.append((name,th,lo,n));order.append(name)
level=0
while len(blocks)>1:
    nxt=[]
    for i in range(0,len(blocks),8):
        group=blocks[i:i+8]; _,proof,lo,n=group[0]
        for _,more,sub,m in group[1:]:
            assert lo+n==sub
            proof=f'(combine {lo} {n} {m} {proof} {more})'; n+=m
        name=f'PrefixJoin{level}_{i:02d}';th=f'joined{level}_{i:02d}'
        put(name,header(*(x[0] for x in group))+f'theorem {th} : scan {lo} {n} = true := {proof}\n')
        order.append(name);nxt.append((name,th,lo,n))
    blocks=nxt;level+=1
name,th,lo,n=blocks[0]
put('PrefixAllRows',header(name)+f'theorem all_rows : ∀ i, i < 465 → certRow i = true := fun i hi => scan_at 0 465 i ⟨by omega,by omega⟩ {th}\n#print axioms all_rows\n')
order.append('PrefixAllRows')
(out/'build.txt').write_text('\n'.join(order)+'\n')

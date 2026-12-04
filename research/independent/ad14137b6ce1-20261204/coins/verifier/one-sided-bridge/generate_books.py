"""Propose compact universal certificates. Lean validates every proposed edge."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base.parents[1]/'joins'))
from audit_first_bridge import initial,capacity,hardest,digit,reaches_end

def encode(p):
    return sum(code<<(4*i) for i,code in enumerate(p))
def subset(a,b):
    return all(x<=y for x,y in zip(a,b))
def propose(m):
    layers=[];active=frozenset([initial(m)])
    stop=71 if m else 74
    for dep in range(2,stop):
        layers.append(active)
        inc=capacity(dep)-capacity(dep-1)
        active=hardest(digit(p,b,inc) for p in active for b in (0,1))
    # The cycle at 16 is proposed by pooling the full measured periodic phase.
    # After this step, neither the old antichain sweep nor its termination
    # is used by the Lean verification.
    folded={j:sorted(layers[j-1]) for j in range(1,16)}
    for j in range(16,19):
        folded[j]=sorted(hardest(p for i,L in enumerate(layers,1) if i>=16 and i%3==j%3 for p in L))
    rows={}
    for j,layer in folded.items():
        inc=capacity(j+1)-capacity(j);next_=folded[16 if j==18 else j+1]
        rs=[]
        for p in layer:
            both=[digit(p,b,inc) for b in (0,1)]
            assert reaches_end(both[1])
            a,b=[next(i for i,nxt in enumerate(next_) if subset(nxt,q)) for q in both]
            assert max(a,b)<256
            rs.append((encode(p)<<16)+(b<<8)+a)
        rows[j]=rs
    return rows

def make(m):
    name='Merged' if m else 'Unmerged'; flag=str(bool(m)).lower()
    rows=propose(m)
    out=['import OneSidedMachine','', 'set_option maxRecDepth 100000','set_option maxHeartbeats 0','',
         f'namespace IndependentCoins489584.OneSided.{name}','']
    for j,rs in rows.items():
        out.append(f'private def rows{j:02d} : List ℕ := [')
        for i in range(0,len(rs),4):
            out.append('  '+', '.join(hex(x) for x in rs[i:i+4])+(',' if i+4<len(rs) else ''))
        out+= [']','']
    out+=['private def layer : ℕ → List ℕ']
    out += [f'  | {j} => rows{j:02d}' for j in rows]+['  | _ => []','']
    for j in rows:
        k=16 if j==18 else j+1
        out+=[f'private theorem ok{j:02d} : checkLayer rows{j:02d} rows{k:02d} (increment {j}) = true := by',
              '  decide +kernel','']
    out += [f'def book : Book {flag} where','  layer := layer',
            f'  initial := ⟨{hex(rows[1][0])}, by decide, by decide⟩','  checked := by','    intro j hj lo','    interval_cases j']
    out += [f'    · exact ok{j:02d}' for j in rows]
    out += ['',f'end IndependentCoins489584.OneSided.{name}','',f'#print axioms IndependentCoins489584.OneSided.{name}.book','']
    file=base/('OneSided'+name+'.lean')
    file.write_text('\n'.join(out))
    print(name,sum(map(len,rows.values())),'rows',file.stat().st_size,'bytes')

if __name__=='__main__':make(False);make(True)

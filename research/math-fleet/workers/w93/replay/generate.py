"""Generate a pure Lean refutation from the dependency-closed positive-hint LRAT trace."""
from pathlib import Path
import sys
from trim import trim_lrat
from math import ceil

ALPHABET = ''.join(chr(i) for i in range(33,121) if i not in (34,39,92))
assert len(ALPHABET)==85

def row_string(values,width):
    x=1
    for v in reversed(values):
        assert 0<=v<2**width
        x=(x<<width)+v
    chars=[]
    while x:
        x,d=divmod(x,85)
        chars.append(ALPHABET[d])
    return ''.join(reversed(chars))

def out_pages(f,name,vals,typ='String',group=32):
    for start in range(0,len(vals),group):
        text=','.join(vals[start:start+group])
        print(f'def {name}{start//group} : Array {typ} := #[{text}]',file=f)
    def select(lo,hi):
        if hi-lo==1:
            return f'{name}{lo}'
        mid=(lo+hi)//2
        return f'(if i < {mid*group} then {select(lo,mid)} else {select(mid,hi)})'
    selector=select(0,ceil(len(vals)/group))
    print(f'def {name}Read (i : Nat) : String := ({selector}).getD (i % {group}) ""',file=f)

PREAMBLE = """
namespace W93Proof

def digit (c : UInt8) : Nat :=
  let n := c.toNat
  n - 33 - (if 34 < n then 1 else 0) - (if 39 < n then 1 else 0) - (if 92 < n then 1 else 0)

def unpack (radix : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => x % radix :: unpack radix n (x / radix)

def decode (width : Nat) (s : String) : List Nat :=
  let x := s.toByteArray.data.foldl (fun n c => n * 85 + digit c) 0
  unpack (2 ^ width) (x.log2 / width) x

def readPage (table : Array (Array String)) (i : Nat) : String :=
  (table.getD (i / 64) #[]).getD (i % 64) ""

def opp (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1
"""

def generate(path,dest,limit=None):
    var,rows,base,proof=trim_lrat(path)
    orig=base+[i for i,_,_ in proof]
    remap={v:i for i,v in enumerate(orig)}
    clauses=[rows[i-1][1] for i in base]+[c for _,c,_ in proof]
    used=sorted({abs(l) for c in clauses for l in c})
    dense={v:i for i,v in enumerate(used)}
    nums=[[2*dense[abs(l)]+int(l>0) for l in c] for c in clauses]
    hints=[[remap[j] for j in h] for _,_,h in proof]
    lw=(2*len(used)-1).bit_length()
    hw=(len(orig)-1).bit_length()
    with Path(dest).open('w') as f:
        out=lambda s: print(s,file=f)
        out('import Rup')
        out(PREAMBLE)
        for name,words,width in [('lit', nums,lw),('reason', hints,hw)]:
            out_pages(f,name,['"'+row_string(w,width)+'"' for w in words])
        out(f'def db (i : Nat) := decode {lw} (litRead i)')
        out(f'def hints (i : Nat) := decode {hw} (reasonRead (i - {len(base)}))')
        out('def rowOK (i : Nat) : Bool := W93Rup.run db opp i ((db i).foldl W93Rup.mark 0) (hints i)')
        out('def rangeOK (start len : Nat) := (List.range len).all fun t => rowOK (start + t)')
        out('def Slice (start stop : Nat) := ∀ i, start ≤ i → i < stop → rowOK i = true')
        out('theorem sliceOfCheck {start n : Nat} (h : rangeOK start n = true) : Slice start (start+n) := by')
        out('  intro i hlo hhi')
        out('  have hx : i - start ∈ List.range n := List.mem_range.mpr (by omega)')
        out('  have hy := List.all_eq_true.mp h (i-start) hx')
        out('  have he : start + (i - start) = i := by omega')
        out('  simpa only [he] using hy')
        out('theorem joinSlices {a b c : Nat} (p : Slice a b) (q : Slice b c) : Slice a c := by')
        out('  intro i ha hc; by_cases hb : i < b')
        out('  · exact p i ha hb')
        out('  · exact q i (Nat.le_of_not_lt hb) hc')
        end=len(orig) if limit is None else min(len(orig),len(base)+limit)
        nodes=[]
        for start in range(len(base),end,24):
            stop=min(start+24,end)
            out(f'set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ndef slice{start} : PLift (Slice {start} {stop}) := ⟨sliceOfCheck (n := {stop-start}) (by decide +kernel)⟩')
            nodes.append((start,stop,f'slice{start}.down'))
        while len(nodes)>1:
            nxt=[]
            for j in range(0,len(nodes),2):
                if j+1==len(nodes):
                    nxt.append(nodes[j]);break
                a,m,n1=nodes[j];m2,b,n2=nodes[j+1]; assert m==m2
                name=f'span{a}to{b}'
                out(f'theorem {name} : Slice {a} {b} := joinSlices {n1} {n2}')
                nxt.append((a,b,name))
            nodes=nxt
        if limit is None:
            out(f'theorem unsat (p : Nat → Prop) (hop : ∀ l, p l → ¬ p (opp l)) (inputs : ∀ j, j < {len(base)} → W93Rup.Satisfied p (db j)) : False := by')
            out(f'  have hx := W93Rup.replay (last := {len(orig)-1}) hop inputs (fun i lo hi => {nodes[0][2]} i lo (by omega)) {len(orig)-1} (by decide)')
            out(f'  have he : db {len(orig)-1} = [] := by decide +kernel')
            out('  rw [he] at hx')
            out('  obtain ⟨i,hi,_⟩ := hx; simp at hi')
        out('end W93Proof')
    print(len(base),len(proof),len(used),Path(dest).stat().st_size)
    return var,rows,base,proof,used

if __name__=='__main__':
    generate(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else None)

"""Generate a compact random-access Lean table; check every decoded edge.
The generated table is a research pilot, not a predecessor-coverage proof."""
import hashlib, json, pathlib, runpy, sys

packet = pathlib.Path(sys.argv[1])
out = pathlib.Path(sys.argv[2])
# Reuse the already independently verified exact decoder and class ordering.
saved = sys.argv
sys.argv = [str(pathlib.Path(__file__).with_name("terminal_audit.py")), str(packet)]
data = runpy.run_path(sys.argv[0])
sys.argv = saved
nodes, classes, keys = data["nodes"], data["classes"], data["keys"]

# Sixteen rows per block. Each occupied edge stores its child relative to the
# smallest child in the block, and its actual cost (four bits; all checked).
# Layout: width (5), child base (15), presence mask (64), packed wires.
size = 16
blocks=[]
for i in range(0,len(nodes),size):
    rows=nodes[i:i+size]
    nonzero=[v for row in rows for v in row if v]
    base=min((v//32 for v in nonzero),default=0)
    vals=[16*(v//32-base)+v%32 for v in nonzero]
    assert base<32768 and all(v%32<16 for v in nonzero)
    width=max(1,max(vals,default=0).bit_length())
    assert width<32
    mask=sum(1<<(4*j+d) for j,row in enumerate(rows) for d,v in enumerate(row) if v)
    payload=sum(v<<(width*j) for j,v in enumerate(vals))
    blocks.append(width | base<<5 | mask<<20 | payload<<84)

def lookup(n,d):
    z=blocks[n//16]
    width=z&31
    base=(z>>5)&32767
    mask=(z>>20)&((1<<64)-1)
    p=4*(n%16)+d
    if not (mask>>p)&1:
        return 0
    rank=(mask&((1<<p)-1)).bit_count()
    v=(z>>(84+width*rank))&((1<<width)-1)
    return 32*(base+v//16)+v%16

assert all(lookup(n,d)==v for n,row in enumerate(nodes) for d,v in enumerate(row))
# Each row stores the physical fixed two columns (2 bits each) and all four
# actual endpoint roots, in the same ordered class as the exact catalogue.
records=[(key[0][0],key[0][1],*row) for key,row in zip(keys,classes)]
assert len(records)==1180
# Roots are 20-bit wires, seam masks have two bits each. Pack into 84 bits.
assert all(0<=v<2**20 for row in classes for v in row)
packed=[f+4*g+sum(v<<(4+20*j) for j,v in enumerate(row)) for f,g,*row in records]
assert all((p&3,(p>>2)&3,*((p>>(4+20*j))&((1<<20)-1) for j in range(4)))==row
           for p,row in zip(packed,records))

def lean_array(name, vals, per_line=6):
    lines=[", ".join(hex(v) for v in vals[j:j+per_line]) for j in range(0,len(vals),per_line)]
    return "private def "+name+" : Array Nat := #[\n  "+",\n  ".join(lines)+"\n]\n"
# Separate manageable blocks of literal arrays: no giant nested constructor
# term, and the lookup evaluates only one small array.
pieces=[]
parts=[]
for off in range(0,len(blocks),128):
    name=f"block{off//128}"
    pieces.append(lean_array(name,blocks[off:off+128],2))
    parts.append(name)
pieces.append("private def blocks : Array (Array Nat) := #["+ ", ".join(parts)+"]\n")
pieces.append(lean_array("records",packed,6))
body="""import LowerEndpoint

set_option maxRecDepth 65536
set_option maxHeartbeats 50000000

namespace CapDP.LowerEndpoint.ActualM6
"""
body+="\n".join(pieces)
body+="""
def access (n d : Nat) : Nat :=
  let k := n/16
  let z := (blocks[k/128]?.getD #[])[k%128]?.getD 0
  let w := z%32
  let b := (z/32)%32768
  let m := (z >>> 20)%2^64
  let p := 4*(n%16)+d
  if d≥4 ∨ !m.testBit p then 0 else
    let rank := ((List.range p).filter (fun i => m.testBit i)).length
    let v := (z >>> (84+w*rank)) % 2^w
    32*(b+v/16)+v%16

def fixedDigit (p i : Nat) : D :=
  ⟨((p%4) >>> i)%2+2*((p/4) >>> i)%2, by omega⟩

def base (p : Nat) : List D :=
  (List.range 17).map (fixedDigit (p%16))

def roots (p : Nat) : ClassRoots :=
  ⟨(p >>> 4)%2^20,(p >>> 24)%2^20,(p >>> 44)%2^20,(p >>> 64)%2^20⟩

def checkIndex (i : Nat) : Bool :=
  let p := records[i]?.getD 0
  classCheck access (roots p) (base p) 8

"""
# Grouped checks permit independent kernel reductions and isolate performance.
for i in range(0,len(records),20):
    n=min(20,len(records)-i)
    body+=f"theorem checked{i//20} : ((List.range {n}).all fun j => checkIndex ({i}+j))=true := by decide\n"
body+="\nend CapDP.LowerEndpoint.ActualM6\n"
out.mkdir(parents=True,exist_ok=True)
dest=out/"LowerEndpointActualM6.lean"
dest.write_text(body)
receipt={"source_sha256":hashlib.sha256(dest.read_bytes()).hexdigest(),
         "source_bytes":dest.stat().st_size,"blocks":len(blocks),"edges":4*len(nodes),
         "nonzero_edges":sum(bool(v) for row in nodes for v in row),
         "class_checks":len(records),"groups":(len(records)+19)//20,
         "scope":"exact terminal data encoding and independent roundtrip; no predecessor coverage"}
assert receipt["source_bytes"]<=524288
(out/"endpoint-layout-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt,sort_keys=True))

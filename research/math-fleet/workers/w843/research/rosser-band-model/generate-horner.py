"""Generate the complete exact 25-bit Horner kernel certificate from original integer operations."""
from hashlib import sha256
import json
from pathlib import Path
import sys

LEVEL = 1229
UNIT = 2**25
SIZE = 2*(LEVEL+1)

def generate(out):
    base = Path(__file__).resolve().parent
    out.mkdir(parents=True, exist_ok=True)
    manifest=[]
    def write(name, code, decls):
        data=code.encode()
        (out/(name+".lean")).write_bytes(data)
        manifest.append({"name":name,"bytes":len(data),"sha256":sha256(data).hexdigest(),"declarations":decls})
    core=(base/"HornerCertificate.lean").read_text(encoding="utf-8")
    write("HornerCertificate",core,[line[14:] for line in core.splitlines() if line.startswith("#print axioms ")])
    chunks=[]
    start=3
    while start<=511:
        n=1 if start<16 else 4 if start<64 else 8
        chunks.append(list(range(start,min(start+n,512))))
        start+=n
    assert len(chunks)==81 and sum(chunks,[])==list(range(3,512))
    ns="Fleet687.Rosser.Horner"
    tables="#["+ ",".join(str(c).replace(" ","") for c in chunks)+"]"
    common="""import HornerCertificate

namespace Fleet687.Rosser.Horner

def groups : Array (List Nat) := GROUPS

def advance (i : Nat) (s : Array Nat) : Array Nat :=
  (groups[i]!).foldl (fun t j => band 1229 (2^25) j t) s

def staged : Nat → Array Nat
  | 0 => Array.replicate 2460 0
  | n+1 => advance n (staged n)

theorem block_order : (List.range 81).flatMap (fun i => groups[i]!) =
    (List.range 509).map (fun i => 3+i) := by decide +kernel

private theorem stage_fold (n : Nat) :
    staged n = (List.range n).foldl (fun s i => advance i s) (Array.replicate 2460 0) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [staged, ih, List.range_succ, List.foldl_append]

private theorem fuse (indices : List Nat) (s : Array Nat) :
    indices.foldl (fun t i => advance i t) s =
    (indices.flatMap (fun i => groups[i]!)).foldl (fun t j => band 1229 (2^25) j t) s := by
  induction indices generalizing s with
  | nil => rfl
  | cons i is ih =>
    simp only [List.foldl_cons,List.flatMap_cons,List.foldl_append]
    exact ih _

private theorem offsets (indices : List Nat) (s : Array Nat) :
    (indices.map (fun i => 3+i)).foldl (fun t j => band 1229 (2^25) j t) s =
      indices.foldl (fun t i => band 1229 (2^25) (3+i) t) s := by
  induction indices generalizing s with
  | nil => rfl
  | cons i is ih => exact ih _

theorem staged_eq_run : staged 81 = run 1229 511 3 25 := by
  have order := fuse (List.range 81) (Array.replicate 2460 0)
  rw [block_order] at order
  exact (stage_fold 81).trans (order.trans (offsets (List.range 509) (Array.replicate 2460 0)))

end Fleet687.Rosser.Horner

#print axioms Fleet687.Rosser.Horner.block_order
#print axioms Fleet687.Rosser.Horner.staged_eq_run
""".replace("GROUPS",tables)
    write("HornerSegments",common,[ns+".block_order",ns+".staged_eq_run"])
    independent=json.loads((base/"all-horner-rows.json").read_bytes())
    if independent["cells"] != SIZE*509 or len(independent["generated_lean_states"]) != 81:
        raise ValueError("incorrect independent Horner census")
    prev=[0]*SIZE
    edge_names=[]
    landmarks={}
    exact_steps=0
    for index,js in enumerate(chunks):
        for j in js:
            c,den=j+1,125*j
            row=[]
            for ix in range(SIZE):
                cost,parity=divmod(ix,2)
                threshold=5*LEVEL-12*c-5*cost
                first=max(1,threshold//(5*c)+1)
                first+=(parity+first)%2
                value=UNIT
                for k in range(first-1,-1,-1):
                    parent=2*min(LEVEL,cost+k*c)+(parity+k)%2
                    divisor=den*(k+1)
                    value=prev[parent]+(139*value+divisor-1)//divisor
                exact_steps+=first
                row.append((value*den+(den-139)-1)//(den-139))
            if {"band":j,"sha256":sha256(",".join(map(str,row)).encode("ascii")).hexdigest()} != independent["rows"][j-3]:
                raise ValueError(f"independent full table differs at band {j}")
            prev=row
            if j==3 or j==511 or j%32==0:
                landmarks[j]=[j,*map(str,(row[0],row[1],row[-2],row[-1]))]
        name=f"HornerState{index:03}"
        value="vec"+str(index)
        write(name, "import HornerSegments\nnamespace "+ns+"\ndef "+value+
              " : Array Nat := #["+ ",".join(map(str,prev))+"]\nend "+ns+"\n",[])
        binding=independent["generated_lean_states"][index]
        if (binding["module"],binding["ending_band"],binding["bytes"],binding["sha256"]) != (name,js[-1],manifest[-1]["bytes"],manifest[-1]["sha256"]):
            raise ValueError(f"independent generated Lean array source differs at {name}")
        edge=f"HornerEdge{index:03}"
        prior="HornerSegments" if index==0 else f"HornerState{index-1:03}"
        beginning="Array.replicate 2460 0" if index==0 else "vec"+str(index-1)
        stmt=f"theorem transition{index} : advance {index} ({beginning}) = {value} := by decide +kernel"
        write(edge,f"import {prior}\nimport {name}\nnamespace {ns}\nset_option maxHeartbeats 0 in\n"
              f"set_option maxRecDepth 1000000 in\n{stmt}\nend {ns}\n#print axioms {ns}.transition{index}\n",
              [ns+".transition"+str(index)])
        edge_names.append(edge)
    expected=json.loads((base/"independent-horner-25.json").read_bytes())
    if list(landmarks.values())!=expected["checkpoints"] or exact_steps!=6875558:
        raise ValueError("all original monotone integer checkpoints must reproduce")
    if prev[:2]!=[30358820,25214538] or 32*(UNIT-prev[0])-(UNIT+prev[1])!=43490614:
        raise ValueError("final original roots and exact margin differ")
    # Use the accepted predecessor equalities as proof terms. This prevents
    # rewriting tactics from trying to reduce a full transition a second time.
    chain=["  have answer0 : staged 1 = vec0 := transition0"]
    for i in range(1,len(chunks)):
        chain.append(f"  have answer{i} : staged {i+1} = vec{i} :=\n"
                     f"    (congrArg (advance {i}) answer{i-1}).trans transition{i}")
    final=("\n".join("import "+name for name in edge_names)+f"\nnamespace {ns}\n"+
        "theorem full_25_bits : roots 1229 511 3 25 = (30358820,25214538) := by\n"+"\n".join(chain)+
        f"\n  exact congrArg (fun t : Array Nat => (t[0]!,t[1]!)) (staged_eq_run.symm.trans answer{len(chunks)-1})\n"+
        f"end {ns}\n#print axioms {ns}.full_25_bits\n")
    write("HornerFull",final,[ns+".full_25_bits"])
    (out/"manifest.json").write_bytes((json.dumps(manifest,indent=2)+"\n").encode())
    print("HORNER_GENERATED",len(manifest),"modules",exact_steps,"nested operations",flush=True)

if __name__=="__main__":
    generate(Path(sys.argv[1]))

"""Connect each physically checked candidate in one residue-class shard to its abstract key."""
from pathlib import Path
import csv,sys

keys,cert,out=map(Path,sys.argv[1:4]);shard=int(sys.argv[4])
allkeys=list(map(int,keys.read_text().split()))
rows=list(csv.DictReader(cert.open()))
assert len(allkeys)==27217 and 0<=shard<8
assert [int(r["exponent"]) for r in rows]==allkeys[shard::8]
ns="namespace MathFleet.W104.Degree30\nopen MathFleet.W104.Degree30Chart OMA.S_oeis_a401119\nset_option maxRecDepth 150000\nset_option maxHeartbeats 200000000\n"
end="end MathFleet.W104.Degree30\n"
def put(name,text): (out/(name+".lean")).write_text(text)
def cases(n):
    p=f"theorem cases{n} {{P : ℕ → Prop}}\n"
    p+="".join(f"    (h{i} : P {i})\n" for i in range(n))
    p+=f"    : ∀ i, i<{n} → P i\n"+"".join(f"  | {i}, _ => h{i}\n" for i in range(n))
    return p+f"  | k+{n}, h => by omega\n"
def args(indices,form):
    return "".join("    "+" ".join(form(j) for j in indices[k:k+6])+"\n" for k in range(0,len(indices),6))
common="""import Degree30Window
import Degree30ChartData
"""+ns+"""
def shardSize (s : ℕ) : ℕ := if s=0 then 3403 else 3402
def groupLen (s g : ℕ) : ℕ := min 32 (shardSize s - 32*g)
def keysInGroup (s g : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  (List.range (groupLen s g)).all fun j =>
    decide (readKey (8*(32*g+j)+s) ∈ rows.map Prod.fst)
def groupSound (s g : ℕ) : Prop :=
  ∀ j, j<groupLen s g → 6≤diffUnif 30 (readKey (8*(32*g+j)+s))
theorem checked_group (s g : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)))
    (checked : rows.all degree30LogRowCheck=true) (keys : keysInGroup s g rows=true) :
    groupSound s g := by
  intro j hj
  have hm : readKey (8*(32*g+j)+s) ∈ rows.map Prod.fst :=
    of_decide_eq_true (List.all_eq_true.mp keys j (List.mem_range.mpr hj))
  obtain ⟨⟨v,b,ps⟩,hr,he⟩ := List.mem_map.mp hm
  change v=readKey (8*(32*g+j)+s) at he
  rw [← he]
  exact degree30_log_collision_six (List.all_eq_true.mp checked _ hr)
def shardSound (s : ℕ) : Prop := ∀ g, g<107 → groupSound s g
"""
put("Degree30WitnessGlue",common+cases(107)+end)
parts=[]
for begin in range(0,107,4):
    m=f"Physical30S{shard}P{begin//4:02d}";parts.append(m)
    text="import Degree30WitnessGlue\n"+ns
    for g in range(begin,min(begin+4,107)):
        label=f"s{shard}g{g:03d}"
        chunk=rows[32*g:32*(g+1)]
        assert 0<len(chunk)<=32
        terms=[]
        for r in chunk:
            points=",".join("("+",".join(r[k+str(i)] for k in ["x","l","r"])+")" for i in range(3))
            terms.append("("+r["exponent"]+","+r["target"]+",["+points+"])")
        text+=f"def {label} : List (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=\n ["+",\n  ".join(terms)+"]\n"
        text+=f"theorem {label}_ok : {label}.all degree30LogRowCheck=true := by decide +kernel\n"
        text+=f"theorem {label}_keys : keysInGroup {shard} {g} {label}=true := by decide +kernel\n"
        text+=f"theorem {label}_sound : groupSound {shard} {g} := checked_group _ _ {label} {label}_ok {label}_keys\n"
    put(m,text+end)
text="".join(f"import {m}\n" for m in parts)+ns
text+=f"theorem shard{shard}_sound : shardSound {shard} :=\n  cases107 (P := groupSound {shard})\n"
text+=args(list(range(107)),lambda g:f"s{shard}g{g:03d}_sound")
put(f"Physical30Shard{shard}",text+f"#print axioms shard{shard}_sound\n"+end)

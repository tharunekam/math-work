"""Produce a certificate for ground degree 15 from physical six-input rows and bounded lookups."""
import json
from math import gcd
import sys
from pathlib import Path

packet = Path(__file__).resolve().parent.parent
out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
data = json.loads((packet / "ground15.json").read_bytes())
neg = data["excluded"]
survivors = [row[0] for row in data["seeds"]]
assert (data["modulus"], len(neg), len(survivors)) == (32771, 1779, 21)
M = 32767
key_index = {row[0]: i for i, row in enumerate(neg)}
assert len(key_index) == 1779
def packed(values, width):
    return hex(sum(v << (width*i) for i, v in enumerate(values)))
def array(values):
    return "#[" + ",".join(values) + "]"
def lean_list(values):
    return "[" + ",".join(map(str, values)) + "]"
def write(name, text):
    (out/(name + ".lean")).write_text(text)
def block_data(values,width,block):
    return array(packed(values[i:i+block],width) for i in range(0,len(values),block))
def mult(a,b):
    ans=0
    while b:
        if b&1: ans ^= a
        b >>= 1
        a <<= 1
        if a & 32768: a ^= 32771
    return ans
def power(a,d):
    v=1
    while d:
        if d&1: v=mult(v,a)
        a=mult(a,a)
        d>>=1
    return v
def cases(n):
    s=f"theorem cases{n} {{P : ℕ → Prop}}\n"
    s += "".join(f"    (h{i} : P {i})\n" for i in range(n))
    s += f"    : ∀ i, i<{n} → P i\n"
    s += "".join(f"  | {i}, _ => h{i}\n" for i in range(n))
    return s + f"  | k+{n}, h => by omega\n"
def case_args(n, fmt):
    return "".join("    "+" ".join(fmt(j) for j in range(k,min(k+8,n)))+"\n" for k in range(0,n,8))
start = (packet/"formal"/"Preamble15.lean.txt").read_text()
ns = "namespace MathFleet.W104.BaseFifteen\nopen MathFleet.W23.A401119 OMA.S_oeis_a401119 MathFleet.W104.PackedWitness\nset_option maxRecDepth 100000\nset_option maxHeartbeats 100000000\n"
end = "end MathFleet.W104.BaseFifteen\n"
codes=[]
for d in range(M):
    shift=min(range(15),key=lambda k: (d<<k)%M)
    r=(d<<shift)%M
    if gcd(d,M)==1 and r not in survivors and r not in key_index: raise ValueError((d,r))
    codes.append(16*key_index.get(r,0)+shift)
common=start+"\n"+f"def survivorCodes : List ℕ := {lean_list(survivors)}\ndef keyBlocks : Array ℕ := {block_data([r[0] for r in neg],15,64)}\ndef codes : Array ℕ := {block_data(codes,15,128)}\n"
common+="""
def readKey (i : ℕ) : ℕ := ((keyBlocks[i/64]?.getD 0) >>> (15*(i%64))) % 32768
def code (d : ℕ) : ℕ := ((codes[d/128]?.getD 0) >>> (15*(d%128))) % 32768
def shift (d : ℕ) : ℕ := code d % 16
def representative (d : ℕ) : ℕ := (2^(shift d)*d)%32767
def survivors := survivorCodes
def blockLen (g : ℕ) : ℕ := if g<177 then 10 else 9
def rowKeys (g : ℕ) (rows : List ExclusionRow) : Bool :=
  (List.range (blockLen g)).all (fun j => decide (readKey (10*g+j) ∈ rows.map ExclusionRow.exponent))
def soundBlock (g : ℕ) : Prop :=
  ∀ j, j<blockLen g → 6 ≤ diffUnif 15 (readKey (10*g+j))
theorem sound_block (g : ℕ) (rows : List ExclusionRow)
    (checked : rows.all accepts=true) (keys : rowKeys g rows=true) : soundBlock g := by
  intro j hj
  have hm : readKey (10*g+j) ∈ rows.map ExclusionRow.exponent :=
    of_decide_eq_true (List.all_eq_true.mp keys j (List.mem_range.mpr hj))
  obtain ⟨r,hr,he⟩ := List.mem_map.mp hm
  rw [← he]
  exact sound r (List.all_eq_true.mp checked _ hr)
def cover (d : ℕ) : Bool :=
  decide (Nat.gcd d 32767 ≠ 1) ||
    (decide (representative d ≠ 0) &&
      (decide (representative d ∈ survivors) ||
       (decide (code d/16 < 1779) && decide (representative d=readKey (code d/16)))))
def coverLen (i : ℕ) : ℕ := if i<255 then 128 else 127
def coverBlock (i : ℕ) : Bool :=
  (List.range (coverLen i)).all (fun k => cover (128*i+k))
"""
write("Ground15Data",common+cases(178)+cases(256)+end)
chunk_names=[]
for g in range(178):
    if g%8==0: section="import Ground15Data\n"+ns
    rows=neg[10*g:10*g+10]
    terms=[]
    for d,b,*points in rows:
        full=[v for x in points for v in (x,x^1)]
        assert len(set(full))==6 and all(power(x,d)^power(x^1,d)==b for x in full)
        diffs=sorted({x^y for x in full for y in full if x!=y})
        inverses=lean_list(f"({v},{power(v,M-1)})" for v in diffs)
        terms.append(f"⟨{d},{b},{lean_list(full)},{inverses}⟩")
    name=f"row{g:02d}"
    section+=f"def {name} : List ExclusionRow :=\n  ["+",\n   ".join(terms)+"]\n"
    section+=f"theorem {name}_checked : {name}.all accepts=true := by decide +kernel\n"
    section+=f"theorem {name}_keys : rowKeys {g} {name}=true := by decide +kernel\n"
    section+=f"theorem {name}_sound : soundBlock {g} := sound_block _ _ {name}_checked {name}_keys\n"
    if g%8==7 or g==177:
        module=f"Ground15Rows{g//8:02d}"
        write(module,section+end)
        chunk_names.append(module)
for group in range(32):
    module=f"Ground15Cover{group:02d}"
    section="import Ground15Data\n"+ns
    for i in range(8*group,8*group+8):
        section+=f"theorem cover_{i} : coverBlock {i}=true := by decide +kernel\n"
    write(module,section+end)
    chunk_names.append(module)
body="".join("import "+name+"\n" for name in chunk_names)+ns
body+="theorem all_row_blocks : ∀ g, g<178 → soundBlock g :=\n  cases178 (P := soundBlock)\n"+case_args(178,lambda g:f"row{g:02d}_sound")
body+="theorem all_cover_blocks : ∀ g, g<256 → coverBlock g=true :=\n  cases256 (P := fun g => coverBlock g=true)\n"+case_args(256,lambda g:f"cover_{g}")
body+="""
theorem key_sound (i : ℕ) (hi : i<1779) : 6≤diffUnif 15 (readKey i) := by
  have hg : i/10<178 := by omega
  have hj : i%10<blockLen (i/10) := by
    unfold blockLen
    split <;> omega
  have h := all_row_blocks (i/10) hg (i%10) hj
  have he : 10*(i/10)+i%10=i := by omega
  simpa only [he] using h
theorem covers_all_units (d : ℕ) (hd : d<32767) : cover d=true := by
  have hg : d/128<256 := by omega
  have hj : d%128<coverLen (d/128) := by
    unfold coverLen
    split <;> omega
  have h := List.all_eq_true.mp (all_cover_blocks (d/128) hg) (d%128) (List.mem_range.mpr hj)
  have he : 128*(d/128)+d%128=d := by omega
  simpa only [he] using h
theorem qualifying_seed (d : ℕ) (hd : d<32767) (hu : Nat.gcd d 32767=1)
    (h : diffUnif 15 d ≤ 4) : representative d ∈ survivors := by
  have hz : d ≠ 0 := by
    intro e
    simp [e] at hu
  have hc := covers_all_units d hd
  simp only [cover,hu,ne_eq,not_true_eq_false,decide_false,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc.2 with good | ⟨idx,he⟩
  · exact good
  · have hneg := key_sound _ idx
    have rot := diffUnif_shift_mod 15 d (shift d) (by decide) hz (show
      (2^(shift d)*d)%(2^15-1) ≠ 0 from hc.1)
    change diffUnif 15 (representative d) = diffUnif 15 d at rot
    rw [← he, rot] at hneg
    omega
theorem qualifying_restriction {n d : ℕ} (hn : n≠0) (hdiv : 15 ∣ n) (hd : d≠0)
    (hu : Nat.gcd (d%32767) 32767=1) (h : diffUnif n d≤4) :
    representative (d%32767) ∈ survivors := by
  have hr : d%32767≠0 := by
    intro e
    simp [e] at hu
  apply qualifying_seed _ (Nat.mod_lt _ (by decide)) hu
  exact (diffUnif_subfield_mod_le (by decide : 15≠0) hn hdiv d hd hr).trans h
#print axioms qualifying_seed
#print axioms qualifying_restriction
"""
write("BaseFifteen",body+end)
print(f"Prepared {len(neg)} canonical six-point exclusions, 32767 reduced residues, {len(survivors)} surviving representatives",flush=True)

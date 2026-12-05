"""Render a certified 2,892 by 2,892 mixed-progression table from original supports."""
from hashlib import sha256
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
SEARCH=HERE.parent/"search"
GROUP=64
NS="Erdos142Interval90.CrossCatalogue"
HEAD="set_option maxHeartbeats 0\nset_option maxRecDepth 16384\n"


def file_text(imports, declarations):
    return "\n".join("import "+name for name in imports)+"\n\nnamespace "+NS+"\nopen Erdos142Interval90.CrossRows\n"+HEAD+"\n"+declarations+"\nend "+NS+"\n"


def generate(dest):
    dest.mkdir(exist_ok=True,parents=True)
    archive=(SEARCH/"cross-catalogues.json.gz").read_bytes()
    meta=json.loads((SEARCH/"cross-catalogues.json").read_bytes())
    assert sha256(archive).hexdigest()==meta["certificate_sha256"]
    data=json.loads(gzip.decompress(archive))
    masks=[m for m,_ in data]
    assert masks==sorted(set(masks)) and len(masks)==2892
    reference={int(line.split()[0]) for line in (SEARCH/"odd-maxima23.tsv").read_text().splitlines()}
    assert set(masks)==reference
    decimal="".join(str(m)+"\n" for m in masks).encode()
    assert sha256(decimal).hexdigest()==meta["sorted_decimal_mask_sha256"]=="78f1cfb7953301e3667618667eb33e0af6221daaa8cdcd004743e09820026bfe"
    columns=[sum(1<<i for i,m in enumerate(masks) if (m>>j)&1) for j in range(45)]
    coldef="def values : Array Nat := #[\n"+",\n".join(hex(v) for v in columns)+"]\ndef col (j : Nat) := values[j]?.getD 0\n"
    (dest/"CrossValues.lean").write_text(file_text(["CrossTable"],coldef))
    names=[]
    for offset in range(0,len(masks),GROUP):
        part=data[offset:offset+GROUP]
        unique="Group"+str(offset//GROUP).zfill(2)
        mod="Cross"+unique
        names.append(mod)
        rows=[]
        for m,certificate in part:
            steps=[]
            for a,d in certificate:
                assert a+3*d<90 and d%2==1
                steps.append(( "Step.even " if a%2==0 else "Step.odd ")+str(a//2)+" "+str(d//2))
            rows.append("  ("+str(m)+", ["+",".join(steps)+"])")
        text="namespace "+unique+"\n\ndef rows : List Row := [\n"+",\n".join(rows)+"]\n\n"
        text+="theorem valid : rows.all (good col 2892) = true := by decide +kernel\n\n"
        # Check the original horizontal word against its vertical reconstruction at each index.
        text+=f"theorem transpose_ok : transposed col {offset} rows = true := by decide +kernel\n"
        text+=f"theorem checked : GroupValid col 2892 rows := checked_group valid (by decide +kernel : {offset}+rows.length ≤ 2892) transpose_ok\n"
        text+="#print axioms checked\n"
        text+="\nend "+unique+"\n"
        (dest/(mod+".lean")).write_text(file_text(["CrossValues"],text))
    gr=["Group"+str(i).zfill(2) for i in range(len(names))]
    combo="def groups : List (List Row) := ["+", ".join(g+".rows" for g in gr)+"]\n\n"
    combo+="theorem checked : ∀ g ∈ groups, GroupValid col 2892 g := by\n  intro g h\n"
    combo+="  simp only [groups, List.mem_cons, List.not_mem_nil, or_false] at h\n"
    combo+="  rcases h with "+" | ".join("rfl" for g in gr)+"\n"
    combo+="".join("  · exact "+g+".checked\n" for g in gr)
    combo+="\ndef words : List Nat := supports groups\n"
    combo+="theorem excludes {e o : Nat → Bool} (mix : Mixed e o 45) {m w : Nat} (hm : m ∈ words) (hw : w ∈ words) (ev : CatalogueCNF.Contains e 45 m) (od : CatalogueCNF.Contains o 45 w) : False := catalogue_exclusion checked mix hm hw ev od\n"
    combo+="#print axioms excludes\n"
    (dest/"CrossCatalogue.lean").write_text(file_text(names,combo))
    return names


if __name__=="__main__":
    print(len(generate(Path(sys.argv[1]).resolve())))

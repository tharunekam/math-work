"""Generate ordinary Lean proofs of the three rare colours for every listed 13-site word."""
from collections import Counter
from csv import DictReader
from pathlib import Path
import argparse
import hashlib

BLOBS = [
    "b1ee009fc18680ba71e306702ca772702cd0d30d",
    "9fa2239d696d5e508e6769440e74e196bbe4259b",
    "9279f2628c24d23d37f21caef9ac54d40c1644aa",
    "73cb08903587f97f6841ea03c31fcba970c86008",
    "849d3c46a95b87a1a07993a8dd595ffc42c94bd8",
]

def read_words(source):
    seen = set()
    rows = []
    palettes = Counter()
    for i, blob in enumerate(BLOBS):
        path = source / f"ten-core-{i}.tsv"
        raw = path.read_bytes()
        if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != blob:
            raise ValueError(f"changed input table {path.name}")
        with path.open() as handle:
            for rec in DictReader(handle, delimiter="\t"):
                word = int(rec["word_base8_le"])
                if word < 0 or word >> 234 or word in seen:
                    raise ValueError("invalid or repeated packed upper triangle")
                seen.add(word)
                counts = Counter((word >> (3*j)) & 7 for j in range(78))
                colours = int(rec["colours"])
                if set(counts) != set(range(colours)):
                    raise ValueError("unexpected palette")
                short = sorted((c for c in counts if counts[c] <= 13), key=lambda c: (counts[c], c))
                if len(short) < 3:
                    raise ValueError("fewer than three rare colours")
                rows.append((word, *sorted(short[:3])))
                palettes[colours] += 1
    if len(rows) != 10099 or palettes != {6: 50, 7: 10049}:
        raise ValueError("wrong input population")
    return rows

def write(source, dest):
    rows = read_words(source)
    dest.mkdir(parents=True, exist_ok=True)
    names = []
    size = 32
    for first in range(0,len(rows),size):
        group = rows[first:first+size]
        name = f"WordFrequency{first//size:03d}"
        names.append(name)
        lines = ["import ChunkFrequency", "namespace Erdos132.WordFrequency", "namespace " + name,
                 "open Erdos132.ChunkFrequency", "open Erdos132.ExtensionCensus",
                 "set_option maxRecDepth 20000", "set_option maxHeartbeats 8000000"]
        for j, (w,a,b,c) in enumerate(group):
            lines.extend([f"def word{j} : Nat := {w}",
                          f"private theorem bound{j} : 3 ≤ rareCount 13 7 word{j} :=",
                          f"  three_sound (a:={a}) (b:={b}) (c:={c}) (by decide)"])
        seq = ",".join(f"word{i}" for i in range(len(group)))
        lines.extend([f"def words : List Nat := [{seq}]",
                      "theorem valid {w : Nat} (mem : w ∈ words) : 3 ≤ rareCount 13 7 w := by",
                      "  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at mem",
                      "  rcases mem with " + "|".join("rfl" for _ in group)])
        lines.extend(f"  · exact bound{j}" for j in range(len(group)))
        lines.extend(["end "+name,"end Erdos132.WordFrequency",
                      "#print axioms Erdos132.WordFrequency."+name+".valid",""])
        (dest/(name+".lean")).write_text("\n".join(lines))
    bands = []
    for first in range(0,len(names),16):
        group = names[first:first+16]
        name = f"WordFrequencyBand{first//16:02d}"
        bands.append(name)
        lines = ["import "+m for m in group] + ["namespace Erdos132.WordFrequency","namespace "+name,
                 "open Erdos132.ExtensionCensus","def blocks : List (List Nat) := ["+",".join(m+".words" for m in group)+"]",
                 "theorem valid {w : Nat} (mem : ∃ piece ∈ blocks, w∈piece) : 3 ≤ rareCount 13 7 w := by",
                 "  obtain ⟨piece,listed,here⟩ := mem",
                 "  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at listed",
                 "  rcases listed with "+"|".join("rfl" for _ in group)]
        lines.extend("  · exact "+m+".valid here" for m in group)
        lines += ["end "+name,"end Erdos132.WordFrequency","#print axioms Erdos132.WordFrequency."+name+".valid",""]
        (dest/(name+".lean")).write_text("\n".join(lines))
    lines = ["import "+m for m in bands]+["namespace Erdos132.WordFrequency","open Erdos132.ExtensionCensus",
             "set_option maxRecDepth 20000", "def census : List (List (List Nat)) := ["+",".join(m+".blocks" for m in bands)+"]",
             "theorem count : (census.map (fun band => (band.map List.length).sum)).sum=10099 := by decide",
             "theorem verified {w : Nat} (mem : ∃ group ∈ census, ∃ piece ∈ group, w∈piece) : 3 ≤ rareCount 13 7 w := by",
             "  obtain ⟨group,listed,rest⟩ := mem",
             "  simp only [census,List.mem_cons,List.not_mem_nil,or_false] at listed",
             "  rcases listed with "+"|".join("rfl" for _ in bands)]
    lines.extend("  · exact "+m+".valid rest" for m in bands)
    lines += ["end Erdos132.WordFrequency","#print axioms Erdos132.WordFrequency.count",
              "#print axioms Erdos132.WordFrequency.verified",""]
    (dest/"WordFrequencyCensus.lean").write_text("\n".join(lines))
    (dest/"blocks.txt").write_text("\n".join(names)+"\n")
    (dest/"bands.txt").write_text("\n".join(bands)+"\n")

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tables",type=Path)
    parser.add_argument("out",type=Path)
    args=parser.parse_args()
    write(args.tables,args.out)

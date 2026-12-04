#!/usr/bin/env python3
"""Pinned geometric witness generator for saved catalog input rows 1..53,840.
The Python receipt proves byte reproduction only. Kernel acceptance is a
separate result of compiling the emitted Lean certificates."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import tarfile

ARCHIVE_SHA = "aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612"
CNF_SHA = "7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839"
PREFIX_SHA = "8dbeff51751629c9336a7547a12834d595c3d2e1217b42197e5dac66b9c92fa2"
PREFIX_ROWS = 53840
NAMESPACE = "Packing35.CornerPrefixSavedReview"

def require(ok, message):
    if not ok:
        raise ValueError(message)

def decode(k):
    if k < 1020:
        return k//68, (k%68)//4, (k%4)//2, k%2
    row, u = 15+(k-1020)//66, (k-1020)%66
    if u < 60:
        return row, u//4, (u%4)//2, u%2
    return row, 15+(u-60)//3, ((u-60)%3)//2, ((u-60)%3)%2

def slot_rank(t):
    r,c,a,b = t
    if r < 15:
        return 68*r+4*c+2*a+b
    return 1020+66*(r-15)+(4*c+2*a+b if c<15 else 60+3*(c-15)+2*a+b)

def build():
    nw = set(product(range(17), repeat=2))
    cover, tiles = defaultdict(list), []
    for t in product(range(33), range(33), range(2), range(2)):
        r,c,a,b = t
        cells = {(r+2*a,c+k) for k in range(3)} | {(r+k,c+2*b) for k in range(3)}
        if cells.isdisjoint(nw):
            continue
        k = len(tiles)
        require(decode(k)==t and slot_rank(t)==k, "arithmetic catalog decoder")
        tiles.append(cells)
        for cell in cells:
            cover[cell].append(k+1)
    require(len(tiles)==1152 and len(set(map(frozenset,tiles)))==1152, "physical catalog")
    rows, words, counts = [], [], Counter()
    inside_pairs, outside_pairs = set(), set()
    def emit(lits, tag, a, b, cell, kind):
        r,c = cell
        require(0<=a<2048 and 0<=b<2048 and 0<=r<19 and 0<=c<19, "witness field bound")
        word = tag+4*a+8192*b+16777216*(19*r+c)
        require(word%4==tag and word//4%2048==a and word//8192%2048==b, "packed witness")
        rows.append(tuple(lits)); words.append(word); counts[kind]+=1
    for cell in sorted(cover):
        choices = cover[cell]
        (inside_pairs if cell in nw else outside_pairs).update(combinations(choices,2))
        r,c = cell
        if cell in nw:
            choices = [*choices,1153+17*r+c]
            emit(choices,0,17*r+c,0,cell,"cover")
        for a,b in combinations(choices,2):
            if b>=1153:
                emit((-a,-b),2,a-1,b-1153,cell,"tile_hole")
            else:
                emit((-a,-b),1,a-1,b-1,cell,"interior_conflict" if cell in nw else "exterior_conflict")
    encoded = "".join(" ".join(map(str,row))+" 0\n" for row in rows).encode("ascii")
    require(len(rows)==PREFIX_ROWS and len(encoded)==673890, "prefix size")
    require(sha256(encoded).hexdigest()==PREFIX_SHA, "saved prefix byte pin")
    require(len(outside_pairs-inside_pairs)==1044, "exterior-only collision inventory")
    exterior_probe = [i+1 for i,row in enumerate(rows) if row==(-62,-64)]
    require(exterior_probe==[583,1822,5135], "exterior-only discriminating rows")
    return rows, words, encoded, counts

def trie(values):
    if len(values)==1:
        return "(.leaf "+str(values[0])+")"
    return "(.fork "+trie(values[::2])+" "+trie(values[1::2])+")"

def probes_source(words):
    chosen = sorted(set([*range(1,17),583,1822,5135,53837,53838,53839,53840]))
    lines = ["import CornerPrefixRowReview", "import CatalogInput35", "",
      "/-! Bounded kernel probes against actual saved input; not the full prefix. -/",
      "set_option maxRecDepth 100000", "set_option maxHeartbeats 20000000", "",
      "namespace Packing35.CornerPrefixProbeReview",
      ""]
    for row in chosen:
        name = "saved_row_"+str(row)
        lines += [f"theorem {name} :",
          f"    CornerPrefixRowReview.check {words[row-1]} (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get {row-1})) = true := by",
          "  decide +kernel", f"#print axioms {name}", ""]
    lines += ["end Packing35.CornerPrefixProbeReview", ""]
    return "\n".join(lines)

def witnesses_source(words):
    return ("import CornerPrefixRowReview\n\n"
      "/-! Untrusted packed witnesses for original DIMACS rows 1..53,840. -/\n"
      "namespace "+NAMESPACE+"\n"
      "open Packing35.CatalogRupReview\n"
      "def prefixWitnesses : NatTrie :=\n"+trie(words)+"\n"
      "end "+NAMESPACE+"\n")

def saved_source(page_size=256):
    lines = ["import CornerPrefixWitnesses", "import CatalogInput35", "",
      "/-! Full saved-prefix certificate. Acceptance requires all finite scans below. -/",
      "set_option maxRecDepth 100000", "set_option maxHeartbeats 200000000", "",
      "open OMA.S_oeis_a214294 Std.Sat", "namespace "+NAMESPACE,
      "open Packing35.CatalogRupCore", "",
      "def prefixCheck (i : Nat) : Bool :=",
      "  CornerPrefixRowReview.check (prefixWitnesses.get i) (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i))", ""]
    sizes = []
    for start in range(0,PREFIX_ROWS,page_size):
        count=min(page_size,PREFIX_ROWS-start); sizes.append(count)
        name="checked_"+str(start)
        lines += [f"theorem {name} : scan prefixCheck {start} {count} = true := by",
                  "  decide +kernel", f"#print axioms {name}", ""]
    lines += [f"theorem all_checked : scan prefixCheck 0 {PREFIX_ROWS} = true := by"]
    for i,count in enumerate(sizes[:-1]):
        start=i*page_size
        lines += [f"  apply scan_append (k := {count}) (l := {PREFIX_ROWS-start-count}) checked_{start}"]
    lines += [f"  exact checked_{(len(sizes)-1)*page_size}", "",
      "theorem prefix_physical {F : Family} (packing : IsPacking 35 F)",
      "    (b : Nat → Bool)",
      "    (same : ∀ v, v < 1442 → b v = CornerIncidenceReview.physical F v)",
      "    (i : Nat) (limit : i < 53840) :",
      "    (CatalogRupReview.decodeClause (CatalogRupReview.inputClauses.get i)).eval b = true := by",
      "  apply CornerPrefixRowReview.check_sound packing (prefixWitnesses.get i) _ _ b same",
      "  exact scan_at all_checked (Nat.zero_le i) (by simpa using limit)", "",
      "#print axioms all_checked", "#print axioms prefix_physical",
      "end "+NAMESPACE, ""]
    return "\n".join(lines)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,help="Optional original pinned tar.gz; compare actual bytes")
    parser.add_argument("--output-dir",type=Path,help="Write Lean data, bounded probes and full candidate certificate")
    parser.add_argument("--print-probes",action="store_true")
    args=parser.parse_args()
    rows,words,encoded,counts=build()
    actual_compared=False
    if args.archive:
        require(sha256(args.archive.read_bytes()).hexdigest()==ARCHIVE_SHA,"archive pin")
        with tarfile.open(args.archive,"r:gz") as archive:
            member=archive.getmember("catalog-proof.cnf")
            cnf=archive.extractfile(member).read()
        require(sha256(cnf).hexdigest()==CNF_SHA,"full CNF pin")
        lines=cnf.splitlines(keepends=True)
        require(lines[0]==b"p cnf 2308 56519\n","original header")
        require(b"".join(lines[1:53841])==encoded,"original prefix literal and line equality")
        actual_compared=True
    sources={"CornerPrefixWitnesses.lean":witnesses_source(words),
             "CornerPrefixProbeReview.lean":probes_source(words),
             "CornerPrefixSavedReview.lean":saved_source()}
    if args.output_dir:
        args.output_dir.mkdir(parents=True,exist_ok=True)
        for name,source in sources.items():
            (args.output_dir/name).write_text(source,encoding="utf-8")
    if args.print_probes:
        print(sources["CornerPrefixProbeReview.lean"],end="")
        return
    print(json.dumps({
      "status":"generated; Lean kernel checks pending",
      "prefix_rows":PREFIX_ROWS,"prefix_sha256":sha256(encoded).hexdigest(),
      "prefix_bytes":len(encoded),"category_counts":dict(sorted(counts.items())),
      "catalog_decode_cases":1152,"exterior_only_pairs":1044,
      "exterior_only_probe_rows":[583,1822,5135],
      "archive_compared":actual_compared,
      "sources":{name:{"bytes":len(source.encode()),"sha256":sha256(source.encode()).hexdigest(),
        "git_blob":__import__("hashlib").sha1(b"blob "+str(len(source.encode())).encode()+b"\0"+source.encode()).hexdigest()}
        for name,source in sources.items()},
      "official_checked":False,"full_root_accepted":False,"publication_ready":False},indent=2))

if __name__=="__main__":
    main()

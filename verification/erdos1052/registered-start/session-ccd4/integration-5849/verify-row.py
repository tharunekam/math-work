"""Independently recalculate the 5849 row and check all encoded edges.

Usage: python3 verify-row.py PATH/TO/registered-5849-sources.tar.gz
This is an arithmetic and indexing audit, never a substitute for Lean.
"""
from ast import literal_eval
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
import json, math, re, sys, tarfile
from pathlib import Path

def check(condition, detail):
    if not condition:
        raise ValueError(str(detail))

def parse(s):
    return literal_eval(s.replace("⟨","(").replace("⟩",")").replace("true","True").replace("false","False"))

def prime(n):
    return n >= 2 and all(n % i for i in range(2, math.isqrt(n)+1))

def jump(n,a,b):
    x, y = a * 4194304, b * 4196191
    check(0 < x < y, (a,b))
    return max(n, 1 << ((1 + x // (y - x)).bit_length() - 1))

def main(path):
    with tarfile.open(path, "r:gz") as archive:
        files = {m.name: archive.extractfile(m).read().decode() for m in archive if m.isfile()}
    check(len(files)==305,"incomplete packet")
    row = files['WitegPruneRow5849.lean']
    target = Q(4196191,4194304)
    w, e, residue, terminals, base = parse(re.search(r"def cfg : Header := (.*)",row)[1])
    check((w,e,residue)==(5849,53,False) and prime(w),"base")
    z = 1 << e
    mask = int(re.search(r"Nat.testBit (\d+)",files['WitegRegistered5849.lean'])[1])
    before = [p for p in range(2626,w) if p%4==1 and prime(p)]
    bit = mask >> len(before) & 1
    check(bit==0,"mask does not exclude 5849")
    inv = sum(Q(1,w**i) for i in range(6))
    tail = 2*Q(w,(w-1)*(z-1)) + 2*(Q(w,w-1)-inv) + 2*inv/(2**100)
    price0 = math.prod(1+Q(1,n) for n in (2**128,w**32,z*z))/(1-tail)
    check(0<tail<1 and price0==Q(*base),"repeated and omitted factors")
    lows = parse(re.search(r"def lows : List Ratio := (.*)",row)[1])
    check(len(lows)==8 and all(Q(a,b)>=target for a,b in lows),"lower cutoff")
    entries = {}
    price_count, block_count = 0,0
    keys = re.search(r"def levels : List Level := \[([^\]]+)\]",row)[1].split(",")
    for key in keys:
        raw = row.split("def "+key+" : Level := ",1)[1].split("\nprivate",1)[0]
        ex, advertised, blocks = parse(raw.strip())
        L = 2**ex
        price = price0 * math.prod(Q(p+1,p-1) for p in terminals if p>=L)
        check(Q(*advertised)==price,("price",ex))
        price_count += 1
        for floors, rows in blocks:
            block_count += 1
            check(all(q>1 and f>=L and f>=2*q-1 for q,f in floors), ("floor",ex))
            cap = price * math.prod(Q(f+1,f-1) for q,f in floors)
            for j,(a,b),upper in rows:
                state = (2**j,a,b,*(q for q,f in floors))
                check(state not in entries and jump(*state[:3])==L, ("slab",state))
                check((Q(a,b)*cap < target)==upper and (upper or L<z),("cap",state))
                entries[state] = "upper" if upper else "expand"
    nodes, kinds, arcs = {}, {}, {}
    for name,source in sorted(files.items()):
        if not re.fullmatch(r"ClosurePart[0-9]+\.lean",name):
            continue
        for tag, state_text, proof in re.findall(
                r"theorem avoids_(\d+)[^\n]+?¬ R (⟨[^\n]+⟩) := by\n(.*?)(?=\ntheorem |\n/--|\nend |\Z)",source,re.S):
            i = int(tag)
            n,tags,(a,b) = parse(state_text)
            state = (n,a,b,*tags)
            check(i not in nodes and state not in nodes.values(),("duplicate",i))
            nodes[i] = state
            if "exact sound.lower" in proof:
                check((a,b) in lows,("lower",i))
                kinds[i]="lower"
            else:
                kind = "upper" if "exact sound.upper" in proof else "expand"
                check(entries.get(state)==kind,("state",state,kind))
                kinds[i]=kind
            arcs[i]=[]
            if kinds[i]=="expand":
                check("apply shrink sound" in proof and "covered_"+tag in proof,("branch",i))
                covered = files["Covered"+tag+".lean"]
                keys = literal_eval(re.search(r"\((\[\[.*?\]\]) : List \(List Nat\)\)",covered)[1])
                kids = re.findall(r"decode (\[[^\]]+\])\) \(avoids_(\d+) sound\)",proof)
                check([literal_eval(x) for x,k in kids]==keys,("all children",i))
                for enc, k in kids:
                    key = tuple(literal_eval(enc))
                    check(key[0]==2*jump(n,a,b), ("next slab",i,k))
                    arcs[i].append((int(k),key))
    check(set(nodes)==set(range(130)) and nodes[0]==(2048,1,1,31,223,607),"nodes")
    check(set(entries)=={v for i,v in nodes.items() if kinds[i]!="lower"},"coverage")
    todo=[(0,0)]
    seen=set()
    depth=0
    while todo:
        i,d=todo.pop()
        check(i not in seen, ("repeated child",i))
        seen.add(i)
        depth=max(depth,d)
        for j,key in arcs[i]:
            check(nodes[j]==key, ("child definition",i,j))
            todo.append((j,d+1))
    check(seen==set(nodes),"disconnected")
    # Invert the historical generator's encoding and compare all ordered child keys.
    k={"lower":0, "upper":1, "expand":3}
    tree=[(nodes[i],k[kinds[i]],[key for _,key in arcs[i]]) for i in range(len(nodes))]
    digest=sha256(json.dumps(tree,separators=(",",":")).encode()).hexdigest()
    check(digest=="774370309180c903dca09cfea30f4e30898d339ccc73a5dba6d22dbec2b3d837", ("tree digest",digest))
    print(json.dumps({"w":w,"ordered_tree_sha256":digest,"z_min":z,"w_prime":True,"rank":len(before),"mask_bit":bit,
        "possible_s":[s for s in range(1,w.bit_length()) if (w-1)%(2**(s+1))==0],
        "reachable":len(seen),"levels":price_count,"blocks":block_count,"terminal_factors":len(terminals),
        "edges":sum(map(len,arcs.values())),"max_depth":depth,"kinds":dict(Counter(kinds.values())),
        "row_sha256":sha256(row.encode()).hexdigest(),"checked":"exact rational prices, lower and upper comparisons, gap jumps, row-to-node correspondence, encoded children and reachability",
        "limitations":"Does not prove slab completeness, floor soundness, or Lean acceptance."},indent=2))

if __name__=="__main__":
    main(Path(sys.argv[1]))

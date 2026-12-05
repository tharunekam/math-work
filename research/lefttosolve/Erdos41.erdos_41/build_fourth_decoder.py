"""Build a reduction-only Lean sum-to-word inverse for a fourfold rational-power window."""
from itertools import combinations_with_replacement
import argparse
import math
from pathlib import Path


def inverse_table(row):
    prime = (1 << 61) - 1
    n = len(row)
    bits = max(1, (n - 1).bit_length())
    words = [(sum(row[i] for i in w), sum(i << (bits * j) for j, i in enumerate(w))) for w in combinations_with_replacement(range(n),4)]
    assert len({s for s, _ in words}) == len(words)
    slot_count = 1 << (math.ceil(len(words) * 1.20) - 1).bit_length()
    buckets = 1 << (max(1, len(words)//4) - 1).bit_length()
    for attempt in range(32):
        mult1 = 117838246192454535 + 92100099 * attempt
        mult2 = 91415540187058902 + 10322415 * attempt
        groups = [[] for _ in range(buckets)]
        for s, code in words:
            b = (s * mult1 % prime) % buckets
            h = (s * mult2 % prime) % slot_count
            groups[b].append((h,code))
        if any(len({h for h, _ in group}) != len(group) for group in groups):
            continue
        data = [None] * slot_count
        disps = [0] * buckets
        next_free = 0
        for b in sorted(range(buckets),key=lambda b:-len(groups[b])):
            group = groups[b]
            if not group:
                continue
            if len(group) == 1:
                while data[next_free] is not None:
                    next_free += 1
                d = (next_free - group[0][0]) % slot_count
            else:
                d = next((d for d in range(slot_count) if all(data[(h+d)%slot_count] is None for h,_ in group)),None)
                if d is None:
                    break
            disps[b] = d
            for h, code in group:
                data[(h+d)%slot_count] = code
        else:
            result = [v if v is not None else 0 for v in data]
            for s, code in words:
                b = (s*mult1 % prime) % buckets
                h = (s*mult2 % prime) % slot_count
                assert result[(h+disps[b])%slot_count] == code
            return (prime,mult1,mult2,buckets,slot_count,bits,disps,result)
    raise ValueError("no displacement table")


def tree(vals, pos=0):
    if len(vals) == 1:
        return str(vals[0])
    k = len(vals)//2
    return f"(if n<{pos+k} then {tree(vals[:k],pos)} else {tree(vals[k:],pos+k)})"


def compressed(name, vals, width):
    chunks = []
    for j in range(0,len(vals),32):
        chunks.append(sum(v << (width*i) for i,v in enumerate(vals[j:j+32])))
    partitions = []
    lines = []
    for j in range(0,len(chunks),32):
        group_name = name+f"Group{j//32}"
        lines.append(f"def {group_name} (n : Nat) : Nat := {tree(chunks[j:j+32],j)}")
        partitions.append(group_name+" n")
    select = tree(partitions).replace("if n<","if n/32<")
    lines.append(f"def {name}Chunk (n : Nat) : Nat := {select}")
    lines.append(f"def {name} (n : Nat) : Nat := (({name}Chunk (n/32)) >>> ((n%32)*{width})) % {1<<width}")
    return lines


def write(output_dir, last):
    name = f"ThreeHalvesFourthWindow{last}"
    row = [3**i//2**i for i in range(21,last+1)]
    prime,m1,m2,buckets,slots,bits,ds,table=inverse_table(row)
    defs = ["module","prelude","public import WordDecoder","","@[expose] public section","namespace Erdos41."+name,"",
            f"def row : List Nat := {str(row).replace(' ','')}",
            "def value (n : Nat) : Nat := "+tree(row)]
    defs += compressed("displacement",ds,(slots-1).bit_length())+compressed("codeAt",table,4*bits)
    defs += [f"def code (s : Nat) : Nat := codeAt (((s*{m2}%{prime}%{slots})+displacement (s*{m1}%{prime}%{buckets}))%{slots})",
             "def decode (s : Nat) : List Nat := let c := code s; ["+
             ",".join(f"value ((c >>> {bits*i})%{1<<bits})" for i in reversed(range(4)))+"]",
             "end Erdos41."+name]
    (output_dir/(name+"Data.lean")).write_text("\n".join(defs)+"\n")
    proof = ["module","prelude","public import "+name+"Data","","@[expose] public section","namespace Erdos41."+name,"open WordDecoder",""]
    labels3=[]
    for i,a in enumerate(row):
        labs=[]
        for j in range(i,len(row)):
            b=row[j]
            label=f"block_{i}_{j}";labs.append(label)
            expr=f"checks row decode 2 {b} {a+b} [{b},{a}]"
            proof.extend(["set_option maxRecDepth 200000 in","set_option maxHeartbeats 0 in",f"theorem {label} : {expr}=true := by decide +kernel"])
        label=f"first_{i}"; labels3.append(label)
        terms=[f"checks row decode 2 {row[j]} {a+row[j]} [{row[j]},{a}]" for j in range(i,len(row))]
        proof.extend([f"theorem {label} : checks row decode 3 {a} {a} [{a}]=true := by",
              "  change ("+" && (".join(terms+["true"])+")"*len(terms)+")=true","  rw ["+",".join(labs)+"]","  rfl"])
    terms=[f"checks row decode 3 {a} {a} [{a}]" for a in row]
    proof.extend(["theorem finite_b4 : RationalPowerOrder.BH 4 (fun x => x∈row) := by","  apply certified row decode 4",
                  "  change ("+" && (".join(terms+["true"])+")"*len(terms)+")=true","  rw ["+",".join(labels3)+"]","  rfl",
                  "end Erdos41."+name,"#print axioms Erdos41."+name+".finite_b4"])
    (output_dir/(name+".lean")).write_text("\n".join(proof)+"\n")
    print(f"{name}: {len(row)} values, {math.comb(len(row)+3,4)} words, {buckets} buckets, {slots} slots")


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("folder",type=Path)
    parser.add_argument("last",type=int)
    args=parser.parse_args()
    write(args.folder,args.last)

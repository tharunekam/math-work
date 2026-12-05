"""Split a large certificate into small integer literals and separately proved divisor blocks."""
import argparse
from pathlib import Path
import re


def literal_expr(parts, step):
    if len(parts)==1:
        return parts[0]
    half=len(parts)//2
    low=literal_expr(parts[:half],step)
    high=literal_expr(parts[half:],step)
    return f"({low} ||| ({high} <<< {half*step}))"


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path)
    p.add_argument("limit",type=int)
    p.add_argument("cutoff",type=int)
    args=p.parse_args()
    src=args.source.read_text()
    lit=re.search(r"^def P : Nat := (0x[0-9a-f]+)$",src,re.M).group(1)[2:]
    rows=re.search(r"^def rows : .*?$",src,re.M).group()
    block_hex=1024
    chunks=["0x"+lit[max(0,j-block_hex):j] for j in range(len(lit),0,-block_hex)]
    ns=f"A154258.Bits.Cert{args.limit}"
    data_name=f"BitWords{args.limit}"
    data=f"module\n\nprelude\npublic import BitSieveData\n\n@[expose] public section\nnamespace {ns}\n\n"
    data+=f"def P : Nat := {literal_expr(chunks,block_hex*4)}\n\n{rows}\n\nend {ns}\n"
    args.source.with_name(data_name+".lean").write_text(data)
    # A balanced union of disjoint binary blocks denotes exactly the original numeral.
    mask=0
    for j,word in enumerate(chunks):
        mask |= int(word,16) << (j*4*block_hex)
    assert format(mask,"x")==lit
    out=f"module\n\nprelude\npublic import {data_name}\npublic import Init.Data.List.Range\n\npublic section\nnamespace {ns}\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n"
    checks=[]
    slices=[]
    for start in range(0,args.cutoff,16):
        count=min(16,args.cutoff-start)
        sl=f"(List.range' {start} {count})"
        label=f"factor_block_{start}"
        out+=f"private theorem {label} : {sl}.all (factorTest P {args.limit}) = true := by decide +kernel\n"
        checks.append(label)
        slices.append(sl)
    out+="\nprivate def divisors : List Nat := "+(" ++\n  ".join(slices))+"\n"
    out+=f"\nprivate theorem divisor_partition : List.range {args.cutoff} = divisors := by decide +kernel\n"
    out+=f"\ntheorem checked_factors : (List.range {args.cutoff}).all (factorTest P {args.limit}) = true := by\n"
    out+="  rw [divisor_partition]\n  simp only [divisors, List.all_append, "+", ".join(checks)+", Bool.true_and]\n\n"
    cover=src[src.index("theorem checked_cover"):]
    args.source.write_text(out+cover)


if __name__=="__main__":
    main()

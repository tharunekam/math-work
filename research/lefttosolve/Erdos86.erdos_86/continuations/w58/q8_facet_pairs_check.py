"""Independently reconstruct the fixed-facet witness and a three-facet pilot."""
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import hashlib
import subprocess


def all_edges(n):
    return [(x,x^(1<<i)) for i in range(n) for x in range(1<<n) if not x & (1<<i)]


def selected(mask):
    return {e for i,e in enumerate(all_edges(7)) if mask>>i&1}


def translate(edges, t):
    return {tuple(sorted((x^t,y^t))) for x,y in edges}


def maximum_matching(edges):
    left={v:[] for v in range(128) if v.bit_count()%2==0}
    for x,y in edges:
        if x.bit_count()%2:x,y=y,x
        left[x].append(y)
    partners={}
    def visit(v,seen):
        for y in left[v]:
            if y in seen:continue
            seen.add(y)
            if y not in partners or visit(partners[y],seen):
                partners[y]=v
                return True
        return False
    return sum(visit(v,set()) for v in left)


def report(text):
    last=text.splitlines()[-1].split()
    assert last[0]=="maximum"
    return dict(zip(last[::2],last[1::2]))


def verify_witness(masks,receipt):
    rec=report(receipt)
    i=int(rec["first_index"]);j=int(rec["second_index"]);t=int(rec["translated_by"])
    low=selected(masks[i]);up=translate(selected(masks[j]),t)
    ev=int(rec["independent_even"],16);od=int(rec["independent_odd"],16)
    sites={x for x in range(128) if ((od if x.bit_count()%2 else ev)>>(x&63))&1}
    assert not any(x in sites and y in sites for x,y in low&up)
    size=maximum_matching(low&up)
    assert len(sites)+size==128
    graph=low|{(x+128,y+128) for x,y in up}|{(x,x+128) for x in sites}
    assert len(graph)==int(rec["maximum"])==736-size
    counts=[0]*5
    for i,j in combinations(range(8),2):
        a,b=1<<i,1<<j
        for x in range(256):
            if x & (a|b):continue
            square={(x,x+a),(x,x+b),(x+a,x+a+b),(x+b,x+a+b)}
            counts[len(square&graph)]+=1
    assert sum(counts)==1792 and not counts[4]
    print("full witness edges",len(graph),"matching",size,"independent sites",len(sites),
          "face histogram",counts)


def pilot(masks, exe):
    indices=[0,len(masks)//2,len(masks)-1]
    sample=[selected(masks[i]) for i in indices]
    upper=-1
    for i,a in enumerate(sample):
        for b in sample[i:]:
            for t in range(128):
                upper=max(upper,736-maximum_matching(a&translate(b,t)))
    with TemporaryDirectory() as folder:
        p=Path(folder)/'facets.txt'
        p.write_text(''.join(f'{masks[i]:x}\n' for i in indices))
        out=subprocess.check_output([str(exe.resolve()),str(p),'0','3','0'],text=True)
    assert int(report(out)["maximum"])==upper
    print("pilot indices",indices,"independent exact matchings",6*128,"joint maximum",upper)


def relabel_pilot(masks, exe):
    def swap(v):
        b=((v>>1)^v)&1
        return v^(3*b)
    sample=[selected(masks[0]),{tuple(sorted((swap(x),swap(y)))) for x,y in selected(masks[-1])}]
    assert sample[1]!=selected(masks[-1])
    edges=all_edges(7)
    encoded=[sum((e in g)<<i for i,e in enumerate(edges)) for g in sample]
    maxima=[max(736-maximum_matching(sample[0]&translate(g,t)) for t in range(128)) for g in sample]
    with TemporaryDirectory() as folder:
        p=Path(folder)/'relabeled.txt'
        p.write_text(''.join(f'{m:x}\n' for m in encoded))
        out=subprocess.check_output([str(exe.resolve()),str(p),'0','1','0'],text=True)
    assert int(report(out)["maximum"])==max(maxima)
    print("fixed mask 0, mask 543 with coordinates 0 and 1 exchanged:",
          "128-translation maximum",maxima[1],"two-pair C++ comparison",max(maxima))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("masks",type=Path);parser.add_argument("receipt",type=Path)
    parser.add_argument("executable",type=Path)
    args=parser.parse_args()
    raw=args.masks.read_bytes()
    masks=[int(s,16) for s in raw.splitlines()]
    assert len(masks)==len(set(masks))==544
    print("facet catalogue sha256",hashlib.sha256(raw).hexdigest())
    verify_witness(masks,args.receipt.read_text())
    pilot(masks,args.executable)
    relabel_pilot(masks,args.executable)


if __name__=='__main__':
    main()

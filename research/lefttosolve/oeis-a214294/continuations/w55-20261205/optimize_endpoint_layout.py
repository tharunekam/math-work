"""Compare exact random-access column-plane encodings for the m6 endpoint DAG.
No symmetry or physical-state reduction: every one of the original wires is checked."""
import bisect, hashlib, itertools, json, pathlib, runpy, sys

def encode(nodes,levels,blocksize):
    directory=[]
    planes=[]
    starts=[]
    differential=0
    for lev in levels[1:]:
        for mask, group in itertools.groupby(lev[1:],key=lambda n:sum((1<<d) for d,v in enumerate(nodes[n]) if v)):
            group=list(group)
            assert group==list(range(group[0],group[0]+len(group))) and 0<mask<16
            digits=[d for d in range(4) if mask>>d&1]
            starts.append(group[0])
            directory.append(group[0] | mask<<15 | len(planes)<<19)
            assert group[0]<32768 and len(planes)<2**16
            for at in range(0,len(group),blocksize):
                ids=group[at:at+blocksize]
                for d in digits:
                    wires=[nodes[n][d] for n in ids]
                    children=[v//32 for v in wires]
                    costs=[v%32 for v in wires]
                    cw=max(costs).bit_length()
                    assert cw<=4
                    base=min(children)
                    absolute=[((c-base)<<cw)|v for c,v in zip(children,costs)]
                    prev=children[0]
                    diffs=[]
                    for c,v in zip(children,costs):
                        diff=c-prev
                        zig=2*diff if diff>=0 else -2*diff-1
                        diffs.append((zig<<cw)|v)
                        prev=c
                    aw=max(absolute).bit_length()
                    dw=max(diffs).bit_length()
                    if dw<aw:
                        base=children[0]
                        width=dw
                        values=diffs
                        mode=1
                        differential+=1
                    else:
                        width=aw
                        values=absolute
                        mode=0
                    assert width<32 and base<32768
                    packed=width | base<<5 | cw<<20 | mode<<23
                    packed |= sum(v<<(24+width*i) for i,v in enumerate(values))
                    planes.append(packed)
    assert len(directory)<512
    assert len(planes)<2**16
    def lookup(n,d):
        if n<2 or n>=len(nodes) or d>=4:return 0
        k=bisect.bisect_right(starts,n)-1
        z=directory[k]
        start=z&32767
        mask=(z>>15)&15
        if not mask>>d&1:return 0
        local=n-start
        idx=(z>>19)+(local//blocksize)*mask.bit_count()+(mask&((1<<d)-1)).bit_count()
        p=planes[idx]
        row=local%blocksize
        w=p&31
        base=(p>>5)&32767
        c=(p>>20)&7
        def item(i):return (p>>(24+w*i))&((1<<w)-1)
        x=item(row)
        if p>>23&1:
            for i in range(row+1):
                delta=item(i)>>c
                base+=delta//2 if delta%2==0 else -(delta//2)-1
        else:
            base+=x>>c
        return 32*base+(x&((1<<c)-1))
    assert all(lookup(n,d)==v for n,row in enumerate(nodes) for d,v in enumerate(row))
    return directory,planes,differential

def arr(name,values,per_line):
    lines=[", ".join(hex(v) for v in values[i:i+per_line]) for i in range(0,len(values),per_line)]
    return "private def "+name+" : Array Nat := #[\n  "+",\n  ".join(lines)+"\n]\n"

def render(directory,planes,blocksize):
    parts=[arr("directory",directory,8)]
    names=[]
    for i in range(0,len(planes),128):
        name=f"plane{i//128}"
        names.append(name)
        parts.append(arr(name,planes[i:i+128],4))
    parts.append("private def planes : Array (Array Nat) := #["+ ", ".join(names)+"]\n")
    parts.append("""
private def start (i : Nat) : Nat := (directory[i]?.getD 0)%32768

private def locate (n : Nat) : Nat → Nat → Nat → Nat
  | 0,lo,_ => lo
  | fuel+1,lo,hi =>
    if hi≤lo+1 then lo else
      let m := (lo+hi)/2
      if start m≤n then locate n fuel m hi else locate n fuel lo m

private def rank (m d : Nat) : Nat :=
  ((List.range d).filter (fun j => m.testBit j)).length

private def plane (i : Nat) : Nat :=
  (planes[i/128]?.getD #[])[i%128]?.getD 0

private def item (p w i : Nat) : Nat := (p >>> (24+w*i))%2^w

def access (n d : Nat) : Nat :=
  if n<2 ∨ n≥NODECOUNT ∨ d≥4 then 0 else
    let z := directory[locate n 9 0 directory.size]?.getD 0
    let m := (z >>> 15)%16
    if !m.testBit d then 0 else
      let local := n-z%32768
      let idx := (z >>> 19)+(local/BLOCKSIZE)*rank m 4+rank m d
      let p := plane idx
      let w := p%32
      let b := (p >>> 5)%32768
      let c := (p >>> 20)%8
      let row := local%BLOCKSIZE
      let x := item p w row
      let child := if p.testBit 23 then
        (List.range (row+1)).foldl (fun child i =>
          let delta := (item p w i)/2^c
          if delta%2=0 then child+delta/2 else child-(delta/2+1)) b
        else b+x/2^c
      32*child+x%2^c
""".replace("BLOCKSIZE",str(blocksize)).replace("NODECOUNT","26937"))
    return "\n".join(parts)

def main():
    packet,out=map(pathlib.Path,sys.argv[1:3])
    saved=sys.argv
    sys.argv=[str(pathlib.Path(__file__).with_name("terminal_audit.py")),str(packet)]
    data=runpy.run_path(sys.argv[0])
    sys.argv=saved
    nodes,levels=data["nodes"],data["levels"]
    candidates=[]
    for b in (8,16,24,32,48,64):
        directory,planes,delta=encode(nodes,levels,b)
        source=render(directory,planes,b)
        candidates.append((len(source.encode()),b,source,{"blocksize":b,"directory":len(directory),"planes":len(planes),"differential_planes":delta,"access_source_bytes":len(source.encode()),"max_prefix_scan":b}))
    # Choose the smallest layout with at most 32 prefix steps, to avoid a
    # source-size improvement purchased with unbounded kernel lookup work.
    best=min((x for x in candidates if x[1]<=32),key=lambda x:x[0])
    out.mkdir(parents=True,exist_ok=True)
    path=out/"EndpointAccessBody.lean"
    path.write_text(best[2])
    receipt={"candidates":[x[3] for x in candidates],"selected":best[3],
      "source_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),
      "wire_roundtrip_count":4*len(nodes),"scope":"random-access layout only; exact Lean terminal and predecessor proofs separate"}
    (out/"optimized-layout-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt,sort_keys=True))

if __name__=="__main__":
    main()

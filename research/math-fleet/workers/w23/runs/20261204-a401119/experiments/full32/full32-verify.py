"""Independent replay of a single full32-slice TSV. No lookup table for tower powers."""
import collections, csv, hashlib, io, json, pathlib, statistics, sys, time
K=65581; Q=65536; A=Q-1; B=Q+1; M=Q*Q-1
def require(ok,msg):
    if not ok: raise ValueError(msg)
def red(v):
    while v.bit_length()>16: v ^= K << (v.bit_length()-17)
    return v
def km(a,b):
    v=0
    while b:
        k=b&-b; v ^= a << (k.bit_length()-1); b-=k
    return red(v)
def power(x,n,mul):
    y=1
    for bit in bin(n)[2:]:
        y=mul(y,y)
        if bit=="1": y=mul(y,x)
    return y
def kp(x,n): return power(x,n,km)
def trace(a):
    acc=0
    for _ in range(16): acc^=a; a=km(a,a)
    return acc
def polyrem(v,w):
    while v.bit_length()>=w.bit_length(): v ^= w << (v.bit_length()-w.bit_length())
    return v
def pgcd(v,w):
    while w: v,w=w,polyrem(v,w)
    return v
def pack(a,b): return a|b<<16
def main():
    if len(sys.argv)!=4: raise SystemExit("usage: full32-verify.py full32-slopes.tsv input.tsv output-replay.json")
    started=time.monotonic(); slopes,path,report=map(pathlib.Path,sys.argv[1:])
    raw=slopes.read_bytes(); gsha=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    require(gsha=="d780d4eba1ee0c8d15a6f629a47896b41b8390a7","unpinned inventory")
    inventory=[(int(r["s"]),int(r["normalized_exponent"])) for r in csv.DictReader(io.StringIO(raw.decode()),delimiter="\t")]
    doc=path.read_text().splitlines(); hdr=dict(line[2:].split("\t",1) for line in doc if line.startswith("# "))
    rows=list(csv.DictReader((line for line in doc if not line.startswith("#")),delimiter="\t"))
    require(hdr["schema"]=="A401119-n32-trace1-v1" and int(hdr["subfield_poly"])==K,"wrong field")
    eta=int(hdr["eta"]); tor=int(hdr["torus_generator"])
    require(eta==2048 and tor==396498851,"unexpected model")
    require(kp(2,Q)==2 and pgcd(kp(2,256)^2,K)==1 and all(kp(2,A//p)!=1 for p in (3,5,17,257)),"base field verification")
    require(trace(eta)==1,"quadratic reducible")
    def tm(x,y):
        a,b=x&A,x>>16; c,d=y&A,y>>16
        bd=km(b,d)
        return pack(km(a,c)^km(eta,bd),km(a,d)^km(b,c)^bd)
    def tp(x,e): return power(x,e,tm)
    require(tp(Q,Q)==(Q^1) and tp(tor,B)==1 and tor!=1,"extension or torus invalid")
    def base_pairs(b):
        if b==0: return 0
        if b==1: return 2
        return int(trace(kp(b,A-1))==0)
    for x in (0,1):
        require(tp(x,M-1)^tp(x^1,M-1)==1,"exceptional inverse pair")
    require(trace(1)==0 and base_pairs(1)==2,"remaining exceptional pair")
    count,ident=int(hdr["count"]),int(hdr["id"])
    if hdr["mode"]=="pilot":
        require((count,ident)==(128,0),"wrong pilot")
        force={i for i,(s,_) in enumerate(inventory) if s in (2,3,256)}
        want=force|{((2*j+1)*len(inventory))//248 for j in range(124)}
        j=0
        while len(want)<127: want.add(j); j+=1
        ids=[M,*sorted(want)]
    elif hdr["mode"]=="shard": ids=list(range(ident,len(inventory),count))
    else: raise ValueError("unknown mode")
    require(len(inventory)==16384 and len(rows)==len(set(int(r["index"]) for r in rows)),"duplicate/missing inventory")
    require([int(r["index"]) for r in rows]==ids[:len(rows)],"wrong rows/schedule")
    counts=collections.Counter(); rejects=[]; unresolved=[]; samples=[]; positive_control=False; replay=0
    for r in rows:
        idx,s,d,steps,k,b,x,y,z=map(lambda key:int(r[key]),("index","slope","exponent","trace_pairs_checked","base_pairs_at_b","output","pair_x","pair_y","pair_z"))
        require(((s,d)==(1,M-1) if idx==M else (s,d)==inventory[idx]),"exponent not on schedule")
        require(d%A==A-1 and d%B==(B-s) and 1<=steps<=Q//2,"bad normalized exponent or step count")
        if r["status"]=="UNRESOLVED_AFTER_COMPLETE_SLICE":
            require(steps==Q//2 and k==b==x==y==z==0,"bad unresolved row")
            unresolved.append([idx,s,d])
            if s==1: positive_control=True
            continue
        require(r["status"]=="REJECT_VERIFIED" and s!=1 and 0<b<Q,"bad rejection")
        require(len({x,x^1,y,y^1,z,z^1})==6 and all((v&1)==0 for v in (x,y,z)),"not disjoint canonical pairs")
        require(k==base_pairs(b)==sum(v<Q for v in (x,y,z)),"base/tower classification")
        for v in (x,y,z):
            require(0<=v<Q*Q and (v>>16) in (0,1),"wrong input slice")
            if v>=Q:
                require(tp(v,Q)==v^1,"wrong relative trace")
            require((tp(v,d)^tp(v^1,d))==b,"full tower power witness failure")
            replay+=2
        rejects.append(idx); samples.append(steps); counts[f"base{k}_plus_trace{3-k}"]+=1
    require(int(hdr["scheduled"])==len(ids) and int(hdr["processed"])==len(rows) and int(hdr["unprocessed"])==len(ids)-len(rows) and int(hdr["rejected"])==len(rejects) and int(hdr["unresolved_after_slice"])==len(unresolved),"totals inconsistent")
    require(int(hdr["trace_pairs_evaluated"])==sum(samples)+len(unresolved)*(Q//2),"sample count mismatch")
    out={"schema":"A401119-n32-trace1-replay-v1","field":{"base_poly":K,"quadratic_eta":eta,"norm_one_generator":tor},"inventory_git_blob":gsha,"source_tsv_sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"mode":hdr["mode"],"count":count,"id":ident,"scheduled":len(ids),"processed":len(rows),"reject_verified":len(rejects),"unresolved_after_complete_slice":unresolved,"unprocessed_indices":ids[len(rows):],"standard_inverse_control_pass":positive_control,"witness_powers_recomputed":replay,"collision_types":dict(sorted(counts.items())),"rejected_trace_pairs":{"min":min(samples),"median":statistics.median(samples),"mean":statistics.mean(samples),"max":max(samples),"sum":sum(samples)} if samples else {},"total_trace_pairs_evaluated":int(hdr["trace_pairs_evaluated"]),"seconds":time.monotonic()-started}
    report.write_text(json.dumps(out,indent=2)+"\n")
if __name__=="__main__": main()

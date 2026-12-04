#!/usr/bin/env python3
"""Emit kernel RUP probes or a sharded proof from a hash-pinned CNF/LRAT archive."""
import argparse,hashlib,json,tarfile
from pathlib import Path

ARCHIVE="aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612"
CNF="7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839"
LRAT="cf02ae24978ef32d7808d20ee6757ee9ac489f734fa608b233b90973a06a2cce"
NS="Packing35.CatalogRupReview"
CORE="Packing35.CatalogRupCore"
def need(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def pack(xs,w):
    need(len(xs)<65536 and all(0<=x<2**w for x in xs),"packing bounds")
    n=0
    for x in reversed(xs): n=(n<<w)|x
    return len(xs)|(n<<16)
def unpack(n,w):
    length=n&65535;n>>=16;xs=[]
    for _ in range(length): xs.append(n&((1<<w)-1));n>>=w
    need(n==0,"high bits");return xs
def trie(xs):
    need(bool(xs),"empty trie")
    if len(xs)==1:return "(.leaf 0x%x)"%xs[0]
    return "(.fork "+trie(xs[::2])+" "+trie(xs[1::2])+")"
def inputs(path):
    need(sha(path.read_bytes())==ARCHIVE,"archive SHA")
    with tarfile.open(path,"r:gz") as t:
        def read(name,digest,size):
            m=t.getmember(name);need(m.isfile() and m.size==size,"member metadata")
            b=t.extractfile(m).read();need(sha(b)==digest,"member SHA");return b
        cnf=read("catalog-proof.cnf",CNF,722828)
        lrat=read("catalog-proof.lrat",LRAT,9135355)
    lines=cnf.splitlines()
    need(lines[0]==b"p cnf 2308 56519" and len(lines)==56520,"header")
    clauses=[]
    for line in lines[1:]:
        r=tuple(map(int,line.split()))
        need(r[-1]==0 and all(0<abs(x)<=2308 for x in r[:-1]),"input literals")
        clauses.append(r[:-1])
    ids={i+1:i for i in range(56519)};live=set(ids);hints=[];original=[];last=56519
    for line in lrat.splitlines():
        words=line.split()
        if not words or words[0]==b"c":continue
        if words[1]==b"d":
            need(words[-1]==b"0","deletion terminator")
            for i in map(int,words[2:-1]):
                need(i>0 and i in live,"inactive deletion");live.remove(i)
            continue
        r=list(map(int,words));i=r[0];end=r.index(0,1)
        need(i>last and r[-1]==0,"addition order");last=i
        c=tuple(r[1:end]);hs=r[end+1:-1]
        need(all(0<abs(x)<=2308 for x in c),"new literals")
        need(hs and all(h>0 and h in live for h in hs),"positive live hints")
        dense=len(clauses);dh=[ids[h] for h in hs]
        need(all(h<dense for h in dh),"backwards dense hints")
        # This reproduces the exact accepted go check, with the same denied-literal state.
        denied=set(c);conflict=False
        for k,h in enumerate(dh):
            free=[x for x in clauses[h] if x not in denied]
            if not free:
                need(k==len(dh)-1,"hint after conflict");conflict=True;break
            need(len(free)==1,"nonunit hint");denied.add(-free[0])
        need(conflict,"no final conflict")
        ids[i]=dense;live.add(i);clauses.append(c);hints.append(dh);original.append(i)
    need(len(hints)==19836 and clauses[-1]==() and original[-1]==95902,"refutation shape")
    need(sum(map(len,hints))==1183030 and len(hints[16595])==1186,"hint inventory")
    return clauses,hints,original

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    p.add_argument("--mode",choices=["probes","all"],default="probes")
    p.add_argument("--chunk",type=int,default=256)
    p.add_argument("--group",type=int,default=8)
    a=p.parse_args();need(0<a.chunk<=1024 and 0<a.group<=16,"shard bounds")
    clauses,hints,original=inputs(a.archive)
    pc=[pack([2*abs(x)+int(x>0) for x in c],13) for c in clauses]
    ph=[pack(h,17) for h in hints]
    need(all(unpack(n,13)==[2*abs(x)+int(x>0) for x in c] for n,c in zip(pc,clauses)),"clause roundtrip")
    need(all(unpack(n,17)==h for n,h in zip(ph,hints)),"hint roundtrip")
    a.output.mkdir(parents=True,exist_ok=False);files={};modules=[];reports=[]
    def write(name,s):
        b=s.encode();(a.output/(name+".lean")).write_bytes(b)
        files[name+".lean"]={"bytes":len(b),"sha256":sha(b)};modules.append(name)
    data_header="import CatalogRup35Review\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 100000000\n\nnamespace "+NS+"\n"
    for name,values,var in [("CatalogInput35",pc[:56519],"inputClauses"),("CatalogDerived35",pc[56519:],"derivedClauses"),("CatalogHints35",ph,"proofHints")]:
        write(name,data_header+"\ndef "+var+" : NatTrie :=\n"+trie(values)+"\n\nend "+NS+"\n")
    write("CatalogDatabase35","import CatalogInput35\nimport CatalogDerived35\nimport CatalogHints35\n\nnamespace "+NS+"\n\ndef catalogDB (i : Nat) : "+CORE+".Clause :=\n  if i < 56519 then decodeClause (inputClauses.get i)\n  else decodeClause (derivedClauses.get (i - 56519))\n\ndef catalogHints (i : Nat) : List Nat := decodeHints (proofHints.get (i - 56519))\n\nend "+NS+"\n")
    header="import CatalogDatabase35\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 1000000000\nnamespace "+NS+"\n"
    for label,start,count in [("First",0,8),("Worst",16595,1)]:
        name="probe_"+label.lower()
        write("CatalogProbe"+label+"35",header+"theorem "+name+" : "+CORE+".scan (step catalogDB catalogHints) "+str(56519+start)+" "+str(count)+" = true := by\n  decide +kernel\n#print axioms "+name+"\nend "+NS+"\n")
        reports.append(NS+"."+name)
    chunks=[]
    for start in range(0,19836,a.chunk):
        count=min(a.chunk,19836-start)
        chunks.append({"start":start,"count":count,"dense_start":56519+start,"original_first":original[start],"original_last":original[start+count-1],"hints":sum(map(len,hints[start:start+count]))})
    if a.mode=="all":
        groups=[]
        for i in range(0,len(chunks),a.group):
            block=chunks[i:i+a.group];name="CatalogProofGroup%03d"%(i//a.group);groups.append(name);body=header
            for c in block:
                n="checked_%05d"%c["start"];reports.append(NS+"."+n)
                body+="theorem "+n+" : "+CORE+".scan (step catalogDB catalogHints) "+str(c["dense_start"])+" "+str(c["count"])+" = true := by\n  decide +kernel\n#print axioms "+n+"\n"
            write(name,body+"end "+NS+"\n")
        term="checked_%05d"%chunks[-1]["start"]
        for c in reversed(chunks[:-1]):
            term="("+CORE+".scan_append (a := %d) (k := %d) (l := %d) checked_%05d %s)"%(c["dense_start"],c["count"],19836-c["start"]-c["count"],c["start"],term)
        write("CatalogRefutation35","".join("import "+g+"\n" for g in groups)+"\nnamespace "+NS+"\ntheorem catalog_refutation : "+CORE+".Impossible catalogDB 56519 := by\n  apply impossible (hints := catalogHints) (count := 19836)\n  · exact "+term+"\n  · decide +kernel\n  · decide\n#print axioms catalog_refutation\nend "+NS+"\n")
        reports.append(NS+".catalog_refutation")
    manifest={"mode":a.mode,"archive_sha256":ARCHIVE,"cnf_sha256":CNF,"lrat_sha256":LRAT,"input_clauses":56519,"derived_clauses":19836,"hints":1183030,"final_dense_index":76354,"original_empty_id":95902,"literal_width":13,"hint_width":17,"length_width":16,"positive_monotone_replay_passed":True,"all_entry_roundtrips_passed":True,"kernel_checked":False,"official_checked":False,"full_root_accepted":False,"ordered_modules":["CatalogRupCore","CatalogRup35Review"]+modules,"required_reports":[NS+".step_sound",NS+".impossible"]+reports,"chunks":chunks,"files":files}
    (a.output/"GENERATION.json").write_text(json.dumps(manifest,indent=2)+"\n")
    print(json.dumps({k:v for k,v in manifest.items() if k not in ("chunks","files")},indent=2))
if __name__=="__main__":main()

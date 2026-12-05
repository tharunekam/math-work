"""Inspect source-owned Git heads, the complete canonical reduction closure and both fleet registries."""
import concurrent.futures as cf, datetime as dt, gzip, hashlib, base64, json, os, pathlib, re, subprocess
ID="Erdos1191.erdos_1191.parts.i"
HEADS=[[1857,"dk8827/open-math-agents","6a00ac27875cc560ff06ed68bc53396662a2e235",1],[3994,"nijv/open-math-agents","16b585ac7a33db4de9dc58a3788166a91443b6cd",1],[5232,"kenanwienberg/open-math-agents","2fff283b61a693a0fcbe25061d4a006b7fe9641c",1],[110222,"dogaozden/open-math-agents","08e51a48288e618c7bce938cff6399249fca1370",1],[110259,"dogaozden/open-math-agents","2d33d9c29bd6c51308e2682fbe8a6cfaeccd9a19",1],[110753,"moltobenegesserit/open-math-agents","80d96119dff79eaeeb41459913775f780d4e73f1",1],[127309,"ehsanmok/open-math-agents","8af37d305e33fe460c6e6f87b80dda76cea3dbda",1],[127856,"ehsanmok/open-math-agents","6465f228b5952d87f1c1cc28aecabfa1892db462",1],[133724,"DavidZag/open-math-agents","31816b48fe10ac2faba0e1085da7235029f6c926",1],[149983,"jhkchan/open-math-agents","452ec2f4545d41cb88c569ed75a65f371e6cbcf5",1],[175100,"hafidh561/open-math-agents","f1aff8f2402833e20dde26de96a55c880a7ce4f7",1],[178850,"faddat/open-math-agents","91373acab22916e6c76539e7c7dc9d69343dab54",1],[179996,"faddat/open-math-agents","292536c955392daee505db8c185f5cf03560bd2a",1],[180056,"ryanchard/open-math-agents","4835e2de7da8ce3318ca10ea49d6f635ca04a7ac",1],[182100,"jhkchan/open-math-agents","68d179cf49977ddf8a9588686ef138db329df44b",2],[182218,"faddat/open-math-agents","334c307b3941a9404de5df645f0355c87ebc1460",4],[182345,"AlexZander-666/open-math-agents","4c13a9562b81fa4dafe75d02a628f6f2154c672c",1],[182378,"ryanchard/open-math-agents","c1c28dee5e03710f6518637c0dedcafeb90145b3",6],[182448,"jan-jaja/open-math-agents","739f3461f931712c21d6fedeaaa3a498a42317b8",1],[182575,"Matthew-Eucaristo/open-math-agents","351c0307f99bab87eda6c1607fb518640c1a8846",1],[183265,"faddat/open-math-agents","5af433d4cdbfaa9bb80ab118ea0eb94c6866168b",15],[183621,"ryanchard/open-math-agents","ef04bdfbdbdce2553790604fa7332505b46edc71",45],[186170,"Oceanswave/open-math-agents","e6e3f333851f5bf1de6d5ef8f0ad6046a780f259",20],[186897,"asieke/open-math-agents","4a0fbe60ec17d1a44531c3f52ade8c62ddc08a7b",62],[187111,"xor2k/open-math-agents","765c9a9421bf9685f6f0ff36aa510e83226cd310",200],[187157,"xor2k/open-math-agents","bff14d15a78bf22bcd7e3cca6f0188e2bcbc4b46",94],[188235,"warptune/open-math-agents","db0337dc74be4bb9857f74861976370bfc0162aa",17],[188761,"jarrettbranch/open-math-agents","080b7e332dcc7be9dba1013ba07e763a16e6a7e2",100],[188797,"Matthew-Eucaristo/open-math-agents","547950e347355ca0ffe4005f8409a7e166dcfaab",41],[188866,"daniel0tgc/open-math-agents","5fe68c8dffb32e253c0f024b273e209fee50da85",200],[188912,"ordinarybob/open-math-agents","f94bb3128a640c914f7f7c0ff6638bffca279448",16],[192098,"xor2k/open-math-agents","bb29e3fa4ada667133bb39ed09f643f1e0608615",199],[192259,"walterreade/open-math-agents","2a7afaa96a1f99f0c416d70c8786f2078f5a4858",10],[192800,"DiscoCharlie/open-math-agents","ef6a314f451d110b08cb416efbdb694c3b6366ae",20],[192808,"DiscoCharlie/open-math-agents","87b2a1a174b7c980c7f4c05b42bdb955f599fcaf",20],[194947,"58trgrgy2s-oss/open-math-agents","25f16871af0c1932d16401367c40318bc3a49739",20],[195859,"alexwcraig/open-math-agents","170adf602ef63740d5702943cf0061ef71fcd6c4",7]]
UP="lefttosolve2/open-math-agents"; F="tharunekam/open-math-agents"; W="tharunekam/math-work"
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def sh(args,timeout=150,check=True):
    p=subprocess.run(args,capture_output=True,timeout=timeout)
    if check and p.returncode:raise RuntimeError(p.stderr.decode(errors="replace")[-260:])
    return p
def git(path,*args,**kw):return sh(["git","-C",str(path),*args],**kw)
def remote(repo):return "https://github.com/"+repo+".git"
def init(path,repo):
    pathlib.Path(path).mkdir(exist_ok=True);git(path,"init","--bare","-q");git(path,"remote","add","origin",remote(repo));git(path,"config","remote.origin.promisor","true");git(path,"config","remote.origin.partialclonefilter","blob:none");git(path,"config","gc.auto","0")
def fetch(path,refs,depth=1):
    return git(path,"-c","protocol.version=2","fetch","--quiet","--no-tags","--no-write-fetch-head","--filter=blob:none","--depth="+str(depth),"origin",*refs,timeout=240)
def ls(repo,*patterns):
    out=sh(["git","ls-remote",remote(repo),*patterns]).stdout.decode()
    return {line.split()[1]:line.split()[0] for line in out.splitlines() if len(line.split())==2}
def obj(path,rev):return git(path,"cat-file","-p",rev).stdout
def blob(path,sha):
    b=obj(path,sha);assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==sha;return b
def tree(path,head,prefixes):
    o={}
    for prefix in prefixes:
        x=git(path,"ls-tree",head,prefix).stdout
        if not x:continue
        tr=x.decode().split()[2]
        s=git(path,"ls-tree",tr).stdout
        matched={}
        for line in s.splitlines():
            modekind,name=line.split(b"\t",1)
            if re.fullmatch(re.escape(ID.encode())+rb"(?:\.[RH]\d+)*\.lean",name):
                matched[prefix+"/"+name.decode()]=modekind.split()[-1].decode()
        o[prefix]={"tree":tr,"files":matched}
    return o
def canon():
    init("canonical",UP);head=ls(UP,"refs/heads/main")["refs/heads/main"];fetch("canonical",[head]);sy=tree("canonical",head,["proofs","reductions"])
    files={p:b for x in sy.values() for p,b in x["files"].items()};reduction={};sources={};flags=[]
    for path,b in files.items():
        if not path.startswith("reductions/"):continue
        s=blob("canonical",b).decode();sources[path]=s
        rid=path[11:-5];parent=rid.rsplit(".R",1)[0]
        names=sorted({int(i) for i in re.findall(r"(?m)^\s*(?:def|abbrev)\s+H(\d+)\b",s)})
        tail=re.search(r"(?ms)^\s*theorem\s+main\b(.*?)\s*:=\s*by",s)
        if not names or not tail or not all(re.search(r"\bH"+str(i)+r"\b",tail.group(1)) for i in names):flags.append(rid)
        reduction[rid]={"parent":parent,"children":[rid+".H"+str(i) for i in names],"main":(" ".join(tail.group(1).split()) if tail else None),"blob":b}
    def close(node):
        b=files.get("proofs/"+node+".lean");alts={}
        for id,r in reduction.items():
            if r["parent"]!=node:continue
            kids=[close(c) for c in r["children"]]
            alts[id]={"complete":id not in flags and bool(kids) and all(x["closed"] for x in kids),"children":kids}
        return {"id":node,"proof_blob":b,"closed":bool(b or any(c["complete"] for c in alts.values())),"alternatives":alts}
    return {"head":head,"trees":sy,"files":files,"reductions":reduction,"parse_flags":flags,"closure":close(ID),"source":sources}
def state():
    init("registry",W);refs=ls(W,"refs/heads/research/math-fleet/w*","refs/heads/math-fleet-control","refs/heads/agent-operations")
    refs={k:v for k,v in refs.items() if re.search(r"/w\d+$",k) or k in ["refs/heads/agent-operations","refs/heads/math-fleet-control"]}
    fetch("registry",list(set(refs.values())))
    results={}
    for ref,oid in sorted(refs.items()):
        tag=ref.rsplit("/",1)[-1]
        path=("research/math-fleet/CONTROL.json" if tag=="math-fleet-control" else "research/agent-operations/CONTROL.json" if tag=="agent-operations" else f"research/math-fleet/workers/{tag}/STATE.json")
        b=git("registry","rev-parse","--verify",oid+":"+path,check=False)
        rec={"head":oid,"path":path}
        if b.returncode==0:
            sha=b.stdout.decode().strip();rec["blob"]=sha
            try:
                v=json.loads(blob("registry",sha));rec["exact_mentions"]=[]
                def walk(x,trail):
                    if isinstance(x,dict):
                        for k,t in x.items():
                            if k.split(":")[-1].lower()==ID.lower():rec["exact_mentions"].append({"field":trail+[k],"value":t})
                            elif isinstance(t,str) and t.lower()==ID.lower():rec["exact_mentions"].append({"field":trail+[k],"value":t,"status":{z:x.get(z) for z in ["status","owner","generation","timestamp"] if z in x}})
                            else:walk(t,trail+[k])
                    elif isinstance(x,list):
                        for i,t in enumerate(x):walk(t,trail+[i])
                walk(v,[])
                if tag=="w69":rec["original_state"]=v
            except Exception as e:rec["gap"]=str(e)[:300]
        results[tag]=rec
    return results
def named(item):
    n,r,h,num=item;p="named-"+str(n);out={"repo":r,"head":h,"expected_changed_files":num}
    try:
        init(p,r);fetch(p,[h],2)
        assert git(p,"rev-parse","--verify",h+"^{commit}").stdout.decode().strip()==h
        parent=git(p,"rev-parse",h+"^").stdout.decode().strip();out["first_parent"]=parent
        diff=git(p,"diff","--no-renames","--name-only",parent,h).stdout.decode().splitlines()
        out["first_parent_changes_count"]=len(diff);out["matched_first_parent_changes"]=[d for d in diff if re.fullmatch(r"(?:proofs|reductions)/"+re.escape(ID)+r"(?:\.[RH]\d+)*\.lean",d)]
        out["source_tree"]=tree(p,h,["proofs","reductions"])
    except Exception as e:out["gap"]=str(e)[:300]
    return str(n),out
report={"run":os.environ["GITHUB_RUN_ID"],"start":iso(),"gaps":[]}
with cf.ThreadPoolExecutor(max_workers=6) as pool:
    a=pool.submit(canon);b=pool.submit(state);pr=list(pool.map(named,HEADS))
    for k,f in [("canonical",a),("registries",b)]:
        try:report[k]=f.result()
        except Exception as e:report["gaps"].append([k,str(e)[:340]])
report["named_PRs"]=dict(pr);report["finish"]=iso()
raw=(json.dumps(report,ensure_ascii=True,indent=2)+"\n").encode();pathlib.Path("released-w69-git.json").write_bytes(raw)
packed=base64.b64encode(gzip.compress(raw,mtime=0)).decode();print("W69_GIT_SHA",hashlib.sha256(raw).hexdigest())
for i in range(0,len(packed),6000):print("W69_GIT_CHUNK",i//6000,packed[i:i+6000])

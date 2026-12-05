"""Exact independent verification of the order-12 pair-degree LP frontier.
Only the Python standard library is required. No optimization solver is used.
"""
import argparse, gzip, hashlib, io, itertools, json, pathlib, tarfile

P=pathlib.Path
def require(x,s):
    if not x: raise ValueError(s)
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def read(path,sha):
    b=path.read_bytes(); require(git(b)==sha,"input digest "+path.name); return b
def mask(s): return sum((int(c)<<i) for i,c in enumerate(s))
V=range(12)
PAIRS=list(itertools.combinations(V,2))
TRIPLES=list(itertools.combinations(V,3))
P_RANK={e:i for i,e in enumerate(PAIRS)}
T13_RANK={e:i for i,e in enumerate(itertools.combinations(range(13),3))}

def inputs(folder):
    data=json.loads(gzip.decompress(read(folder/"parents.gz","a130e4c2d3ad8a460bc8e7f9000e299c83ea7cb4")))
    parents=[mask(s) for k in (134,135,136) for s in data["s12e"+str(k)]]
    children=[int(x["mask"]) for x in json.loads(read(folder/"children.json","4e677573ae2c98f083d3791280ca7a915accee6a"))]
    positive={}
    for line in read(folder/"trace.txt","a48f788d91208af3190b8e71f352fe7391bb2781").decode().splitlines():
        p,b,c,f=line.split(); pid,child,link,perm=int(p),int(c),mask(b),[int(x,16) for x in f]
        require(sorted(perm)==list(range(13)),"not a permutation")
        old=parents[pid]
        present=[e for i,e in enumerate(TRIPLES) if old>>i&1]
        present.extend(e+(12,) for i,e in enumerate(PAIRS) if link>>i&1)
        image=sum(1<<T13_RANK[tuple(sorted(perm[x] for x in e))] for e in present)
        require(len(present)==174 and image==children[child],"invalid positive isomorphism")
        require(link not in positive.setdefault(pid,{}),"duplicate classified link")
        positive[pid][link]=[child,perm]
    require(len(set(parents))==4974 and sum(map(len,positive.values()))==1036,"incomplete inputs")
    return parents,positive

def verify_nodes(c,base,goal,listed):
    old=[e for i,e in enumerate(TRIPLES) if base>>i&1]
    want=goal-len(old); missing=66-want
    triangles=[[P_RANK[p] for p in itertools.combinations(e,2)] for e in old]
    stars=[[i for i,p in enumerate(PAIRS) if u in p] for u in V]
    bounds=[max(0,want-sum(u in e for e in old)) for u in V]
    # The concatenation uses exactly the same row representation as in Lean.
    # Each coefficient counts an index at most once even if it is in both stars.
    families=stars+[stars[u]+stars[v] for u,v in PAIRS]
    bounds.extend(max(0,goal-102-sum(u in e or v in e for e in old)) for u,v in PAIRS)
    require(c["clauses"]==triangles and c["stars"]==families and c["lower"]==bounds,"incomplete degree or triangle model")
    require((c["n"],c["size"],c["need"],c["budget"],c["old_count"],c["goal"],c["pair_cap"])==(12,66,want,missing,len(old),goal,102),"wrong model dimensions")
    require([int(x) for x in c["listed"]]==listed,"incorrect excluded or missing positive masks")
    all_i=range(66)
    fixed=[(-1,1,q) for q in triangles]+[(-1,1,[i for i in all_i if m>>i&1]) for m in listed]
    fixed.extend((0,1,[i]) for i in all_i)
    fixed.extend((1,-1,[i]) for i in all_i)
    fixed.extend([(missing,-1,all_i),(-missing,1,all_i)])
    fixed.extend((len(set(q))-d,-1,tuple(sorted(set(q)))) for q,d in zip(families,bounds))
    nodes=c["nodes"]; visited=set(); leaves=0; stack=[(len(nodes)-1,(),0)]
    while stack:
        j,path,assigned=stack.pop()
        require(0<=j<len(nodes) and j not in visited,"repeated or invalid tree node")
        visited.add(j); node=nodes[j]
        if set(node)=={"split"}:
            i,left,right=node["split"]
            require(0<=i<66 and not (assigned>>i&1) and 0<=left<j and 0<=right<j and left!=right,"invalid split")
            stack.extend([(left,((0,-1,(i,)),)+path,assigned | (1<<i)),(right,((-1,1,(i,)),)+path,assigned | (1<<i))])
            continue
        require(set(node)=={"leaf"},"invalid node type")
        leaves+=1; constant=0; coeff=[0]*66; seen=set()
        for ri,w in node["leaf"]:
            require(type(ri) is int and type(w) is int and w>0 and ri not in seen and 0<=ri<len(path)+len(fixed),"invalid dual term")
            seen.add(ri);a,sign,support=path[ri] if ri<len(path) else fixed[ri-len(path)]
            constant+=a*w
            for i in support: coeff[i]+=sign*w
        require(constant<0 and not any(coeff),"non-contradictory dual leaf")
    require(len(visited)==len(nodes)==2*leaves-1,"incomplete decision partition")
    return len(nodes),leaves

def unpack(b):
    with tarfile.open(fileobj=io.BytesIO(b),mode="r:gz") as tar:
        return {name:tar.extractfile(name).read() for name in tar.getnames()}

def verify_case(b,expected,parents,positive):
    require(git(b)==expected["archive_git_blob"],"archive digest")
    content=unpack(b);r=json.loads(content["case.json"]);c=json.loads(content["certificate.json"])
    goal,idx=r["goal"],r["index"]; base=parents[idx]
    require(int(r["base"])==int(c["base"])==base and goal in (174,175) and (goal!=175 or idx>=4881),"parent roster mismatch")
    require(git(content["certificate.json"])==r["raw_git_blob"] and git(content[f"FleetHelpers/ThirteenE{goal}P{idx:04d}.lean"])==r["lean_git_blob"],"embedded object digest")
    actual=positive.get(idx,{}) if goal==174 else {}
    listed=sorted(actual)
    require(json.loads(content["maps.json"])==[[str(i),*actual[i]] for i in listed],"wrong positive trace")
    nodes,leaves=verify_nodes(c,base,goal,listed)
    require(nodes==r["nodes"] and leaves==r["leaves"] and len(listed)==r["listed"],"row totals mismatch")
    return dict(goal=goal,index=idx,nodes=nodes,leaves=leaves,listed=len(listed),archive_git_blob=git(b))

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("folder",type=P)
    p.add_argument("--goal",type=int,choices=[174,175]);p.add_argument("--require-complete",action="store_true");p.add_argument("--output",type=P)
    a=p.parse_args();parents,maps=inputs(a.folder)
    manifest=json.loads((a.folder/"index.json").read_bytes());rows=[]
    for obj in manifest["single_cases"]:
        if a.goal and obj["goal"]!=a.goal: continue
        path=a.folder/"single"/f"ThirteenE{obj['goal']}P{obj['index']:04d}.tar.gz"
        rows.append(verify_case(path.read_bytes(),obj,parents,maps))
    for obj in manifest["packets"]:
        if a.goal and obj["goal"]!=a.goal: continue
        path=a.folder/"packets"/f"E{obj['goal']}-{obj['indices'][0]:04d}.tar.gz"
        data=unpack(read(path,obj["archive_git_blob"]));packet=json.loads(data["index.json"])
        require(packet["indices"]==obj["indices"] and packet["goal"]==obj["goal"] and [r["index"] for r in packet["rows"]]==obj["indices"],"packet membership")
        for row in packet["rows"]:
            rows.append(verify_case(data[f"ThirteenE{row['goal']}P{row['index']:04d}.tar.gz"],row,parents,maps))
    rows.sort(key=lambda x:(x["goal"],x["index"]))
    require(len({(r["goal"],r["index"]) for r in rows})==len(rows),"duplicate case")
    if a.require_complete:
        wanted={(goal,i) for goal in (174,175) if not a.goal or a.goal==goal for i in range(4881 if goal==175 else 0,4974)}
        require(wanted=={(r["goal"],r["index"]) for r in rows},"coverage gap")
    summary=dict(schema="exact-pair-degree-replay-v1",goal=a.goal,expected_membership_fully_checked=a.require_complete,
        manifest_git_blob=git((a.folder/"index.json").read_bytes()),validator_git_blob=git(P(__file__).read_bytes()),
        cases=len(rows),nodes=sum(r["nodes"] for r in rows),leaves=sum(r["leaves"] for r in rows),listed=sum(r["listed"] for r in rows))
    if a.output:a.output.write_text(json.dumps(dict(summary,rows=rows),separators=(",",":"))+"\n")
    print(json.dumps(summary,sort_keys=True))
if __name__=="__main__": main()

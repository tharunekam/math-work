"""Independently verify exact signed-integer Farkas rows in packed hypergraph cases.

No LP, NumPy or Lean is used. A checked native certificate and a Lean kernel
receipt are distinct results. The optional full roster requires exact coverage.
"""
import argparse, hashlib, itertools, json, tarfile
from pathlib import Path

def require(x,message):
    if not x:
        raise ValueError(message)

def git(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def check(tree,mask):
    vertices=range(13)
    edges=list(itertools.combinations(vertices,3))
    pairs=list(itertools.combinations(vertices,2))
    pos={p:i for i,p in enumerate(pairs)}
    old=[e for j,e in enumerate(edges) if mask & (1<<j)]
    require((len(old),mask>>len(edges))==(174,0),"invalid representative mask")
    q=[[pos[p] for p in itertools.combinations(e,2)] for e in old]
    stars=[[i for i,p in enumerate(pairs) if u in p] for u in vertices]
    minimum=[47-sum(u in e for e in old) for u in vertices]
    require((tree["n"],tree["old_count"],tree["need"],tree["goal"],tree["size"],tree["budget"],tree["listed"])==
            (13,174,47,221,78,31,[]),"incompatible link parameters")
    require(tree["clauses"]==q and tree["stars"]==stars and tree["lower"]==minimum,"invalid triangle or vertex table")
    # Every row represents constant + sum of signed coefficients*x_i >= 0;
    # x_i is 1 iff the edge is absent. Use sparse (sign, support) for the row.
    fixed=[(-1,1,row) for row in q]
    fixed.extend((0,1,[i]) for i in range(78))
    fixed.extend((1,-1,[i]) for i in range(78))
    fixed.extend([(31,-1,range(78)),(-31,1,range(78))])
    fixed.extend((len(incident)-d,-1,incident) for incident,d in zip(stars,minimum))
    seen=set()
    nodes=tree["nodes"]
    stack=[(len(nodes)-1,(),frozenset())]
    leaves=0
    negatives=[]
    while stack:
        node,path,assigned=stack.pop()
        require(0<=node<len(nodes) and node not in seen,"duplicate node or invalid edge")
        seen.add(node)
        cur=nodes[node]
        if set(cur)=={"split"}:
            var,left,right=cur["split"]
            require(type(var) is int and 0<=var<78 and var not in assigned,"repeated decision or bad variable")
            require(0<=left<node and 0<=right<node and left!=right,"bad parent/child layout")
            nxt=assigned|{var}
            stack += [(left,((0,-1,[var]),)+path,nxt),(right,((-1,1,[var]),)+path,nxt)]
            continue
        require(set(cur)=={"leaf"},"not a branch or leaf")
        leaves+=1
        coeff=[0]*78
        constant=0
        used=set()
        for row_index,weight in cur["leaf"]:
            require(type(weight) is int and weight>0 and type(row_index) is int and 0<=row_index<len(path)+len(fixed),"invalid dual entry")
            require(row_index not in used,"duplicated dual coordinate")
            used.add(row_index)
            offset,sign,support=path[row_index] if row_index<len(path) else fixed[row_index-len(path)]
            constant+=weight*offset
            for x in support: coeff[x]+=weight*sign
        require(constant<0 and not any(coeff),"Farkas combination is not a negative constant")
        negatives.append(-constant)
    require(len(seen)==len(nodes) and len(nodes)==2*leaves-1,"incomplete binary decision tree")
    return dict(nodes=len(nodes),leaves=leaves,min_contradiction=min(negatives),max_contradiction=max(negatives))

def check_one(path):
    with tarfile.open(path,"r:gz") as tf:
        rec=json.load(tf.extractfile("case.json"))
        raw=tf.extractfile("certificate.json").read()
        lean=tf.extractfile("FleetHelpers/FourteenCase"+str(rec["index"]).zfill(3)+".lean").read()
        require(len(tf.getnames())==3,"unexpected archive members")
    for name,b in [("raw",raw),("lean",lean)]:
        require(git(b)==rec[name+"_git_blob"] and hashlib.sha256(b).hexdigest()==rec[name+"_sha256"],"embedded digest mismatch")
    data=json.loads(raw)
    require(rec["base"]==data["base"],"source mask mismatch")
    out=check(data,int(rec["base"]))
    require(out["nodes"]==rec["nodes"] and out["leaves"]==rec["leaves"],"archive shape mismatch")
    return dict(index=rec["index"],base=rec["base"],archive_git_blob=git(path.read_bytes()),raw_git_blob=git(raw),**out)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("archives",type=Path,nargs="+")
    p.add_argument("--roster",type=Path)
    p.add_argument("--output",type=Path)
    a=p.parse_args()
    rows=sorted((check_one(path) for path in a.archives),key=lambda r:r["index"])
    require(len({r["base"] for r in rows})==len({r["index"] for r in rows})==len(rows),"duplicate input")
    if a.roster:
        roster=json.loads(a.roster.read_bytes())
        require({i:str(e["mask"]) for i,e in enumerate(roster)}=={r["index"]:r["base"] for r in rows},"source roster not covered exactly")
    output=dict(schema="integer-replay-174-to-221-v1",cases=len(rows),nodes=sum(r["nodes"] for r in rows),
                leaves=sum(r["leaves"] for r in rows),full_requested_roster=bool(a.roster),
                roster_git_blob=git(a.roster.read_bytes()) if a.roster else None,
                validator_git_blob=git(Path(__file__).read_bytes()),rows=rows)
    if a.output: a.output.write_text(json.dumps(output,separators=(",",":"))+"\n")
    print(json.dumps({k:v for k,v in output.items() if k!="rows"},sort_keys=True))

if __name__=="__main__": main()

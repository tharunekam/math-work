"""Replay the integer certificates in the actual compiled Lean source text."""
import ast
import collections
import hashlib
import itertools
import json
import pathlib
import re
import sys

directory, interior, cells_json, catalogue_path = map(pathlib.Path, sys.argv[1:])
I = range(6)
def read_literal(source):
    literal = source.replace("!", "").strip()
    assert re.fullmatch(r"[\d,\s\[\]()\-]+",literal)
    return ast.literal_eval(literal)
catalogue = catalogue_path.read_bytes()
assert hashlib.sha256(catalogue).hexdigest() == "13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20"
mask = int(catalogue.splitlines()[1+8984].split()[0])
assert mask == 9600918057186
words = [w for w in itertools.combinations_with_replacement(I,3) if w[0] != w[2]]
def hit(i,j,k):
    w=tuple(sorted((i,j,k)))
    return 0 if w[0]==w[2] else (mask >> words.index(w)) & 1
coeff = [[[5 - 9*hit(i,j,k) for k in I] for j in I] for i in I]
row_source = (interior/"Row8984.lean").read_text()
raw_payload = re.search(r"^def payload .*? := (.+)$",row_source,re.M)[1]
payload = read_literal(raw_payload)
assert all((payload[i][j] >> k) & 1 == hit(i,j,k) for i,j,k in itertools.product(I,repeat=3))
certificate_bytes = cells_json.read_bytes()
assert hashlib.sha256(certificate_bytes).hexdigest() == "f700a5c3b8e0cf3b39283ec440592bd33d4ac6e2b2e9732a4517bd0c7bc97b35"
catalogue_cells=json.loads(certificate_bytes)["cells"]
assert len(catalogue_cells)==66
def added(r,p,q):
    return [[v + (r[q][j] if i == p else 0) for j,v in enumerate(row)] for i,row in enumerate(r)]
totals=collections.Counter()
seen=[]
selected={}
for z,number in itertools.product(I,range(11)):
    path=directory/("Row8984Face%d_%02d.lean" % (z,number))
    s=path.read_text()
    assert re.search(r"^namespace FleetHelpers\.Row8984\.Face%d_%02d$" % (z,number),s,re.M)
    matrices = {int(k):read_literal(v) for k,v in re.findall(r"^def ray(\d+).*? :=\s*(!\[[^\n]+)",s,re.M)}
    assert all(len(R)==6 and all(len(r)==6 for r in R) for R in matrices.values())
    selected[z,number]=matrices[0]
    assert all(0<=v and (i!=z or v==0) for ray in matrices[0] for i,v in enumerate(ray))
    proved=set()
    reachable={}
    for m in re.finditer(r"^theorem ok(\d+) : Plain ray(\d+) :=\s*(plain_\w+)[ \t]+([^\n]+)",s,re.M):
        idx,model,rule,args=m.groups(); idx=int(idx); R=matrices[idx]
        assert idx==int(model) and idx not in proved
        if rule=="plain_leaf":
            assert args=="_ (by decide +kernel)"
            for u,v in itertools.product(R,repeat=2):
                row=[sum(coeff[i][j][k]*u[i]*v[j] for i,j in itertools.product(I,repeat=2)) for k in I]
                assert all(sum(zz*cc for zz,cc in zip(w,row))>=0 for w in R)
            totals["cubic_generator_triples"]+=216
            reachable[idx]=[]
        else:
            assert rule=="plain_split"
            p= re.fullmatch(r"ray(\d+) ray(\d+) ray(\d+) (\d+) (\d+) \(by decide\) \(by decide \+kernel\) \(by decide \+kernel\) ok(\d+) ok(\d+)",args)
            assert p
            root,left,right,i,j,lh,rh=map(int,p.groups())
            assert root==idx and i!=j and (left,right)==(lh,rh) and {left,right}<=proved
            assert matrices[left]==added(R,i,j) and matrices[right]==added(R,j,i)
            reachable[idx]=[left,right]
        totals[rule]+=1
        proved.add(idx)
    stack=[0]; visited=set()
    while stack:
        k=stack.pop()
        assert k not in visited
        visited.add(k); stack.extend(reachable[k])
    assert set(matrices)==proved==visited
    b=path.read_bytes()
    seen.append({"omitted":z,"face":number,"source":hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest(),"nodes":len(proved)})

embeddings=0
for z in I:
    src=(directory/("Row8984Boundary%d.lean" % z)).read_text()
    clauses=re.findall(r"private theorem at(\d+) : OnFace (\d+) ⟨([0-9,]+)⟩ :=\s*face_from_generators (\d+) ⟨([0-9,]+)⟩ Face(\d+)_(\d+)\.ray0 (![^\n]+?) \(by decide \+kernel\) Face(\d+)_(\d+)\.ok0",src)
    assert len(clauses)==66
    covered=set()
    for ai,zi,seq,zj,seq2,face_z,face_i,mp,proof_z,proof_i in clauses:
        a=int(ai); j=int(face_i); m=read_literal(mp)
        assert a not in covered and int(zi)==int(zj)==int(face_z)==int(proof_z)==z and j==int(proof_i)
        covered.add(a)
        source=catalogue_cells[a]
        assert [int(x) for x in seq.split(",")] == source["seq"] and seq==seq2
        for h,ray in enumerate(source["rays"]):
            projected=ray if ray[z]==0 else [0]*6
            assert projected==selected[z,j][m[h]]
        embeddings+=1
    assert covered==set(range(66))
assert embeddings==396
print(json.dumps({"source_tree":"be9ea28c605abaf0cc44af3c1e95fec7d0bccb5f",
                  "tensor_row":8984,"mask":mask,"counts":dict(totals),
                  "rank_to_facet_embeddings":embeddings,"faces":seen},indent=2))

import sys,json,termios,hashlib,base64,gzip,re,itertools,math,time
from fractions import Fraction as F
a=termios.tcgetattr(0);a[3]&=~termios.ECHO;termios.tcsetattr(0,termios.TCSANOW,a)
print("READY_LRA_AUDIT",flush=True)
lines=[]
for line in sys.stdin:
 if line.strip()=="END_LRA_AUDIT":break
 lines.append(line.rstrip("\n"))
p=json.loads("".join(lines));started=time.monotonic()
def digest(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
d={"__name__":"independent_input_only"};exec(p["solver"],d)
def adj(x,y):
 if x<8 and y<8:return 3 <= (y+8-x)%8 <= 5
 if (x<8)!=(y<8):
  v=x if x<8 else y;t=(y if x<8 else x)-8
  return (t in [0,3] and v<3) or (t in [4,1] and 3<=v<6) or (t in [2,5] and 6<=v)
 t=x-8;u=y-8
 return (t<6 and u<6 and ((t+1)%6==u or (u+1)%6==t)) or (t==6 and u in [0,4,2,7]) or (u==6 and t in [0,4,2,7]) or (t==7 and u in [3,1,5,6]) or (u==7 and t in [3,1,5,6])
N=[sum(1<<j for j in range(16) if adj(i,j)) for i in range(16)]
assert N==d["N"] and all(not adj(i,i) for i in range(16))
assert all(adj(i,j)==adj(j,i) for i in range(16) for j in range(16))
assert all(not(adj(i,j) and adj(j,k) and adj(i,k)) for i in range(16) for j in range(16) for k in range(16))
ALL=65535
nm=[0]*65536
for s in range(1,65536):
 bit=s&-s;nm[s]=nm[s^bit]|N[bit.bit_length()-1]
bits=lambda s:[i for i in range(16) if s>>i&1]
bank=base64.b64decode(p["bank_b64"]);assert blob(bank)=="b319d89e3baeab95c2da19511fa62515c154dc83"
P=json.loads(gzip.decompress(bank));assert len(P)==62014
profiles=set();maxen=0;maxgroups=0;mingroups=99
for pp in P:
 U=0;total=0
 for S,h in pp:
  assert type(S)is int and type(h)is int and 0<S<=ALL and h>0 and not(U&S)
  U|=S;total+=h
 assert total==500
 en=sum(h*t for S,h in pp for T,t in pp if nm[S]&T)
 assert 25*en<=1000000
 maxen=max(maxen,en);maxgroups=max(maxgroups,len(pp));mingroups=min(mingroups,len(pp))
 profiles.add(tuple(tuple(z) for z in pp))
assert len(profiles)==len(P)
inds=[S for S in range(1,65536) if not(S&nm[S])]
mantel=[(S,ALL^(S|nm[S])) for S in inds if ALL^(S|nm[S])]
assert all(not(S&T) and not(nm[S]&T) and not(S&nm[S]) for S,T in mantel)
maximal=[S for S in inds if not(ALL^(S|nm[S]))]
catalog=json.loads(p["c5"]);rows=catalog["maximal"];assert len(rows)==103 and catalog["neighbor_masks"]==N
cdict={r["support"]:r for r in rows}
for r in rows:
 S=r["support"];cs=r["classes"];g=r["bad_vertex_assignment"];assert len(cs)==5 and all(cs) and len(g)==16 and set(g)<=set(range(5))
 assert sum(cs)==S and math.prod([1 if not(cs[i]&cs[j]) else 0 for i in range(5) for j in range(i)])==1
 assert all(g[v]==i for i,T in enumerate(cs) for v in bits(T))
 for u in range(16):
  for v in range(16):
   cyc=(g[v]-g[u])%5 in [1,4]
   if adj(u,v) and ((S>>u&1) or (S>>v&1)):assert cyc
   if (S>>u&1) and (S>>v&1):assert adj(u,v)==cyc
rec=re.findall(r"-- good support mask (\d+)\s+\{ good := \{([^}]*)\},\s+label := Sum.elim !\[([^\]]*)\] !\[([^\]]*)\],\s+legal := by decide \}",p["worker"])
assert len(rec)==103
for m,vs,l1,l2 in rec:
 ids=[int(v)+(8 if lr=="r" else 0) for lr,v in re.findall(r"Sum\.in(l|r) (\d+)",vs)]
 assert len(ids)==len(set(ids));mask=sum(1<<v for v in ids);assert mask==int(m)
 labels=[int(x.strip()) for x in (l1+","+l2).split(",")]
 assert labels==cdict[mask]["bad_vertex_assignment"]
assert set(d["SUPPORTS"])==set(cdict)=={int(r[0]) for r in rec}
rawmotifs=d["enumerate_motifs"]();motifs=sorted({(I,j,min(A,B),max(A,B),C,D) for I,j,A,B,C,D in rawmotifs})
noncomplete=[]
for row in motifs:
 I,j,A,B,C,D=row
 assert all([A,B,C,D]) and sum([A,B,C,D])==I and not(I>>j&1)
 assert all(not(x&y) for k,x in enumerate([A,B,C,D]) for y in [A,B,C,D][:k])
 assert not(A&nm[A]) and not(B&nm[B]) and not(nm[C|D]&I) and N[j]&I==C
 # Independent coefficient-by-coefficient Q upper bound in the 17-variable mask energy.
 for u in bits(I):
  for v in bits(I):
   if adj(u,v):assert ((A>>u&1) and (B>>v&1)) or ((B>>u&1) and (A>>v&1))
 if any(not adj(u,v) for u in bits(A) for v in bits(B)):noncomplete.append(row)
priorzip=base64.b64decode(d["SEED_RECEIPT_BASE64"]);priorraw=gzip.decompress(priorzip);prior=json.loads(priorraw)
cuts=prior["new_regions"]
def validate_threshold(t):
 a,b,c,e=t
 return min(t)>=0 and b<=c and a+b+2*c+e>=F(1,2) and 2*a*b+2*c*(F(1,2)-a-b-c-e)<=F(1,25)
for profile in d["PROFILES"]:
 t=list(map(F,profile));assert t[0]==t[1] and validate_threshold(t)
for cut in cuts:
 I,j,A,B,C,D=cut["motif"]
 assert (I,j,min(A,B),max(A,B),C,D) in set(motifs)
 assert validate_threshold(list(map(F,cut["thresholds"])))
 a,b,c,e=map(F,cut["thresholds"]);assert F(cut["cost_upper"])==2*a*b+2*c*(F(1,2)-a-b-c-e)
poly=d["make_polygon"]();pts=[tuple(map(F,z)) for z in poly["points"]];facets=poly["facets"];R=F(poly["radius"])
# Independently enumerate every feasible intersection, including coordinate axes.
constraints=[tuple(map(F,z)) for z in facets]+[(F(-1),F(0),F(0)),(F(0),F(-1),F(0))]
vertices=set()
for (a,b,c),(e,f,g) in itertools.combinations(constraints,2):
 det=a*f-e*b
 if det==0:continue
 x=(c*f-g*b)/det;y=(a*g-e*c)/det
 if all(A*x+B*y<=C for A,B,C in constraints):vertices.add((x,y))
assert vertices==set(pts)|{(F(0),F(0))}
assert all(x*x+y*y<=R*R<F(2,25) for x,y in vertices)
assert any(a>0 and b==0 for a,b in vertices) and any(a==0 and b>0 for a,b in vertices)
pm={}
for I,j,A,B,C,D in motifs:pm.setdefault((I,j,A|B,D),(I,j,A,B,C,D))
cycles=[]
for c in itertools.combinations(range(16),5):
 S=sum(1<<i for i in c)
 if all((N[i]&S).bit_count()==2 for i in c):cycles.append(S)
report={"schema_version":1,"audit_scope":"Independent exact finite and rational replay, not a Lean kernel run or UNSAT certificate","source_blobs":{"worker":"8538b299ed97472a11e89cac1621d96ae5e8757c","solver":"06557f932da7e02a56c8ff318fb18813ee6f09ed","capacity_bank":"b319d89e3baeab95c2da19511fa62515c154dc83","c5_catalog":"00a970659d1aeab3d454754a62e6eb0f9d8c31bd"},"worker_sha256":digest(p["worker"].encode()),"solver_sha256":digest(p["solver"].encode()),"canonical_neighbors_match":True,"triangle_free":True,"ordered_edges":sum(n.bit_count() for n in N),"capacity":{"count":len(P),"unique":len(profiles),"all_disjoint_positive_groups":True,"all_total_units":500,"scale":1000,"maximum_ordered_quotient_numerator":maxen,"bound_denominator":1000000,"min_groups":mingroups,"max_groups":maxgroups,"gzip_bytes":len(bank),"gzip_sha256":digest(bank)},"independent_sets":len(inds),"maximal_independent_sets":len(maximal),"nontrivial_mantel_guards":len(mantel),"literal_C5_sets":len(cycles),"collar_records":len(rows),"collar_Lean_source_records_exactly_match":True,"raw_oriented_motifs":len(rawmotifs),"orientation_deduplicated_motifs":len(motifs),"noncomplete_bipartite_motifs":len(noncomplete),"first_noncomplete_motif":noncomplete[0] if noncomplete else None,"motif_graph_upper_bound_checked":True,"standard_symmetric_threshold_profiles":len(d["PROFILES"]),"archived_threshold_regions":len(cuts),"archived_raw_blob":blob(priorraw),"archived_gzip_blob":blob(priorzip),"polygon_regions":len(pm),"polygon_facets":len(facets),"polygon_exact_vertices":len(vertices),"polygon_radius_squared":str(R*R),"ordinary_cost_upper":str(R*R/2),"cost_margin":str(F(1,25)-R*R/2),"all_polynomial_and_finite_checks_passed":True,"elapsed_seconds":round(time.monotonic()-started,3)}
print(json.dumps(report),flush=True)

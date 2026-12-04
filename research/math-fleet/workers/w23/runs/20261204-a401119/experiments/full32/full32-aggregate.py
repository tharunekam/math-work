"""Reconcile all 16,384 n=32 nonstandard slopes; preserve exact collision spectra and outliers."""
import collections,csv,hashlib,io,json,math,pathlib,statistics
def ck(v,msg):
    if not v: raise ValueError(msg)
def raw(p):return pathlib.Path(p).read_bytes()
def gsha(p):
    x=raw(p)
    return hashlib.sha1(b"blob "+str(len(x)).encode()+b"\0"+x).hexdigest()
def read(p):return json.loads(raw(p))
def tab(p):return list(csv.DictReader((v for v in raw(p).decode().splitlines() if not v.startswith("#")),delimiter="\t"))
A=65535; B=65537; M=A*B
files={k:gsha(k) for k in ("full32-inventory.cjs","full32-restriction16.json","full32-slopes.tsv","full32-inventory.json","full32-slice.cpp","full32-verify.py","full32-measure.py")}
ck(files["full32-slopes.tsv"]=="d780d4eba1ee0c8d15a6f629a47896b41b8390a7","inventory pin")
inv=tab("full32-slopes.tsv");info=read("full32-inventory.json")["inventory"]
ck(len(inv)==16384,"class count"); sols=set();slope_coverage=set();orbit_mins=set();outliers=[];H=collections.Counter();C=collections.Counter(); output1=[]; rssi=[];wall=[];replay_wall=[]
def orbitmin(d):
    return min(((d<<i)%M) for i in range(32))
for sh in range(4):
    stem=f"full32-shard{sh}"; p=stem+".tsv"; m=stem+"-measure.json"; v=stem+"-replay.json"
    for file in (p,m,v):files[file]=gsha(file)
    data=tab(p); measure=read(m); replay=read(v)
    ck(measure["returncode"]==0 and measure["rlimit_as_bytes"]==256*2**20 and measure["hard_timeout_seconds"]==120 and measure["wall_seconds"]<120 and measure["maxrss_kib"]<256*1024,"resource receipt")
    ck(hashlib.sha256(raw(p)).hexdigest()==replay["source_tsv_sha256"] and replay["inventory_git_blob"]==files["full32-slopes.tsv"],"receipt pair")
    ck(replay["mode"]=="shard" and replay["id"]==sh and replay["count"]==4 and replay["processed"]==replay["reject_verified"]==4096 and not replay["unresolved_after_complete_slice"] and not replay["unprocessed_indices"],"incomplete or unresolved run")
    ck(len(data)==4096 and [int(row["index"]) for row in data]==list(range(sh,16384,4)),"missing or duplicate index")
    ck(replay["witness_powers_recomputed"]==6*len(data),"replay count")
    verify=collections.Counter()
    for row in data:
        i=int(row["index"]);s=int(row["slope"]);d=int(row["exponent"]); k=int(row["base_pairs_at_b"]);b=int(row["output"]);n=int(row["trace_pairs_checked"])
        ck(i not in sols and row["status"]=="REJECT_VERIFIED" and int(inv[i]["s"])==s and int(inv[i]["normalized_exponent"])==d,"inventory mismatch")
        sols.add(i)
        equivalent={s,(-s)%B,pow(s,-1,B),(-pow(s,-1,B))%B}
        expected_orbits={orbitmin(d),orbitmin(pow(d,-1,M))}
        ck(set(map(int,inv[i]["equivalent_slopes"].split(",")))==equivalent and set(map(int,inv[i]["frobenius_representatives"].split(",")))==expected_orbits,"slope/orbit reconstruction")
        ck(not (equivalent & slope_coverage or expected_orbits & orbit_mins),"class overlap");slope_coverage.update(equivalent);orbit_mins.update(expected_orbits)
        ck((b==1)==(k==2) and 0<=k<=2 and 1<=n<=32768,"invalid exceptional output or step count")
        if b==1: output1.append([i,s])
        verify[f"base{k}_plus_trace{3-k}"]+=1;H[n]+=1;outliers.append((n,i,s,d,b,k))
    ck(dict(verify)==replay["collision_types"] and sum(int(row["trace_pairs_checked"]) for row in data)==replay["total_trace_pairs_evaluated"],"spectrum receipt mismatch")
    C.update(verify);rssi.append(measure["maxrss_kib"]);wall.append(measure["wall_seconds"]);replay_wall.append(replay["seconds"])
ck(sols==set(range(16384)) and slope_coverage==set(range(2,65536)) and len(orbit_mins)==32767 and orbitmin(M-1) not in orbit_mins,"nonstandard coverage")
badsub=info["all_unit_exponents_excluded_by_subfield"]; total=info["all_unit_exponents"]
ck(badsub==32752*65536 and badsub+32*len(orbit_mins)+32==total==2**31,"full unit count")
steps=[q[0] for q in outliers]; outliers.sort(reverse=True)
def dist(result):
    n,i,s,d,b,k=result
    return {"steps":n,"index":i,"slope":s,"normalized_exponent":d,"output":b,"base_pairs":k}
out={"schema":"A401119-n32-complete-trace-one-exclusion","target":"oeis-a401119","field":{"dimension":32,"base_dimension":16,"base_poly":65581,"quadratic_eta":2048,"torus_generator":396498851},"files_git_blob":files,"full_unit_exponents":total,"excluded_by_proper_subfield":badsub,"remaining_raw_exponents":1048576,"trace_one_nonstandard_raw_exponents":32*len(orbit_mins),"trace_one_normalized_slopes":len(slope_coverage),"trace_one_frobenius_orbits":len(orbit_mins),"trace_one_frobenius_inverse_classes":len(sols),"unresolved":[],"unprocessed":[],"remaining_positive_orbit":{"role":"ordinary inverse, established independently of this rejecting scan","exponent":M-1,"frobenius_min":orbitmin(M-1),"raw_exponents":32},"full_power_witness_replay":6*len(sols),"total_trace_pairs_evaluated":sum(steps),"collision_types":dict(sorted(C.items())),"exceptional_b1_classes":sorted(output1),"distinct_outputs_first_witness_count":len({q[4] for q in outliers}),"trace_pairs":{"min":min(steps),"median":statistics.median(steps),"mean":statistics.mean(steps),"max":max(steps),"histogram":dict(sorted(H.items()))},"longest_16":[dist(q) for q in outliers[:16]],"shortest_8":[dist(q) for q in outliers[-8:]],"per_shard_maxrss_kib":rssi,"per_shard_wall_seconds":wall,"per_shard_replay_seconds":replay_wall,"scope":"Finite computational upper bound at dimension 32; does not by itself kernel-check the 32-dimensional upper bound or the general conjecture."}
pathlib.Path("full32-aggregate.json").write_text(json.dumps(out,indent=2)+"\n")

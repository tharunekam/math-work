"""Archive only validated outputs of this one finite w17 research run."""
from pathlib import Path
import argparse, gzip, hashlib, json
EXPECTED_SOURCE="abacca00b2f4c8c1d2f4db4eb7acd189269f54f6"
EXPECTED_RUN=47314832607
def save(src,dst):
    dst.mkdir(parents=True,exist_ok=True)
    rows=[]
    for lead in range(16):
        name=f"w17-real-masks-{lead}-{EXPECTED_SOURCE}"
        v=src/name
        if not v.is_dir():continue
        entry={"lead":lead,"artifact_name":name,"stages":{}}
        for stage in ["base","interior"]:
            jp,qp=v/(stage+".json"),v/(stage+".smt2")
            if not jp.is_file() or not qp.is_file():continue
            if jp.stat().st_size>16000000 or qp.stat().st_size>30000000:raise ValueError("unexpected size")
            if jp.is_symlink() or qp.is_symlink():raise ValueError("unexpected symlink")
            j=json.loads(jp.read_text());q=qp.read_bytes()
            assert j["worker_commit"]==EXPECTED_SOURCE and j["maximum_degree_vertex"]==lead
            assert j["kernel_interior"]==(stage=="interior") and j["strong"] is False
            assert j["target_verified"] is False and j["logic"]=="QF_NRA"
            assert j["sha256_smt2"]==hashlib.sha256(q).hexdigest()
            assert len(j["cuts"])==j["asserted_mask_implications"]
            assert all(k in ("ordinary","paired") and type(m) is int and type(p) is int and 0<=m<65536 and 0<=p<16 and not(m>>p&1) for k,m,p in j["cuts"])
            assert j["disjoint_shore_guards"]==(354 if stage=="interior" else 0)
            d=dst/str(lead);d.mkdir(exist_ok=True)
            (d/(stage+".json")).write_bytes(jp.read_bytes())
            (d/(stage+".smt2.gz")).write_bytes(gzip.compress(q,compresslevel=7,mtime=0))
            entry["stages"][stage]={k:j[k] for k in ["terminal","asserted_mask_implications","seed_rows","sha256_smt2","elapsed"]}
        if entry["stages"]:rows.append(entry)
    if not rows:raise ValueError("no artifact with an authenticated evidence commit")
    result={"source_run":EXPECTED_RUN,"source_commit":EXPECTED_SOURCE,"results":rows,"stages_preserved":sum(len(x["stages"]) for x in rows),"solver_unsat_stages":[[x["lead"],s] for x in rows for s,y in x["stages"].items() if y["terminal"]=="unsat"],"official_target_verified":False,"scope":"Recorded raw finite solver outcomes. A partial SAT model or timeout is inconclusive. An UNSAT report requires independent proof verification. No PR, merge, or status change is authorized by these raw results."}
    (dst/"INDEX.json").write_text(json.dumps(result,indent=2)+"\n")
    print("Preserved",result["stages_preserved"],"stages of sixteen cases; unconditional target verified: false.")
if __name__=="__main__":
    a=argparse.ArgumentParser();a.add_argument("input",type=Path);a.add_argument("output",type=Path);p=a.parse_args();save(p.input,p.output)

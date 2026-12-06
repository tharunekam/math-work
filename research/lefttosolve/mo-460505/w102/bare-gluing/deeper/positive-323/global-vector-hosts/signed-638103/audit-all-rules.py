"""Audit every possibly applicable signed rule using scalar physical tables, then compare all 38 ranges."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import subprocess
import zlib

HERE=Path(__file__).resolve().parent
def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def replace_once(src,before,after):
    if src.count(before)!=1:
        raise ValueError("Unexpected pinned C++ source")
    return src.replace(before,after)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("work",type=Path,help="isolated directory with exported data/ and augmented.groups")
    ap.add_argument("output",type=Path)
    args=ap.parse_args()
    work=args.work.resolve()
    request=json.loads((HERE/"requests/first-638103.json").read_bytes())
    source=(HERE.parent/"host-sweep.cpp").read_bytes()
    assert digest(source)==request["cpp_sha256"]
    assert digest((work/"data"/"forbidden.bin").read_bytes())==request["absolute_sha256"]
    assert digest((work/"data"/"signed-rules.txt").read_bytes())==request["rule_sha256"]
    assert digest((work/"augmented.groups").read_bytes())=="af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc"
    s=source.decode()
    s=replace_once(s,"const int tag){","const int tag,const array<int,27>& points){")
    s=replace_once(s,"local,axisIndex,tag);","local,axisIndex,tag,pts);")
    s=replace_once(s,"   if(tests.empty())return;",r"""
   // Use ambient labels for the scalar proof. The bitset fast path uses
   // encoded local cells, and the two paths only meet in the final comparison.
   vector<Imp> scalarImp;
   vector<const vector<int>*> scalarClauses;
   auto member=[&](int x){return find(points.begin(),points.end(),x)!=points.end();};
   for(int e:axes){
     for(auto rule:implies[e]){
       if(!member(rule.from%n))continue;
       int d=rule.to/n,t=rule.to%n;
       bool touches=member(d);
       if(t)touches=touches||member(t)||member(add(d,t))||member(sub(d,t));
       if(touches)scalarImp.push_back(rule);
     }
     for(const auto& clause:forbiddenTogether[e]){
       bool entirelyLocal=true;
       for(int cell:clause)if(!member(cell/n)||!member(cell%n)){entirelyLocal=false;break;}
       if(entirelyLocal)scalarClauses.push_back(&clause);
     }
   }
   if(tests.empty()&&scalarImp.empty()&&scalarClauses.empty())return;
""")
    i=s.index("   if(tag%83==0){"); j=s.index("\n }\n};",i)
    s=s[:i]+r"""
   array<int,n> assigned;assigned.fill(-1);
   for(int i=0;i<m;i++)if(initial[i/64]&(uint64_t(1)<<(i%64))){
     for(int k=0;k<13;k++)assigned[axes[k]]=points[rows[i][k]];
     auto holds=[&](int cell){return assigned[cell/n]==cell%n;};
     bool good=true;
     for(const auto& rule:scalarImp)
       if(holds(rule.from)&&!holds(rule.to)){good=false;break;}
     if(good)for(const auto* clause:scalarClauses)
       if(all_of(clause->begin(),clause->end(),holds)){good=false;break;}
     if(good!=bool(allow[i/64]&(uint64_t(1)<<(i%64))))
       throw runtime_error("ambient scalar predicate disagrees with encoded bitset");
     ++scalarRows;
   }
   if(drop)cout<<"audited-host "<<tag-1<<' '<<drop<<'\n';
"""+s[j:]
    cpp=work/"audit-physical-rules.cpp"; cpp.write_text(s)
    solver=work/"audit-physical-rules"
    subprocess.run(["g++","-O3","-std=c++17","-Wall","-Wextra","-Werror",str(cpp),"-o",str(solver)],check=True)
    out=work/"audited-census"
    result=subprocess.run([str(solver),str(work/"data"),"0","925771",str(out),str(work/"augmented.groups"),str(work/"data"/"signed-rules.txt")],capture_output=True,text=True,check=True)
    observed=json.loads(out.with_suffix(".json").read_bytes())
    derived=out.with_suffix(".bin").read_bytes()
    receipts=[]
    old=bytearray(597872); total={}
    for lo in range(0,925771,25000):
        hi=min(lo+25000,925771); filename=f"r{lo:06d}-{hi:06d}.json"
        raw=(HERE/"ranges"/filename).read_bytes()
        q=json.loads(raw); rr=q["stats"]
        assert (rr["begin"],rr["end"],rr["visited"])==(lo,hi,hi-lo)
        buf=zlib.decompress(base64.b64decode(q["possible_zlib_base64"],validate=True))
        assert len(buf)==len(old) and digest(buf)==q["possible_sha256"]
        for k,v in rr.items():
            if k not in {"begin","end","possible_cells","scalar_rows_checked"}:total[k]=total.get(k,0)+v
        for i,val in enumerate(buf):old[i]|=val
        receipts.append([filename,digest(raw)])
    assert all(observed[k]==v for k,v in total.items())
    assert derived==old and observed["possible_cells"]==sum(v.bit_count() for v in old)
    hosts=[list(map(int,l.split()[1:])) for l in result.stdout.splitlines() if l.startswith("audited-host ")]
    assert len({i for i,_ in hosts})==len(hosts)==observed["hosts_tightened_by_rules"]==20
    assert sum(v for _,v in hosts)==observed["templates_removed_by_rules"]==767 and observed["scalar_rows_checked"]>767
    packet={"specimen":323,"scope":"Physical scalar rule audit of every applicable frozen nonnative vector host",
            "input_cpp_sha256":digest(source),"instrumented_cpp_sha256":digest(cpp.read_bytes()),"rule_sha256":request["rule_sha256"],
            "mask_sha256":request["absolute_sha256"],"positive_sha256":digest(derived),
            "stats":observed,"changed_support_indices_and_removed_templates":hosts,"ranges":receipts}
    args.output.write_text(json.dumps(packet,separators=(",",":"))+"\n")
    print(json.dumps({k:packet[k] for k in ("stats","positive_sha256")}),flush=True)

if __name__=="__main__":main()

"""Enumerate every nonnative vector space and signed template carrying D(41)=1170."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
HOST=HERE.parents[3]/"global-vector-hosts"
TEMPLATE_ROOT=[41,1170]
def sha(raw):return hashlib.sha256(raw).hexdigest()
def modify(src,old,new):
    assert src.count(old)==1,old
    return src.replace(old,new)

def main():
    study=Path(sys.argv[1]).resolve()
    directory=Path(sys.argv[2]).resolve()
    target=Path(sys.argv[3]).resolve()
    q=json.loads((directory/"conditional-1170-native.json").read_bytes())
    assert q["primary"]==TEMPLATE_ROOT and sha((directory/"forbidden.bin").read_bytes())==q["signed_sha256"]
    cpp=(HOST/"host-sweep.cpp").read_bytes()
    req=json.loads((HOST/"signed-638103"/"requests"/"first-638103.json").read_bytes())
    assert sha(cpp)==req["cpp_sha256"] and sha((study/"augmented.groups").read_bytes())=="af04632b58ff3bc9ce6e3101ae1f445db1650ce525e68c55a691f0c1f53760dc"
    for f in ("initial.txt","nonshort.txt","templates.txt","native.txt","signed-rules.txt"):shutil.copyfile(study/"data"/f,directory/f)
    s=cpp.decode()
    s=modify(s," int powers[7]=",r'''
 long long spans=0;
 for(int e:{41,1141,1211}){if(given[e]>=0&&given[e]!=1170)throw runtime_error("inconsistent fixed pencil");given[e]=1170;nonshort[e]=true;}
 nonshort[rep3[1170]]=true;
 ofstream ledger(out+".rows");
 int powers[7]=''')
    s=modify(s,"   bool intersects=false;",r'''
   if(find(pts.begin(),pts.end(),41)==pts.end()||find(pts.begin(),pts.end(),1170)==pts.end())continue;
   ++spans;
   bool intersects=false;''')
    s=modify(s,"   legal++;tables+=nvalid;",r'''
   legal++;tables+=nvalid;
   ledger<<idx<<' '<<base[0]<<' '<<base[1]<<' '<<base[2]<<' '<<nvalid;
   for(int k=0;k<m;k++)if(allow[k/64]&(uint64_t(1)<<(k%64)))ledger<<' '<<k;
   ledger<<'\n';''')
    s=modify(s," if(idx!=925771",r''' if(spans!=121)throw runtime_error("not all 121 projective quotient lines visited");
 if(idx!=925771''')
    path=directory/"targeted-1170.cpp";path.write_text(s)
    binary=directory/"targeted-1170"
    subprocess.run(["g++","-O3","-std=c++17","-Wall","-Wextra","-Werror",str(path),"-o",str(binary)],check=True)
    out=directory/"target"
    subprocess.run([str(binary),str(directory),"0","925771",str(out),str(study/"augmented.groups"),str(directory/"signed-rules.txt")],check=True)
    stats=json.loads(out.with_suffix(".json").read_bytes())
    rows=[]
    for r in out.with_suffix(".rows").read_text().splitlines():
        idx,a,b,c,count,*values=map(int,r.split())
        assert count==len(values) and values==sorted(set(values)) and all(0<=v<3744 for v in values)
        rows.append({"rref_index":idx,"basis":[a,b,c],"template_ids":values})
    assert len(rows)==stats["supports"] and sum(len(h["template_ids"]) for h in rows)==stats["templates"]
    doc={"specimen":323,"primary":TEMPLATE_ROOT,"conditional_mask":q["signed_sha256"],
         "projective_quotient_lines":121,"nonnative_census":stats,"nonnative_hosts":rows,
         "native_roster_models":q["possible_native_1170_hosts"],
         "conditional_retained_1380_values":q["signed_1380_frontier"],
         "solver_base_sha256":sha(cpp),"instrumented_solver_sha256":sha(path.read_bytes()),
         "text_rows_sha256":sha(out.with_suffix(".rows").read_bytes()),"carrier_mask_sha256":sha(out.with_suffix(".bin").read_bytes())}
    target.write_text(json.dumps(doc,separators=(",",":"))+"\n")
    print(json.dumps({"spans":121,"nonnative":stats,"native":len(doc["native_roster_models"])}),flush=True)

if __name__=="__main__":main()

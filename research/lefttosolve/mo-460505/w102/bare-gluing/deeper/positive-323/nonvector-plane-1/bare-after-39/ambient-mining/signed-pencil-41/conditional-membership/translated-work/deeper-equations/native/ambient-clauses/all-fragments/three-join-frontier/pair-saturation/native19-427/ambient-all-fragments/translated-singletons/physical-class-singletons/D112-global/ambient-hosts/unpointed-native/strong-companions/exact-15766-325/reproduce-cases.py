"""Rebuild one or more complete physical-mark DFS trees for the published cases.

Run with original full-unpointed.txt and the strong-companions directory. The
orientation catalogue may be left compressed as published. Requires C++20.
"""
import argparse
import base64
import gzip
import hashlib
import json
import lzma
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
HASH = {
    "full-unpointed.txt": "fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7",
    "constraints.txt": "c1e8e7866f1ca67dbf7b755ce9609f2225f5352e35f40ffe615776783694190d",
    "signed-families.txt": "42093e4e206792c1c2b0797fc6a3e2db2e224f7578a93ace2763a5edd15efe36",
}
def digest(buf):
    return hashlib.sha256(buf).hexdigest()

TRAVERSAL = r"""
using Candidates = std::vector<int>;
constexpr U required = (U(1) << G) - 1;

Candidates choices(const State& state, int group, int limit) {
    Candidates result;
    for (int word=0; word<words; ++word) {
        U remaining = state.viable[word] & groupRows[group][word];
        while (remaining) {
            int id = 64*word + countr_zero(remaining);
            remaining &= remaining-1;
            if (signedFits(state,id)) {
                result.push_back(id);
                if (int(result.size()) >= limit) return result;
            }
        }
    }
    return result;
}

pair<int,Candidates> choose(const State& state) {
    vector<pair<int,int>> counts;
    for (U left=required ^ state.groups; left; left &= left-1) {
        int group=countr_zero(left), count=0;
        for (int w=0; w<words; ++w) count+=popcount(state.viable[w] & groupRows[group][w]);
        counts.emplace_back(count,group);
    }
    if (counts.empty()) throw runtime_error("complete native selection reached");
    sort(counts.begin(),counts.end());
    int group=counts[0].second;
    Candidates best=choices(state,group,INT_MAX);
    for(size_t k=1; k<min<size_t>(8,counts.size()) && !best.empty(); ++k) {
        auto next=choices(state,counts[k].second,best.size());
        if (next.size()<best.size()) { group=counts[k].second; best=move(next); }
    }
    return {group,move(best)};
}

long long nodes=0, leaves=0;
void emit(const State& state,ostream& out) {
    auto [group,ids]=choose(state);
    ++nodes;
    out.put(char(group));
    if(ids.empty()) ++leaves;
    for(int id:ids) {
        State next=state;
        add(next,id);
        emit(next,out);
    }
}

int main(int argc,char** argv) {
    if(argc!=6) return 2;
    State state=initialize(argv[1],argv[2],argv[3]);
    for(int id:{1572,stoi(argv[5])}) {
        if(!test(state.viable,id)||!signedFits(state,id)) throw runtime_error("invalid conditioned mark");
        add(state,id);
    }
    ofstream out(argv[4],ios::binary);
    emit(state,out);
    cout<<nodes<<" "<<leaves<<"\n";
    return out?0:2;
}
"""

def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("geometry",type=Path)
    cli.add_argument("strong",type=Path)
    cli.add_argument("row",nargs="+",type=int)
    cli.add_argument("--output",type=Path,default=Path("."))
    args=cli.parse_args()
    strong=args.strong
    assert digest(args.geometry.read_bytes())==HASH["full-unpointed.txt"]
    assert digest((strong/"constraints.txt").read_bytes())==HASH["constraints.txt"]
    source=(strong/"repair-native-signed.cpp").read_bytes()
    source_hash=digest(source)
    manifest=(strong/"CHECKSUMS.sha256").read_text().splitlines()
    assert any(line.split()==[source_hash,"repair-native-signed.cpp"] for line in manifest)
    old=source.decode()
    declarations=old[:old.index("int main(int argc,char **argv){")]
    init=old[old.index(" array<int,N> axes;"):old.index(" array<vector<int>,G> unpointed;")]
    init=init.replace("ifstream companion(argv[7]);","ifstream companion(tables);")
    for k in (3,4,12,13,14):
        init=init.replace(f"return {k};",f'throw runtime_error("initialization error {k}");')
    source="#include <climits>\n#include <stdexcept>\n"+declarations
    source+='State initialize(const char* geometry,const char* restrictions,const char* tables) {\n ifstream in(geometry),rules(restrictions);\n'
    source+=init+' if(!in||!rules)throw runtime_error("input failure");\n return base;\n}\n'+TRAVERSAL
    args.output.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory() as tmp_name:
        tmp=Path(tmp_name)
        data=strong/"signed-families.txt"
        if not data.exists():
            data=tmp/"signed-families.txt"
            data.write_bytes(lzma.decompress(base64.b64decode((strong/"signed-families.txt.xz.base64").read_bytes())))
        assert digest(data.read_bytes())==HASH["signed-families.txt"]
        cpp=tmp/"rebuild.cpp";cpp.write_text(source)
        exe=tmp/"rebuild";subprocess.run(["g++","-std=c++20","-O3",cpp,"-o",exe],check=True)
        for row in args.row:
            raw=tmp/"tree";counts=subprocess.check_output([exe,args.geometry,strong/"constraints.txt",data,raw,str(row)],text=True)
            nodes,leaves=map(int,counts.split());buf=raw.read_bytes()
            assert nodes==len(buf)
            published=ROOT/"cases"/f"{row}.json"
            if published.exists():
                record=json.loads(published.read_text())
                assert (nodes,leaves)==(record["nodes"],record["empty_mandatory_domains"])
                if "preorder_raw_sha256" in record: assert digest(buf)==record["preorder_raw_sha256"]
            (args.output/f"{row}-tree.bin.gz").write_bytes(gzip.compress(buf,mtime=0))
            print(row,nodes,leaves,digest(buf))
if __name__=="__main__":
    main()

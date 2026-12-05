"""Build a compact three-policy selector at depth three; each selected branch stays exhaustive."""
from pathlib import Path
import subprocess
import tempfile
import sys

root=Path(sys.argv[1])
helper=Path(sys.argv[2]).read_text()
output=Path(sys.argv[3])
shared=(root.parent/"upstream"/"search.cpp").read_text().split("struct MeasuredRow",1)[0]
rule=(root/"pair_neighborhood.cpp").read_text()
def edit(old,new):
    global rule
    assert rule.count(old)==1,old
    rule=rule.replace(old,new)
edit("void search(State state",helper+"""
std::array<int,8> choices_by_prefix{};
void combine(PairCounts& out,const PairCounts& part) {
    out.splits+=part.splits; out.leaves+=part.leaves;
    out.red_forces+=part.red_forces; out.blue_forces+=part.blue_forces; out.edges+=part.edges;
}

void search(State state""")
edit("std::size_t index, int repeats=0) {","""std::size_t index,int repeats=0,int depth=0,int prefix=0,int policy=-1) {
    if (depth==3 && policy<0) {
        const char* prescribed=std::getenv("PIVOT_REPLAY");
        PairCounts best{};
        int chosen=0;
        for (int trial=0;trial<3;++trial) {
            if (prescribed && prescribed[prefix]!='0'+trial) continue;
            PairCounts local{};
            search(state,open,graph,local,index,repeats,depth,prefix,trial);
            if (!best.leaves || local.leaves<best.leaves) { best=local; chosen=trial; }
        }
        if (!best.leaves) throw std::runtime_error("invalid replay policy");
        choices_by_prefix[prefix]=chosen;
        combine(count,best);
        return;
    }""")
edit("search(state,open,std::move(graph),count,index);","search(state,open,std::move(graph),count,index,0,depth,prefix,policy);")
edit("search(state,open,std::move(graph),count,index,repeats+1);","search(state,open,std::move(graph),count,index,repeats+1,depth,prefix,policy);")
edit("        if (index<plan.size()) {","        if(policy>0) point=weighted_pivot(state,open,free,graph,point,policy==2);\n        if (index<plan.size()) {")
edit("search(red,next_open,std::move(expanded),count,best==1 ? index:forward);","search(red,next_open,std::move(expanded),count,best==1 ? index:forward,0,depth+(best>1),best==1 || depth>=3 ? prefix : 2*prefix,policy);")
edit("search(state,open,std::move(graph),count,forward+1);","search(state,open,std::move(graph),count,forward+1,0,depth+1,depth>=3 ? prefix : 2*prefix+1,policy);")
edit("PairCounts stats; plan=plans[id];","PairCounts stats; plan=plans[id]; choices_by_prefix.fill(0);")
edit("<<stats.blue_forces<<' '<<stats.edges<<std::endl;","<<stats.blue_forces<<' '<<stats.edges<<' ';\n        for (int p:choices_by_prefix) std::cout<<p;\n        std::cout<<std::endl;")
edit("    if (argc!=4 && argc!=5) return 2;",'''    if (argc!=4 && argc!=5) return 2;
    const char* replay=std::getenv("PIVOT_REPLAY");
    if (replay && (std::strlen(replay)!=8 || std::strspn(replay,"012")!=8)) return 2;''')
with tempfile.TemporaryDirectory() as folder:
    src=Path(folder)/"subtree.cpp"
    src.write_text("#include <cstdlib>\n#include <cstring>\n"+shared+"\n"+rule)
    subprocess.run(["g++","-std=c++20","-O1","--param","ggc-min-expand=5","--param","ggc-min-heapsize=8192",
                    "-fno-var-tracking","-march=x86-64-v3",str(src),"-o",str(output)],check=True)

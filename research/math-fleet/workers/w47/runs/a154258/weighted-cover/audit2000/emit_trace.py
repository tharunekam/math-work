"""Add proof-witness output to the unmodified weighted search decisions."""
from pathlib import Path
import sys

src = Path(sys.argv[1]).read_text()
def inject(old, new):
    global src
    assert src.count(old) == 1, old
    src = src.replace(old, new)

inject("using namespace std;", r'''
using namespace std;
std::ofstream trace;
void write_num(uint32_t n, int width) {
    for (int i=0; i<width; ++i) trace.put(char(n >> (8*i)));
}
void node(char kind, int prime, const vector<int>& weights) {
    trace.put(kind); write_num(prime,2); write_num(weights.size(),4);
    for (int w:weights) {
        if (w<1 || w>65535) throw runtime_error("weight range");
        write_num(w,2);
    }
}
''')
inject("if(remaining.empty())return false;",
       "if(remaining.empty()){trace.put('X');return false;}")
inject("if(sum<total_weight){++capacity_cuts;",
       "if(sum<total_weight){node('L',0,weights);++capacity_cuts;")
inject("int j=remaining[pivot];", "int j=remaining[pivot];node('P',primes[j],weights);")
inject("child.clear();", "trace.put('R');write_num(r,2);child.clear();")
inject("    // If the pivot residue", "    trace.put('E');\n    // If the pivot residue")
inject("    for(int q:primes){", r'''
    trace.open(getenv("WAUD_TRACE"),ios::binary);
    if (!trace) return 3;
    trace.write("WAC1",4);write_num(par,1);write_num(pairs.size(),4);
    for(auto [s,t]:pairs){write_num(s,4);write_num(t,4);}
    for(int q:primes){''')
Path(sys.argv[2]).write_text(src)

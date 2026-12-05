"""Use the existing C++ exact weighted search with an additional freely chosen set of C rows."""
from pathlib import Path
import sys

text = Path(sys.argv[1]).read_text()
def replace(a, b):
    global text
    if text.count(a) != 1:
        raise ValueError(a)
    text = text.replace(a,b)

replace("int weighted_iters=18;", "int weighted_iters=18;\nint free_rows=0;\nuint64_t node_limit=0;")
replace("    ++nodes;", '    ++nodes;\n    if(node_limit && nodes>node_limit)throw runtime_error("node limit");')
replace("if(alive.empty())return true;", "if(int(alive.size())<=free_rows)return true;")
replace("const bool optimize=depth>=2 && size>=100;","const bool optimize=size>=20;")
replace("        if(sum<total_weight)", '''
        // Upper bound on the extra prime's weighted hits from its cardinality.
        if(free_rows>0){
            auto sorted=weights;
            nth_element(sorted.begin(),sorted.begin()+free_rows,sorted.end(),greater<int>());
            sum+=accumulate(sorted.begin(),sorted.begin()+free_rows,int64_t{0});
        }
        if(sum<total_weight)''')
# Free slots contribute to the bound, but their guessed load is immaterial to correctness.
# The root capacities are recomputed at every iteration at the same weight vector.
text=text[:text.index("int main(int argc")]
text+=r'''
int main(int argc,char**argv) {
    if(argc!=7)return 2;
    const int parity=stoi(argv[1]),limit=stoi(argv[2]);
    free_rows=stoi(argv[3]);weighted_iters=stoi(argv[4]);node_limit=stoull(argv[5]);
    if(limit<3||limit>=max_prime||free_rows<0||weighted_iters<0||weighted_iters>300)return 2;
    ifstream in(argv[6]);vector<uint64_t> shifts;uint64_t x;
    while(in>>x)shifts.push_back(x);
    if(shifts.empty()||shifts.size()>1024||int(shifts.size())<=free_rows)return 2;
    for(int p=3;p<=limit;p+=2){
        bool yes=true;for(int d=3;d*d<=p;d+=2)if(p%d==0){yes=false;break;}
        if(!yes)continue;
        primes.push_back(p);Row col;
        for(auto n:shifts){if(int(n%2)==parity)return 2;col.push_back(n%p);}
        residues.push_back(move(col));
    }
    vector<int> alive(shifts.size()),remaining(primes.size());
    iota(alive.begin(),alive.end(),0);iota(remaining.begin(),remaining.end(),0);
    try {
        bool answer=search(alive,remaining,0);
        cout<<"{\"parity\":"<<parity<<",\"bound\":"<<limit<<",\"free\":"<<free_rows
            <<",\"shifts\":"<<shifts.size()<<",\"cover\":"<<(answer?"true":"false")
            <<",\"nodes\":"<<nodes<<",\"cuts\":"<<capacity_cuts<<",\"weighted_cuts\":"<<dual_cuts<<"}\n";
    } catch(runtime_error const& e){cerr<<e.what()<<" after "<<nodes<<"\n";return 3;}
}
'''
Path(sys.argv[2]).write_text(text)

// Apply the existing restricted-tree rotation strategy directly to each pair
// under both sets of outer branch assumptions. Each stage has independent replay.
#define main rotate_single_main
#include "rotate.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=6)return 2;
    try{
        Optimizer op;
        if(!op.pr.solver.read(argv[1]) || !op.pr.solver.propagate())throw runtime_error("inconsistent base");
        size_t base=op.pr.solver.trail.size();
        ifstream assumptions(argv[2]),input(argv[3]);
        ofstream output(argv[4]);
        string line,tree;
        long long sizes[7]={};
        while(getline(assumptions,line)) {
            if(!getline(input,tree))throw runtime_error("missing pair");
            istringstream a(line),b(tree);string n,m,u,v;int left,right;
            a>>n>>m;b>>u>>v>>left>>right;if(n!=u||m!=v)throw runtime_error("wrong pair");
            vector<int> units,seq;
            for(int l;a>>l;)units.push_back(l);
            for(int l;b>>l;)seq.push_back(l);
            bool ok=true;
            for(int l:units)if(!op.pr.solver.enqueue(l)){ok=false;break;}
            ok=ok&&op.pr.solver.propagate();
            const auto root=op.pr.solver.trail.size();
            sizes[0]+=seq.size()/2;
            const int caps[][2]={{6,6},{14,10},{32,12},{80,16},{180,18},{14,14}};
            const int count=stoi(argv[5]);
            for(int j=0;j<count;++j) {
                op.pr.src=seq;op.pr.end.resize(seq.size());
                for(size_t k=seq.size();k-->0;)op.pr.end[k]=!seq[k]?k+1:op.pr.end.at(op.pr.end.at(k+1));
                op.limit=caps[j][0];op.candidateLimit=caps[j][1];op.output.clear();
                op.improve(0,ok);
                op.pr.solver.backtrack(root);
                seq=op.output;sizes[j+1]+=seq.size()/2;
            }
            op.pr.solver.backtrack(base);
            output<<n<<" "<<m<<" "<<seq.size()/2<<" "<<seq.size()/2;
            for(int l:seq)output<<" "<<l;
            output<<"\n";
        }
        for(long long v:sizes)cout<<v<<" ";cout<<"\n";
    }catch(const exception&e){cerr<<e.what()<<"\n";return 1;}
}

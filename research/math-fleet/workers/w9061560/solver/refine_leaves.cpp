// Resolve bounded propagation's residual leaves by branching on an unassigned cell.
// Scalar verification uses the same fixed rounds as the Lean bit-parallel checker.
#define main original_compactor_main
#include "compact_fixture.cpp"
#undef main
size_t offset_read=0,patched=0,extra_calls=0,extra_splits=0,was_closed=0;
void refine(State s){
    if(++extra_calls>100000)throw runtime_error("residual expansion exceeded cap");
    if(closes(s,0)){output.push_back(255);return;}
    int best=-1,bestscore=-1;
    for(int i=0;i<N;i++)if(!s.red.member(i)&&!s.blue.member(i)){
        State rr=s,bb=s;rr.red.add(i);bb.blue.add(i);
        int score=closes(rr,0)+closes(bb,0);
        if(score>bestscore){bestscore=score;best=i;}
        if(score==2)break;
    }
    if(best<0)throw runtime_error("uncertified total coloring");
    ++extra_splits;output.push_back(best);State r=s;r.red.add(best);s.blue.add(best);refine(r);refine(s);
}
void visit(State s){
    if(offset_read>=selectors.size())throw runtime_error("truncated input tree");
    int p=selectors[offset_read++];
    if(p==255){++was_closed;output.push_back(255);return;}
    if(p==254){++patched;refine(s);return;}
    if(p>=N)throw runtime_error("invalid cell");
    output.push_back(p);State rr=s;rr.red.add(p);s.blue.add(p);visit(rr);visit(s);
}
int main(int argc,char**argv){
    if(argc<6||argc>16)return 1;
    for(int d=1;14*d<N;d++)for(int a=0;a+14*d<N;a++){Bits w;for(int k=0;k<15;k++)w.add(a+k*d);wins.push_back(w);}
    State state;ifstream u(argv[1]);int x,b;while(u>>x>>b)(b==1?state.red:state.blue).add(x);
    ifstream f(argv[2],ios::binary);selectors.assign(istreambuf_iterator<char>(f),istreambuf_iterator<char>());
    for(int i=4;i<argc;i++)rounds.push_back(stoi(argv[i]));
    visit(state);
    if(offset_read!=selectors.size())throw runtime_error("unconsumed input");
    ofstream out(argv[3],ios::binary);out.write(reinterpret_cast<char*>(output.data()),output.size());
    cout<<"preverified leaves "<<was_closed<<", repaired residuals "<<patched<<", additional branches "<<extra_splits<<", final leaves "<<(output.size()+1)/2<<'\n';
}

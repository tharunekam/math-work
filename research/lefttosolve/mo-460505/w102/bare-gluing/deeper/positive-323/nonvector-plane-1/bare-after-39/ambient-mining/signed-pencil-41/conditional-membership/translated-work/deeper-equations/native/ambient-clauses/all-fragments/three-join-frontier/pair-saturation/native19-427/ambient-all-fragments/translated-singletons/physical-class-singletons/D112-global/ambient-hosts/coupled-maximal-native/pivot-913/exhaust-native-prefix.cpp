// Dynamic exact cover with the ambient cap tracked in original projective axes.
// The input and canonical split order are fixed independently of the node budget.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=1093, G=37;
using Bits=bitset<N>;
using Mask=uint64_t;
struct Mark {
    int host,quad;
    Mask groups;
    vector<int> pos;
    Bits positive,ordinary,forbids;
};
vector<Mark> marks;
int sec[N][N][2];
int count(Mask x){return __builtin_popcountll(x);}
int join(int a,int b,int sign) {
    int result=0;
    for(int unit=1;unit<2187;unit*=3){
        result+=((a%3+sign*(b%3)+6)%3)*unit;
        a/=3;b/=3;
    }
    return result;
}
using Word=uint64_t;
#ifndef NATIVE_CATALOGUE_WORDS
#define NATIVE_CATALOGUE_WORDS 54
#endif
constexpr int L=NATIVE_CATALOGUE_WORDS;
using Live=array<Word,L>;
struct Node {
    Live live{};
    Bits positive;
    vector<int> shorts;
    Mask covered=0;
};
vector<Live> compat;
array<vector<int>,N> containing;
array<vector<pair<int,Word>>,G> groupmask;
uint64_t visited=0,dead=0,budget=0,finish_count=0;
int max_covered=0;
vector<int> solution;
inline void erase(Live& b,int id){b[id/64]&=~(Word(1)<<(id%64));}
inline bool member(const Live& b,int id){return b[id/64]&(Word(1)<<(id%64));}
Node keep(const Node& parent,int i) {
    if(!member(parent.live,i))throw runtime_error("incompatible prefix");
    Node child=parent;
    for(int z=0;z<L;z++)child.live[z]&=compat[i][z];
    for(int x:marks[i].pos) if(!parent.positive[x]) {
        for(int y:parent.shorts) for(int z:sec[x][y]) for(int id:containing[z]) erase(child.live,id);
        child.positive.set(x);child.shorts.push_back(x);
    }
    child.covered|=marks[i].groups;
    return child;
}
int constrained(const Node& s,vector<int>& options) {
    int least=100000,g=-1;
    for(int k=0;k<G;k++)if(!(s.covered&(Mask(1)<<k))) {
        int n=0;
        for(auto [j,word]:groupmask[k]) n+=count(s.live[j]&word);
        if(n<least){g=k;least=n;if(!n)break;}
    }
    if(g<0)return g;
    for(auto [j,w]:groupmask[g])for(Word m=w&s.live[j];m;m&=m-1)
        options.push_back(64*j+__builtin_ctzll(m));
    return g;
}
bool exhaust(const Node& n,vector<int>& path) {
    if(visited==budget)return false;
    visited++;max_covered=max(max_covered,count(n.covered));
    if(count(n.covered)==G){solution=path;finish_count++;return true;}
    vector<int> choices;constrained(n,choices);
    if(choices.empty()){dead++;return true;}
    for(int i:choices) {
        path.push_back(i);
        bool done=exhaust(keep(n,i),path);
        path.pop_back();
        if(!solution.empty())return true;
        if(!done)return false;
    }
    return true;
}
int main(int argc,char**argv) {
    if(argc<4){cerr<<"instance base nodes [successive zero-based branch indices]\n";return 2;}
    int base=stoi(argv[2])-1;if(base< -1||base>=6)return 2;
    budget=stoull(argv[3]);
    ifstream in(argv[1]);if(!in)return 3;array<int,N> axes;array<int,2187> index{};
    for(int i=0;i<N;i++) {in>>axes[i];index[axes[i]]=index[join(0,axes[i],-1)]=i;}
    for(int i=0;i<N;i++)for(int j=0;j<i;j++)for(int k=0;k<2;k++)
        sec[i][j][k]=sec[j][i][k]=index[join(axes[i],axes[j],k?1:-1)];
    int na,nm;in>>na;Node start;Bits anchorbad;
    for(int i=0,x;i<na;i++){
        in>>x;for(int y:start.shorts)for(int v:sec[x][y])anchorbad.set(v);
        start.shorts.push_back(x);start.positive.set(x);
    }
    in>>nm;if(!in||nm<1||nm>64*L)return 3;
    marks.resize(nm);compat.resize(nm);
    array<Live,G> membership{};
    for(int id=0;id<nm;id++) {
        Mark& m=marks[id];in>>m.host>>m.quad>>m.groups;
        for(int i=0,x;i<13;i++) {
            in>>x;
            if((m.quad>>i)&1){m.pos.push_back(x);m.positive.set(x);containing[x].push_back(id);}
            else m.ordinary.set(x);
        }
        for(int x:m.pos)for(int y:m.pos)if(x<y)for(int v:sec[x][y])m.forbids.set(v);
        if((m.ordinary&start.positive).none() && (m.positive&anchorbad).none() && (m.forbids&start.positive).none())
            start.live[id/64]|=Word(1)<<(id%64);
        for(Mask gs=m.groups;gs;gs&=gs-1)membership[__builtin_ctzll(gs)][id/64]|=Word(1)<<(id%64);
    }
    for(int i=0;i<nm;i++)for(int j=0;j<i;j++) {
        const auto &a=marks[i],&b=marks[j];
        if((a.groups&b.groups) || (a.ordinary&(b.ordinary|b.positive)).any()
           || (a.positive&b.ordinary).any() || (a.forbids&b.positive).any() || (b.forbids&a.positive).any())continue;
        compat[i][j/64]|=Word(1)<<(j%64);
        compat[j][i/64]|=Word(1)<<(i%64);
    }
    for(int k=0;k<G;k++)for(int w=0;w<L;w++)if(membership[k][w])groupmask[k].emplace_back(w,membership[k][w]);
    vector<int> path;
    for(int r=0;base>=0 && r<6;r++) for(int which=0;which<2;which++) {
        int n;in>>n;for(int i=0,id;i<n;i++){in>>id;if(r==base && !which){start=keep(start,id);path.push_back(id);}}
    }
    if(!in)return 3;
    for(int arg=4;arg<argc;arg++){
        vector<int> choices;int g=constrained(start,choices),k=stoi(argv[arg]);
        if(k<0||k>=int(choices.size())){cerr<<"bad prefix "<<g<<" "<<choices.size()<<"\n";return 4;}
        int id=choices[k];cout<<"split "<<g<<" "<<choices.size()<<" "<<k<<" "<<marks[id].host<<" "<<marks[id].quad<<"\n";
        start=keep(start,id);path.push_back(id);
    }
    vector<int> opts;int g=constrained(start,opts);
    cout<<"next_group_index "<<g<<" options "<<opts.size()<<"\n";
    bool completed=exhaust(start,path);
    cout<<"status "<<(!solution.empty()?"witness":completed?"closed":"budget")<<" nodes "<<visited<<" dead "<<dead<<" max_groups "<<max_covered<<"\n";
    for(int i:solution)cout<<"mark "<<marks[i].host<<" "<<marks[i].quad<<"\n";
}

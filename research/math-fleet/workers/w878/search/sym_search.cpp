// Emit a preorder decision tree using the W878 Classifier's split, symSplit,
// deadPoint, deadLine and model constructors. Every pruning assertion is also
// tested by the independent Lean replay. See sym_render.py for wire format.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <tuple>
using std::array;
using Word = uint64_t;
constexpr Word leftHalf = 255, rightHalf = 65280, leaves = 65535;
constexpr Word extras = Word(15) << 31, active = leaves | extras;
constexpr Word bit(int i) { return Word(1) << i; }
int pop(Word w) {return __builtin_popcountll(w);}
int first(Word w) {return __builtin_ctzll(w);}
int take(Word& w) {int i=first(w);w&=w-1;return i;}
using Rows = array<Word,35>;
struct State {
    array<Rows,2> adj{}, forb{};
    array<Word,2> room{active,active};
    void update(int p,int l,bool yes,bool add) {
        auto &m=yes?adj:forb;
        m[0][p]^=bit(l);m[1][l]^=bit(p);
        if(yes){
            if(pop(m[0][p])==(add?3:2))room[0]^=bit(p);
            if(pop(m[1][l])==(add?3:2))room[1]^=bit(l);
        }
    }
    void initialize(int mask) {
        auto edge=[&](int p,int l){update(p,l,true,true);};
        edge(20,26);
        for(int i=0;i<2;i++){edge(20,24+i);edge(21+i,26);}
        for(int i=0;i<4;i++){edge(16+i,24+i/2);edge(21+i/2,27+i);}
        for(int i=0;i<8;i++){edge(16+i/2,16+i);edge(23+i,27+i/2);}
        for(int i=0;i<16;i++){edge(i,16+i/2);edge(23+i/2,i);}
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)
            update(31+i,31+j,bool(mask&(1<<(4*i+j))),true);
        room[0]&=active;room[1]&=active;
    }
    static Word hop(Word seen,const Rows &rows) {
        Word result=0;while(seen)result|=rows[take(seen)];return result;
    }
    Word forbidden(int side,int v) const {
        const auto &a=adj[side],&b=adj[1-side];
        Word s1=a[v],v0=bit(v),s2=hop(s1,b)&~v0,s3=hop(s2,a)&~s1;
        Word s4=hop(s3,b)&~(s2|v0),s5=hop(s4,a)&~(s3|s1);
        Word s6=hop(s5,b)&~(s4|s2|v0),s7=hop(s6,a);
        return s1|s3|s5|s7;
    }
    int checkBlock(int side,int v) const {
        if(v>=16)return 0;
        Word f=forb[side][v];
        int level=0;
        for(int s=1;s<=4;s++){
            int n=1<<s,start=(v>>s)<<s;
            for(int i=start;i<start+n;i++)
                if(adj[side][i]!=bit((side==0?16:23)+i/2)||forb[side][i]!=f)
                    return level;
            level=s;
        }
        return level;
    }
    int bestSym(int p,int l) const {
        int a=checkBlock(0,p),b=checkBlock(1,l);
        return a>b?4+a:b;
    }
    void orbitUpdate(int p,int l,int sym,bool add) {
        if(!sym){update(p,l,false,add);return;}
        int size=1<<((sym-1)%4+1),v=sym<=4?l:p;
        int base=(v/size)*size;
        for(int i=base;i<base+size;i++)
            if(sym<=4)update(p,i,false,add);else update(i,l,false,add);
    }
};
struct Solver {
    State graph;
    uint64_t limit=0,nodes=0,models=0, dead=0, sym=0;
    int depth=0;
    bool truncated=false,preferExtra=true;
    std::ofstream trace, positives;
    void emit(unsigned token) {
        if(trace){trace.put(char(token&255));trace.put(char(token>>8));}
    }
    void solve(int level) {
        if(truncated)return;
        if(limit && nodes>=limit){truncated=true;return;}
        nodes++;depth=std::max(depth,level);
        array<Rows,2> choices{};
        for(Word wr=graph.room[0];wr;){
            int r=take(wr);
            Word cs=graph.room[1]&~(graph.forb[0][r]|graph.forbidden(0,r));
            choices[0][r]=cs;
            while(cs)choices[1][take(cs)]|=bit(r);
        }
        int bp=-1,bl=-1;
        auto best=std::make_tuple(2,100,2,100);
        for(int s=0;s<2;s++)for(Word vs=graph.room[s];vs;){
            int v=take(vs);Word cand=choices[s][v];
            int deficit=3-pop(graph.adj[s][v]);
            int slots=bool(cand&leftHalf)+bool(cand&rightHalf)+std::min(3,pop(cand&extras));
            if(slots<deficit){emit(35*s+v);dead++;return;}
            Word domain=cand;
            if(slots==deficit) {
                for(Word half:{leftHalf,rightHalf}){
                    Word cs=cand&half;
                    if(cs && pop(cs)<pop(domain))domain=cs;
                }
                if(cand&extras)domain=bit(first(cand&extras));
            }
            auto rate=std::make_tuple(int(preferExtra && v<31),pop(domain),int(v<31),v);
            if(rate<best){
                int z=first(domain);bp=s==0?v:z;bl=s==0?z:v;best=rate;
            }
        }
        if(bp<0){
            if(graph.room[0]||graph.room[1])std::abort();
            emit(65535);models++;
            if(positives){
                for(int i=0;i<35;i++)positives<<graph.adj[0][i]<<(i==34?'\n':' ');
            }
            return;
        }
        int symmetry=graph.bestSym(bp,bl);
        emit(70+(symmetry*35+bp)*35+bl);sym+=symmetry!=0;
        graph.update(bp,bl,true,true);solve(level+1);graph.update(bp,bl,true,false);
        if(truncated)return;
        graph.orbitUpdate(bp,bl,symmetry,true);solve(level+1);graph.orbitUpdate(bp,bl,symmetry,false);
    }
};
int main(int argc,char**argv){
    if(argc<2||argc>5)return 1;
    int mask=std::stoi(argv[1]);
    Solver s;
    if(argc>2)s.limit=std::stoull(argv[2]);
    if(argc>3 && std::string(argv[3])!="-"){
        s.trace.open(std::string(argv[3])+".tokens", std::ios::binary);
        s.positives.open(std::string(argv[3])+".models");
        if(!s.trace||!s.positives)return 2;
    }
    if(argc>4)s.preferExtra=std::string(argv[4])=="extras";
    s.graph.initialize(mask);
    s.solve(0);
    std::cout<<"{\"mask\":"<<mask<<",\"nodes\":"<<s.nodes<<",\"dead\":"<<s.dead
             <<",\"models\":"<<s.models<<",\"sym_splits\":"<<s.sym<<",\"depth\":"<<s.depth
             <<",\"complete\":"<<(s.truncated?"false":"true")<<"}\n";
}

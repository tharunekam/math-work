// Enumerate degree-three, girth-at-least-ten completions of each rooted leaf case.
// Input: excess mask, 16 hexadecimal extra-point attachment nibbles (to B leaves),
// and 16 extra-line nibbles (to A leaves). A and B are heap trees of size 31.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Bits = unsigned __int128;
using Row = array<int,3>;
constexpr int N=70;
Bits bit(int i){return Bits{1}<<i;}
int pop_first(Bits& x) {
    uint64_t low=uint64_t(x);
    int i=low ? __builtin_ctzll(low) : 64+__builtin_ctzll(uint64_t(x>>64));
    x &= x-1; return i;
}
struct Search {
    array<Bits,N> adj{};
    array<int,N> degree{};
    uint64_t nodes=0, solutions=0, limit=0;
    bool stopped=false;
    vector<pair<int,int>> edges;
    string tag;
    ostream* solutions_out=nullptr;
    Bits radius(int v,int depth) const {
        Bits seen=bit(v), frontier=seen;
        for(int k=0;k<depth && frontier;k++) {
            Bits next=0;
            while(frontier)next|=adj[pop_first(frontier)];
            frontier=next&~seen; seen|=frontier;
        }
        return seen;
    }
    void add(int v,int w){adj[v]|=bit(w);adj[w]|=bit(v);degree[v]++;degree[w]++;}
    void remove(int v,int w){adj[v]^=bit(w);adj[w]^=bit(v);degree[v]--;degree[w]--;}
    bool attach(int v,int w){
        if(degree[v]>=3 || degree[w]>=3 || (radius(v,7)&bit(w)))return false;
        add(v,w);return true;
    }
    bool init(int mask,const string& pa,const string& pb) {
        if(pa.size()!=16 || pb.size()!=16)abort();
        for(int i=1;i<31;i++){add((i-1)/2,i);add(31+(i-1)/2,31+i);}add(0,31);
        for(int i=0;i<4;i++)for(int j=0;j<4;j++)
            if(mask>>(4*i+j)&1)if(!attach(62+i,66+j))return false;
        for(int j=0;j<16;j++)for(int i=0;i<4;i++) {
            int a=stoi(pa.substr(j,1),nullptr,16),b=stoi(pb.substr(j,1),nullptr,16);
            if((a>>i&1) && !attach(62+i,46+j))return false;
            if((b>>i&1) && !attach(66+i,15+j))return false;
        }
        for(int i=62;i<70;i++)if(degree[i]!=3)abort();
        return true;
    }
    void dfs(){
        if(stopped)return;
        if(limit && nodes>=limit){stopped=true;return;}
        nodes++;
        // Only leaf-leaf edges are unfilled. A valid second neighbor in one half
        // is impossible: that half has tree diameter six.
        array<unsigned,32> choices{};
        for(int i=0;i<16;i++)if(degree[15+i]<3) {
            Bits banned=radius(15+i,7);
            for(int j=0;j<16;j++)
                if(degree[46+j]<3 && !(banned&bit(46+j))){
                    choices[i]|=1u<<j;choices[16+j]|=1u<<i;
                }
        }
        int best=1000,which=-1,required=0;
        for(int v=0;v<32;v++){
            int d=3-degree[v<16?15+v:46+v-16];
            if(!d)continue;
            unsigned c=choices[v];
            int ways=d==2 ? __builtin_popcount(c&255)*__builtin_popcount(c>>8) : __builtin_popcount(c);
            if(!ways)return;
            if(ways<best){which=v;best=ways;required=d;}
        }
        if(which<0){
            solutions++;
            if(solutions_out){*solutions_out<<tag;for(auto [a,b]:edges)*solutions_out<<' '<<a<<','<<b;*solutions_out<<'\n';}
            return;
        }
        unsigned opts=choices[which];
        auto select=[&](int z,bool undo){
            int a=which<16?which:z,b=which<16?z:which-16;
            if(undo){remove(15+a,46+b);edges.pop_back();}
            else{add(15+a,46+b);edges.emplace_back(a,b);}
        };
        for(int a=0;a<16 && !stopped;a++)if(opts>>a&1){
            if(required==2 && a>=8)break;
            select(a,false);
            if(required==1)dfs();
            else for(int b=8;b<16 && !stopped;b++)if(opts>>b&1){
                // Adding two previously permitted edges at the same vertex may
                // close a cycle through a short non-tree path between endpoints.
                int v=which<16?15+which:46+which-16;
                int w=which<16?46+b:15+b;
                if(radius(v,7)&bit(w))continue;
                select(b,false);dfs();select(b,true);
            }
            select(a,true);
        }
    }
};
int main(int argc,char**argv){
    if(argc<2 || argc>4)return 1;
    ifstream in(argv[1]);if(!in)return 1;
    uint64_t cap=argc>=3?stoull(argv[2]):0;ofstream found;
    if(argc==4){found.open(argv[3]);if(!found)return 1;}
    int m;string p,q;
    while(in>>m>>p>>q){
        Search s;s.limit=cap;s.tag=to_string(m)+" "+p+" "+q;if(argc==4)s.solutions_out=&found;
        bool possible=s.init(m,p,q);
        if(possible)s.dfs();
        cout<<m<<" "<<p<<" "<<q<<" "<<(s.stopped?"partial":"complete")<<" "<<s.nodes<<" "<<s.solutions<<"\n";
    }
}

// Select disjoint gadget layouts by the neutral-tile matching available on their open high ports.
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Bits=array<uint64_t,4>;
struct Row {int kind; Bits mask{}; vector<int> cols;vector<pair<int,int>> edges;};
vector<Row> rows;vector<int> bytype[4];int vertex_count;
bool disjoint(const Bits&a,const Bits&b){return !((a[0]&b[0])|(a[1]&b[1])|(a[2]&b[2])|(a[3]&b[3]));}
Bits combined(const Bits&a,const Bits&b){return {a[0]|b[0],a[1]|b[1],a[2]|b[2],a[3]|b[3]};}
struct Geometry {int value,matching,covered,count;};
bool acyclic(const vector<int>&ids){
    int par[180];iota(par,par+vertex_count,0);
    auto root=[&](int x){while(x!=par[x])x=par[x];return x;};
    for(int i:ids)for(auto[x,y]:rows[i].edges){x=root(x);y=root(y);if(x==y)return false;par[x]=y;}
    return true;
}
Geometry evaluate(const Bits&busy){
    array<array<uint64_t,2>,103> adj{};int tilecount=0;
    for(int id:bytype[0]){const Row &r=rows[id];if(!disjoint(r.mask,busy))continue;++tilecount;int n=r.cols.size()/2;
        for(int j=0;j<n;j++){int a=r.cols[j],b=r.cols[n+j]-103;adj[a][b/64]|=1ULL<<(b%64);}}
    array<int,102> mat,seen{};mat.fill(-1);
    auto dfs=[&](auto&&self,int x,int tick)->bool{
        for(int p=0;p<2;p++){uint64_t v=adj[x][p];while(v){int b=p*64+__builtin_ctzll(v);v&=v-1;if(seen[b]==tick)continue;seen[b]=tick;
            if(mat[b]<0 || self(self,mat[b],tick)){mat[b]=x;return true;}}}return false;
    };
    int match=0,covered=0;uint64_t targets[2]={};int flexibility=0;
    for(int i=0;i<103;i++){int degree=__builtin_popcountll(adj[i][0])+__builtin_popcountll(adj[i][1]);covered+=degree>0;flexibility+=min(degree,5);targets[0]|=adj[i][0];targets[1]|=adj[i][1];if(degree && dfs(dfs,i,i+1))++match;}
    covered+=__builtin_popcountll(targets[0])+__builtin_popcountll(targets[1]);
    return {match*120+covered*9+flexibility+min(tilecount,220)/3,match,covered,tilecount};
}
Bits occupancy(const vector<int>&g){Bits b{};for(int id:g)b=combined(b,rows[id].mask);return b;}
int main(int argc,char**argv){
    if(argc!=6)return 2;ifstream matrix(argv[1]),seed_file(argv[2]);ofstream log(argv[3]);int seconds=stoi(argv[4]),seed=stoi(argv[5]);mt19937 rng(seed);
    int columns,primary,nrows;matrix>>columns>>primary>>vertex_count>>nrows;if(primary!=206||columns>256||vertex_count>180)return 3;
    for(int i=0;i<nrows;i++){int id,kind,n;matrix>>id>>kind>>n;Row r;r.kind=kind;while(n--){int c;matrix>>c;r.cols.push_back(c);r.mask[c/64]|=1ULL<<(c%64);}matrix>>n;while(n--){int a,b;matrix>>a>>b;r.edges.emplace_back(a,b);}rows.push_back(r);bytype[kind].push_back(i);}
    vector<int> initial;for(int x;seed_file>>x;)initial.push_back(x);int q=(initial.size()-1)/2,goal=100-5*q;
    vector<int> state=initial,best_state=state;Geometry current=evaluate(occupancy(state)),best=current;unsigned long long attempts=0,accepted=0,generated=0;set<vector<int>> recorded;
    auto save=[&](const vector<int>&s,Geometry g){vector<int> key=s;sort(key.begin(),key.end());if(!recorded.insert(key).second)return;
        log<<"{\"q\":"<<q<<",\"required\":"<<goal<<",\"matching\":"<<g.matching<<",\"covered\":"<<g.covered<<",\"eligible_tiles\":"<<g.count<<",\"iteration\":"<<attempts<<",\"row_ids\":[";
        for(int j=0;j<key.size();j++)log<<(j?",":"")<<key[j];log<<"]}\n";log.flush();};save(state,current);
    auto end=chrono::steady_clock::now()+chrono::seconds(seconds);
    while(chrono::steady_clock::now()<end){++attempts;if(attempts%2000==0){state=best_state;current=best;}
        vector<int> order=state;shuffle(order.begin(),order.end(),rng);int drop=1+rng()%min(8,(int)order.size());vector<int> types;
        for(int i=0;i<drop;i++){types.push_back(rows[order.back()].kind);order.pop_back();}Bits b=occupancy(order);bool ok=true;
        for(int kind:types){int picked=-1,n=0;for(int id:bytype[kind])if(disjoint(b,rows[id].mask)){++n;if(rng()%n==0)picked=id;}
            if(picked<0){ok=false;break;}order.push_back(picked);b=combined(b,rows[picked].mask);}
        if(!ok||!acyclic(order))continue;
        ++generated;Geometry next=evaluate(b);double temp=25+((attempts/400)%5)*15;
        if(next.value>=current.value||uniform_real_distribution<double>(0,1)(rng)<exp((next.value-current.value)/temp)){state=order;current=next;++accepted;}
        if(next.value>best.value){best=next;best_state=order;save(order,next);}
        if(next.matching==goal && recorded.size()<160){save(order,next);if(recorded.size()>=158)break;}
    }
    cout<<"q="<<q<<" required="<<goal<<" bestMatching="<<best.matching<<" covered="<<best.covered<<" attempts="<<attempts<<" generated="<<generated<<" accepted="<<accepted<<'\n';
}

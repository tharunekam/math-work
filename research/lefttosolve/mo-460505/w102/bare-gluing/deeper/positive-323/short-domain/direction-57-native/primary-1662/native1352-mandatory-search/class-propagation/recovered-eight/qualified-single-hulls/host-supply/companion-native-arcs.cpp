// Necessary native domains for each possible single signed family at specimen 323 native7#1352.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
constexpr int N=2187, M=36;
using Bits=vector<uint64_t>;
uint16_t addv[N][N],invv[N],repv[N];
void require(bool x,const char* s){if(!x)throw runtime_error(s);}
struct Row{int m,id;vector<pair<int,int>> cells;vector<int> demanded;};
struct Wit{uint32_t key;uint16_t m,x,y,z;};
static_assert(sizeof(Wit)==12);
struct Bank{
 int words;
 array<int,M> begin{},end{},sizes{};
 Bits live,zero;
 vector<Bits> occurs,longIn,cap,shortPartner;
 unordered_map<int,Bits> signedTable,signedDemand,cache;
 unordered_map<int,vector<uint16_t>> conflicts;
 unordered_map<int,vector<int>> closure;
 vector<int> fixed;
 array<int,N> fixedAt;
 array<int,3> axes(int d,int t) const {return {d,repv[addv[d][t]],repv[addv[d][invv[t]]]};}
 int canonical(int d,int t)const{auto a=axes(d,t);return N*min({a[0],a[1],a[2]})+t;}
 void put(Bits& b,int i){b[i>>6]|=1ULL<<(i%64);}
 const Bits& get(const unordered_map<int,Bits>& tbl,int k)const{
    auto p=tbl.find(k);return p==tbl.end()?zero:p->second;
 }
 void insert(unordered_map<int,Bits>& tbl,int k,int i){
    auto p=tbl.find(k);if(p==tbl.end())p=tbl.emplace(k,zero).first;put(p->second,i);
 }
 void load(string dir){
    ifstream fi(dir+"/fixed.tsv"),host(dir+"/rows.tsv"),gh(dir+"/horn.tsv");require(fi&&host&&gh,"missing signed data");
    fixedAt.fill(-1);int k;while(fi>>k){fixed.push_back(k);int d=k/N,t=k%N;for(int e:axes(d,t))fixedAt[e]=t;}
    vector<Row> rows;int m,idx,n,q;
    while(host>>m>>idx){
        Row r{m,idx,{},{}};for(int j=0;j<13;j++){int d,t;host>>d>>t;r.cells.emplace_back(d,t);}
        host>>n;for(int i=0;i<n;i++){host>>q;r.demanded.push_back(q);}require(bool(host),"truncated native host");
        rows.push_back(move(r));sizes[m]++;
    }
    while(gh>>k>>n){auto& c=closure[k];for(int i=0;i<n;i++){gh>>q;c.push_back(q);}require(bool(gh),"truncated signed implication");}
    int total=0;for(int m=0;m<M;m++){require(sizes[m]>0,"empty starting domain");begin[m]=total;total+=(sizes[m]+63)/64;end[m]=total;}
    words=total;zero=Bits(words);live=zero;occurs.assign(N,zero);longIn.assign(N,zero);cap.assign(N,zero);shortPartner.assign(N,zero);
    array<int,M> local{};
    for(auto& r:rows){
        int i=64*begin[r.m]+local[r.m]++;put(live,i);
        for(auto [d,t]:r.cells){int k=canonical(d,t);insert(signedTable,k,i);if(t)put(longIn[d],i);}
        vector<int> demanded=r.demanded;demanded.insert(demanded.end(),fixed.begin(),fixed.end());set<int> shorts;
        for(int k:demanded){int d=k/N,t=k%N;insert(signedDemand,k,i);for(int e:axes(d,t))put(occurs[e],i);if(!t)shorts.insert(d);}
        for(int a:shorts)for(int b:shorts)if(a<b){
            put(cap[repv[addv[a][b]]],i);put(cap[repv[addv[a][invv[b]]]],i);
        }
    }
 }
 void ingest(const char* path){
    ifstream input(path,ios::binary);uint32_t header[2];require(bool(input),"missing signed-pair proofs");uint64_t total=0;
    while(input.read(reinterpret_cast<char*>(header),8)){
        int s=header[0]/N;require(header[0]%N==0,"left sign must be short");vector<Wit> rows(header[1]);input.read(reinterpret_cast<char*>(rows.data()),12*rows.size());require(bool(input),"partial row");
        for(auto &r:rows){
            conflicts[r.key].push_back(s);auto it=signedDemand.find(r.key);if(it!=signedDemand.end())for(int w=0;w<words;w++)shortPartner[s][w]|=it->second[w];
        }
        total+=rows.size();
    }
    require(input.eof() && total==2550969,"wrong conditional pair frontier");
 }
 void directlyBlocked(int k,Bits& b)const{
    const int d=k/N,t=k%N;const auto ds=axes(d,t);const auto& a=occurs[ds[0]],&c=occurs[ds[1]],&e=occurs[ds[2]],&matching=get(signedDemand,k);
    if(t){
        const auto& hole=longIn[repv[t]],&own=get(signedTable,k);
        for(int w=0;w<words;w++)b[w]=((a[w]|c[w]|e[w])&~matching[w])|(hole[w]&~own[w]);
    }else{
        for(int w=0;w<words;w++)b[w]=(a[w]&~matching[w])|cap[d][w]|shortPartner[d][w];
    }
    auto it=conflicts.find(k);
    if(it!=conflicts.end())for(int s:it->second){
        const auto found=signedDemand.find(s*N);if(found==signedDemand.end())continue;
        const auto& hit=found->second;for(int w=0;w<words;w++)b[w]|=hit[w];
    }
 }
};
int main(int argc,char** argv){
 require(argc==4,"usage folder-with-exports proof-pairs.bin output.tsv");
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)addv[x][y]=(x%3+y%3)%3+3*addv[x/3][y/3];
 for(int x=0;x<N;x++){invv[x]=addv[x][x];repv[x]=min<int>(x,invv[x]);}
 Bank B;string dir=argv[1];B.load(dir);B.ingest(argv[2]);ifstream mf(dir+"/mask.bin",ios::binary);
 vector<uint8_t> mask((N*N+7)/8);mf.read((char*)mask.data(),mask.size());require(bool(mf)&&mf.peek()==EOF,"bad bitmask");
 for(auto const& row:B.closure)for(int q:row.second)if(!B.cache.count(q)){Bits b(B.words);B.directlyBlocked(q,b);B.cache.emplace(q,move(b));}
 ofstream out(argv[3]);require(bool(out),"cannot open result");Bits filter(B.words);int live=0,rejected=0;
 for(int d=1;d<N;d++)if(repv[d]==d)for(int t=0;t<N;t++){
    int k=N*d+t;auto axes=B.axes(d,t);if(B.canonical(d,t)!=k || axes[1]==0||axes[2]==0 || (mask[k>>3]>>(k%8)&1))continue;
    bool touches=false;for(int e:axes)if(B.fixedAt[e]>=0){touches=true;break;}if(touches)continue;
    live++;B.directlyBlocked(k,filter);auto root=B.closure.find(k);if(root!=B.closure.end())for(int q:root->second){
        const auto &extra=B.cache.at(q);for(int w=0;w<B.words;w++)filter[w]|=extra[w];
    }
    int fail=-1;for(int m=0;m<M;m++){
        bool found=false;for(int w=B.begin[m];w<B.end[m];w++)if(B.live[w]&~filter[w]){found=true;break;}
        if(!found && (fail<0 || B.sizes[m]<B.sizes[fail]))fail=m;
    }
    if(fail>=0){out<<k<<" "<<fail<<" "<<B.sizes[fail]<<"\n";rejected++;}
 }
 cerr<<"eligible signed families "<<live<<" failures "<<rejected<<" unique companion targets "<<B.conflicts.size()<<" retained native rows ";int sz=0;for(int x:B.sizes)sz+=x;cerr<<sz<<"\n";
}

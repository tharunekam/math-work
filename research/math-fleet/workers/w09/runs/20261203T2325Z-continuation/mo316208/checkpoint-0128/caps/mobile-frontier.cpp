// Bidirectional exact cover with a free OUT sink. Enumerates both cap parities.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <cstdlib>
#include <unordered_set>
#include <queue>
#include <random>
#include <unordered_map>
#include <vector>
#ifdef WIDE_FRONTIER
struct U{
 using V=__uint128_t;V lo=0,hi=0;
 constexpr U(uint64_t x=0):lo(x){} constexpr U(V x,V y):lo(x),hi(y){}
 explicit operator bool() const{return lo||hi;} explicit operator uint64_t() const{return uint64_t(lo);}
 friend U operator~(U a){return {~a.lo,~a.hi};} friend U operator&(U a,U b){return {a.lo&b.lo,a.hi&b.hi};} friend U operator|(U a,U b){return {a.lo|b.lo,a.hi|b.hi};} friend U operator^(U a,U b){return {a.lo^b.lo,a.hi^b.hi};}
 friend bool operator==(U a,U b){return a.lo==b.lo && a.hi==b.hi;} friend bool operator!=(U a,U b){return !(a==b);}
 friend U operator>>(U a,int k){if(!k)return a;if(k>=128)return {a.hi>>(k-128),0};return {(a.lo>>k)|(a.hi<<(128-k)),a.hi>>k};}
 friend U operator<<(U a,int k){if(!k)return a;if(k>=128)return {0,a.lo<<(k-128)};return {a.lo<<k,(a.hi<<k)|(a.lo>>(128-k))};}
 U& operator>>=(int k){return *this=*this>>k;} U& operator|=(U b){return *this=*this|b;}
};
constexpr int bitwidth=256;
#else
using U=__uint128_t;
constexpr int bitwidth=128;
#endif
using namespace std;
struct Hash{size_t operator()(U x)const{uint64_t a=uint64_t(x),b=uint64_t(x>>64);
#ifdef WIDE_FRONTIER
 a^=uint64_t(x>>128);b^=uint64_t(x>>192);
#endif
a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;b=(b^(b>>27))*0x94d049bb133111ebULL;return a^(b*0x9e3779b97f4a7c15ULL);}};
int span(U x){for(int j=bitwidth-64;j>=0;j-=64){uint64_t w=uint64_t(x>>j);if(w)return j/2+32-__builtin_clzll(w)/2;}return 0;}
int pop(U x){int n=0;for(int j=0;j<bitwidth;j+=64)n+=__builtin_popcountll(uint64_t(x>>j));return n;}
U reverse_complement(U x){U q=0;while(x){q=(q<<2)|(3^(x&3));x>>=2;}return q;}
struct Tile{U mask=0;vector<pair<int,int>> arcs;};
struct Node{U mask;int parent,tile,p;bool used,s;unsigned char offset=0;};
const U target=U(0x100816189f1eff9ULL);
using KeyMap=unordered_map<U,int,Hash>;
int tilecount,sec,maxstates,seed,par,mode,window;
vector<Tile> ts;vector<Node> graph;int npairs=0,nvalid=0,sinkid;
U fullmask(int w){return w?~U(0)>>(bitwidth-2*w):U(0);}
int semitested=0,semidisjoint=0,semipatched=0;
struct Sample{int ids[12];int visits=0;};
Sample samples[2][2][2][40];
void record(int id,mt19937& rng){auto st=graph[id];auto& b=samples[st.s][st.used][st.p%2][span(st.mask)/4];int v=++b.visits;if(v<=12)b.ids[v-1]=id;else if((rng()%v)<12)b.ids[rng()%12]=id;}
struct Components{
 vector<int> a,sz;vector<pair<int,int>> hist;
 Components(int n=0):a(n),sz(n,1){for(int i=0;i<n;i++)a[i]=i;}
 int root(int x){while(a[x]!=x)x=a[x];return x;}
 bool link(int x,int y){x=root(x);y=root(y);if(x==y)return false;if(sz[x]<sz[y])swap(x,y);a[y]=x;sz[x]+=sz[y];hist.emplace_back(x,y);return true;}
 void rewind(size_t h){while(hist.size()>h){auto [x,y]=hist.back();hist.pop_back();a[y]=y;sz[x]-=sz[y];}}
};
void save_seam(int A,int B,int roof,int spare){
 static const char* path=getenv("UPPER_SEAMS_FILE");static int best=99;static unordered_set<uint64_t> known;
 if(!path||spare>min(33,best+8)||known.size()>=4000)return;
 int C=roof-span(target)+24,sink=-1;vector<vector<int>>groups;uint64_t hash=1469598103934665603ULL;
 for(int k:{A,B}){int ord=0;while(graph[k].parent>=0){auto n=graph[k];int p=graph[n.parent].p+n.offset;
  if(n.tile==sinkid)sink=n.s?roof-p:p;else{vector<int> row={int(n.s),ord++};for(auto[a,b]:ts[n.tile].arcs){a+=p;b+=p;if(n.s){a=roof-a;b=roof-b;}row.push_back(a);row.push_back(b);hash=(hash^(a*1234567+b))*1099511628211ULL;}groups.push_back(row);}k=n.parent;}}
 hash^=C*46521+sink;if(!known.insert(hash).second)return;best=min(best,spare);
 ofstream out(path,ios::app);out<<C<<" "<<sink<<" "<<spare;
 for(auto& r:groups){out<<"|";for(int i=0;i<(int)r.size();i++){if(i)out<<" ";out<<r[i];}}out<<"\n";
}
int inspect(int A,int B,int roof){
 const int C=roof-span(target)+24;if(C<24 || C%2!=par)return 0;
 vector<int> next(roof+1,-1),prev(roof+1,-1);int sink=-1;
 for(int k:{A,B})while(graph[k].parent>=0){auto v=graph[k];auto parent=graph[v.parent];int q=parent.p+v.offset;
  if(v.tile==sinkid){sink=v.s?roof-q:q;}else for(auto [a,b]:ts[v.tile].arcs){a+=q;b+=q;if(v.s){a=roof-a;b=roof-b;}
   if(a<0||a>roof||b<0||b>roof||next[a]>=0||prev[b]>=0)return 0;next[a]=b;prev[b]=a;}
  k=v.parent;}
 if(sink<0||sink%2!=C%2)return 0;
 for(int i=0;i<=roof;i++){int off=i-(C-23);bool out=(off<0||bool(target&(U(1)<<(2*off))))&&i!=sink;bool in=off<0||bool(target&(U(2)<<(2*off)));
  if((next[i]>=0)!=out||(prev[i]>=0)!=in)return 0;}
 nvalid++;
 // Freeze thirty bulk packets, beyond every possible cap return by the strand bounds.
 vector<int>N=next;N.resize(C+256,-1);vector<pair<int,int>> pack={{5,9},{10,4},{17,-3},{22,-8},{8,2},{-1,11},{-4,14},{-13,23}};
 for(int k=0;k<30;k++)for(auto[a,b]:pack)N[C+8*k-a]=C+8*k-b;
 vector<int> mark(N.size());for(int i=0;i<(int)N.size();i++){if(mark[i])continue;int j=i;while(j>=0 && !mark[j]){mark[j]=i+1;j=N[j];}if(j>=0 && mark[j]==i+1)return 0;}
 cout<<"SAT "<<C<<" "<<sink<<"\n";for(int i=0;i<=roof;i++)if(next[i]>=0)cout<<i<<" "<<next[i]<<"\n";return 1;
}
int main(){cin>>tilecount>>sec>>maxstates>>seed>>par>>mode>>window;mt19937 rng(seed);
 for(int k=0;k<tilecount;k++){int t,m=0;cin>>t;int den=t<0?2:1;vector<int> ds(abs(t));for(auto& d:ds){cin>>d;m=max(m,abs(d));}if(2*m/den>=bitwidth/2)continue;
 for(int s:{1,-1}){Tile x;for(int d:ds){int a=(m+s*d)/den,b=(m-s*d)/den;x.mask|=(U(1)<<(2*a))|(U(2)<<(2*b));x.arcs.emplace_back(a,b);}ts.push_back(x);}}
 shuffle(ts.begin(),ts.end(),rng);sinkid=ts.size();ts.push_back({1,{}});
 vector<int> ds[2];for(int i=0;i<(int)ts.size();i++)for(int k=0;k<2;k++)if(ts[i].mask&(U(1)<<k))ds[k].push_back(i);
 vector<vector<U>> supports(window);for(int k=0;k<window;k++)for(int i=0;i<sinkid;i++)for(int sh=0;sh<=k/2;sh++)if(ts[i].mask&(U(1)<<(k-2*sh)))supports[k].push_back(ts[i].mask<<(2*sh));
 for(auto& row:supports)sort(row.begin(),row.end(),[](U a,U b){return pop(a)<pop(b);});
 auto extensible=[&](U M,int p,int s,bool used){int dummies=0;for(int k=0;k<window;k++)if(!(M&(U(1)<<k))){bool ok=false;for(U t:supports[k])if(!(M&t)){ok=true;break;}if(!ok && (used||k%2||(p+k/2)%2!=(s?1:par)||++dummies>1))return false;}return true;};
 KeyMap seen[2][2][2];priority_queue<pair<double,int>>queue[2];
 graph.push_back({0,-1,-1,0,false,0});graph.push_back({reverse_complement(target),-1,-1,0,false,1});
 for(int s:{0,1}){seen[s][0][0][graph[s].mask]=s;queue[s].push({0,s});}
 if(mode==4)queue[0].pop();
 struct Bucket{int ids[3]={-1,-1,-1};unsigned visits=0;};
 const int probes=5,nb=4096;vector<Bucket> band(mode>=5?8*probes*nb:0);uint64_t filter[probes];
 for(int h=0;h<probes;h++){uint64_t x=(uint64_t(rng())<<32)|rng(),y=(uint64_t(rng())<<32)|rng();filter[h]=x&y;}
 auto near=[&](int side,int used,int parity,U m,int id){
  int dist=128;uint64_t lo=uint64_t(m),hi=uint64_t(m>>64);uint64_t folded=lo^(hi*0x100000001ULL);
  for(int h=0;h<probes;h++){int key=(((folded&filter[h])*0x9e3779b97f4a7c15ULL)>>52);auto& b=band[(((4*side+2*used+parity)*probes+h)*nb+key)];
   if(id>=0){unsigned v=++b.visits;if(v<=3)b.ids[v-1]=id;else if((rng()%v)<3)b.ids[rng()%3]=id;}
   else for(int j:b.ids)if(j>=0)dist=min(dist,pop(m^graph[j].mask));}
  return dist;
 };
 if(mode>=5){near(0,0,0,graph[0].mask,0);near(1,0,0,graph[1].mask,1);}
 bool patchmode=mode>=7;
 auto patch=[&](auto&& self,U g,int off,int side,int from,bool dummy,int depth,vector<pair<int,int>>&rows)->bool{
   if(!g)return !dummy;if(depth==0)return false;
   while(!(g&3)){g>>=2;off++;}
   int need=(g&1)?0:1,k=pop(g),w=span(g);if(k<6+(int)dummy && !(k==1&&dummy))return false;
   for(int t:ds[need]){
     if(t==sinkid && (!dummy || (from+off)%2!=(side?1:par)))continue;
     U a=ts[t].mask;if((g&a)!=a)continue;
     rows.emplace_back(t,off);
     if(self(self,g^a,off,side,from,dummy&&t!=sinkid,depth-1,rows))return true;
     rows.pop_back();
   }return false;
 };
 auto semin=[&](int id)->bool{
   auto n=graph[id];int sw=span(n.mask),cnt=pop(n.mask),side=n.s;U rev=fullmask(sw)^reverse_complement(n.mask);
   for(int iter=0;iter<180;iter++){
    int oth=1-side,u=n.used?0:int(rng()&1),pa=rng()&1;
    int lo=max(0,sw/4-5),hi=min(39,sw/4+4);int bi=lo+rng()%(hi-lo+1);
    auto& q=samples[oth][u][pa][bi];if(!q.visits)continue;
    int j=q.ids[rng()%min(12,q.visits)];auto v=graph[j];int ow=span(v.mask),oc=pop(v.mask);
    for(int w=max(ow,sw);w<=max(ow,sw)+6 && 2*w<=bitwidth;w++){
     int roof=n.p+v.p+w-1,C=roof-span(target)+24;
     if(C<24 || C%2!=par)continue;
     bool dummy=!(n.used||v.used);int spare=2*w-cnt-oc;
     if(spare<(int)dummy || spare>32+(int)dummy)continue;
     U mark=rev<<(2*(w-sw));semitested++;
     if(mark&v.mask)continue;semidisjoint++;save_seam(side?j:id,side?id:j,roof,spare);
     U gap=fullmask(w)^(mark|v.mask);vector<pair<int,int>> how;
     if(!patch(patch,gap,0,oth,v.p,dummy,5,how))continue;
     semipatched++;size_t h=graph.size();int last=j;
     for(auto[t,o]:how){graph.push_back({0,last,t,v.p,u!=0,bool(oth),(unsigned char)o});last=graph.size()-1;}
     bool ok=inspect(side?last:id,side?id:last,roof);graph.resize(h);if(ok)return true;
    }
   }return false;
 };
 if(patchmode){record(0,rng);record(1,rng);}
 int zero=0;int maxp[2]={},expanded[2]={};auto until=chrono::steady_clock::now()+chrono::seconds(sec);bool stop=false;
 for(int it=0;!queue[0].empty()||!queue[1].empty();it++){
  if((int)graph.size()>maxstates ||(!(it&255)&&chrono::steady_clock::now()>until)){stop=true;break;}
  int s=it%2;if(queue[s].empty())s=1-s;int id=queue[s].top().second;queue[s].pop();auto n=graph[id];expanded[s]++;if(patchmode && !(it&7) && semin(id))return 0;
  Components tree(mode==8?n.p+bitwidth/2+1:0);
  if(mode==8){for(int last=id;graph[last].parent>=0;last=graph[last].parent){auto v=graph[last];int base=graph[v.parent].p+v.offset;for(auto[a,b]:ts[v.tile].arcs)tree.link(base+a,base+b);}}
  size_t anchor=tree.hist.size();
  for(int t:ds[bool(n.mask&1)]){if(n.mask&ts[t].mask)continue;if(t==sinkid&&(n.used||(n.p%2!=(s?1:par))))continue;
   if(mode==8){tree.rewind(anchor);bool legal=true;for(auto[a,b]:ts[t].arcs)if(!tree.link(n.p+a,n.p+b)){legal=false;break;}if(!legal)continue;}
   U M=n.mask|ts[t].mask;int p=n.p;while((M&3)==3){M>>=2;p++;}bool used=n.used||t==sinkid;if(s && !M)zero++;
   U opp=reverse_complement(M);int width=span(M);int opppar=(par+p+width-span(target)+23)&1;
   auto& om=seen[1-s][!used][opppar];auto hit=om.find(opp);
   if(hit!=om.end()){
    int roof=p+width+graph[hit->second].p-1;npairs++;
    if(roof>=29){graph.push_back({M,id,t,p,used,bool(s)});int neu=graph.size()-1;int found=inspect(s?hit->second:neu,s?neu:hit->second,roof);if(found)return 0;graph.pop_back();}}
   auto& m=seen[s][used][p%2];if(m.count(M)||!extensible(M,p,s,used))continue;
   double noise=double(rng())/rng.max(),score=0;int fills=pop(M),holes=2*width-fills;
   if(mode==0)score=-width-0.45*holes+9*noise;
   else if(mode==1)score=-0.8*width-0.12*holes+18*noise+min(p,100)*0.18;
   else if(mode==2)score=-0.5*width-0.5*holes+27*noise;
   else if(mode<5)score=-holes-0.22*width+5*noise;
   else {int dist=near(1-s,!used,opppar,opp,-1);score=-1.8*min(dist,32)-0.22*holes-0.12*width+noise*(mode==5?12:25);}
   maxp[s]=max(maxp[s],p);int first=graph.size();graph.push_back({M,id,t,p,used,bool(s)});m[M]=first;if(patchmode)record(first,rng);if(mode>=5)near(s,used,p%2,M,first);queue[s].push({score,first});
  }
 }
 cout<<(stop?"UNKNOWN":"CLOSED")<<" states="<<graph.size()<<" expanded="<<expanded[0]<<","<<expanded[1]<<" maxp="<<maxp[0]<<","<<maxp[1]<<" empty="<<zero<<" meetings="<<npairs<<" patch_tests="<<semitested<<" patch_disjoint="<<semidisjoint<<" patch_covers="<<semipatched<<" covers="<<nvalid<<"\n";
}

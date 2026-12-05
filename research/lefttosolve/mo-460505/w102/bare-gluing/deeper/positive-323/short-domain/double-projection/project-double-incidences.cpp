// Conditioned pencil incidence projection for two vector hosts of bare specimen 323.
// The input class map and flags must be restored by prepare-double-projection.py.
// A component meeting two mandatory owner planes off their common line forces
// their complete incidence vectors to agree. Cross-memberships of owners
// containing the line always agree, whether their two planes coincide or differ.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481,V=F*N;
using Vec=vector<int>;
template<class T> vector<T> bin(const string& fn,int n){vector<T>x(n);ifstream in(fn,ios::binary);in.read((char*)x.data(),x.size()*sizeof(T));if(!in||in.peek()!=EOF)throw runtime_error(fn);return x;}
template<class T> void save(const string& fn,const vector<T>&a){ofstream out(fn,ios::binary);out.write((char*)a.data(),a.size()*sizeof(T));if(!out)throw runtime_error(fn);}
struct UF {Vec v;explicit UF(int size):v(size,-1){}
 int root(int x){int y=x;while(v[y]>=0)y=v[y];while(x!=y){int q=v[x];v[x]=y;x=q;}return y;}
 bool join(int x,int y){x=root(x);y=root(y);if(x==y)return false;if(v[x]>v[y])swap(x,y);v[x]+=v[y];v[y]=x;return true;}
};
int main(int argc,char**argv){
 if(argc!=7)throw runtime_error("usage: projector geometry45.bin classes.bin physical.bin first.tsv second.tsv output-flags.bin");
 auto K=bin<uint32_t>(argv[2],V);
 auto physical=bin<uint8_t>(argv[3],V);
 ifstream in(argv[1],ios::binary);array<int16_t,N>D;
 in.read((char*)D.data(),2*N);if(!in)throw runtime_error("geometry");
 vector<Vec>X(F);vector<uint8_t> prior(V);
 for(int i=0;i<V;i++)if(i/N!=2){
  prior[K[i]]|=physical[i];if(prior[K[i]]==3)throw runtime_error("contradictory input");
  if(physical[i]==1)X[i/N].push_back(i%N);
 }
 for(int f=0;f<F;f++)if(f!=2&&(X[f].size()<4||X[f].size()>27))throw runtime_error("positive fragment size");
 vector<uint16_t> table(N*N);Vec neg(N),rep(N);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)table[N*x+y]=(x+y)%3+3*table[N*(x/3)+y/3];
 auto add=[&](int x,int y){return (int)table[N*x+y];};for(int d=0;d<N;d++){neg[d]=add(d,d);rep[d]=min(d,neg[d]);}
 auto sub=[&](int x,int y){return add(x,neg[y]);};
 array<Vec,2> hosts;
 for(int j=0;j<2;j++){
  hosts[j].push_back(0);ifstream chosen(argv[4+j]);int d,t;set<int> axes;
  while(chosen>>d>>t){
   if(d<=0||d>=N||rep[d]!=d||t<0||t>=N||!axes.insert(d).second)throw runtime_error("invalid host");
   if(D[d]>=0&&D[d]!=t)throw runtime_error("incompatible signed defects");
   D[d]=D[neg[d]]=t;hosts[j].push_back(d);hosts[j].push_back(neg[d]);
  }
  if(!chosen.eof()||axes.size()!=13)throw runtime_error("incomplete host");
  sort(hosts[j].begin(),hosts[j].end());
  for(int x:hosts[j])for(int y:hosts[j])if(!binary_search(hosts[j].begin(),hosts[j].end(),add(x,y)))throw runtime_error("host not vector");
 }
 UF global(V);long long merges=0;
 const bool trace=getenv("W102_TRACE")!=nullptr;
 struct Edge{int i,j,line,kind;array<int,6> data;int next[2];};
 vector<Edge> edges;Vec head(trace?V:0,-1);
 int line=-1,kind=-1;vector<int> context;bool literal=false;
 auto merge=[&](int i,int j){
  int a=K[i],b=K[j];
  if(!literal&&prior[a]&&prior[b]&&prior[a]!=prior[b]){
   literal=true;cout<<"literal "<<line<<" "<<kind<<" "<<i<<" "<<j<<" ";
   for(int h:context)cout<<h<<",";cout<<char(10);
  }
  if(global.join(a,b)){
   merges++;
   if(trace){
    Edge e{i,j,line,kind,{}, {head[a],head[b]}};
    copy(context.begin(),context.end(),e.data.begin());
    head[a]=head[b]=(int)edges.size();edges.push_back(e);
   }
  }
 };
 set<pair<int,int>> observed;int count=0;
 for(int d=1;d<N;d++)if(d==rep[d]&&D[d]>=0){int t=D[d];int a=t?min({d,rep[add(d,t)],rep[sub(d,t)]}):d;
 if(!observed.emplace(a,t).second)continue;count++;line=d;
 Vec L{0,d,sub(t,d)};auto on=[&](int x){return x==0||x==L[1]||x==L[2];};
 UF pencil(N);for(int x=0;x<N;x++)if(!on(x))for(int l:L){int s=D[sub(l,x)];if(s>=0){int z=sub(s,add(l,x));if(on(z))throw runtime_error("invalid join");pencil.join(x,z);}}
 vector<array<int,3>> owners;
 for(int f=0;f<F;f++){if(f==2)continue;set<int> shifts;for(int x:X[f])for(int l:L)shifts.insert(sub(l,x));
  for(int w:shifts){int pairs=0;Vec rest;for(int x:X[f]){int z=add(x,w);if(on(z))pairs++;else rest.push_back(z);}
   if(pairs<2)continue;if(rest.empty())throw runtime_error("empty fragment");for(int z:rest)pencil.join(z,rest[0]);owners.push_back({f,w,rest[0]});}}
 for(const auto& H:hosts)if(binary_search(H.begin(),H.end(),d)){int base=-1;for(int x:H)if(!on(x)){if(base==-1)base=x;else pencil.join(x,base);}}
 vector<Vec> blocks;while(true){map<int,Vec> parts;for(int x=0;x<N;x++)if(!on(x))parts[pencil.root(x)].push_back(x);
  blocks.clear();for(auto& [k,b]:parts){if(b.size()>24)throw runtime_error("pencil capacity");if(b.size()>1)blocks.push_back(b);}
  bool changed=false;for(auto& b:blocks)for(size_t i=1;i<b.size();i++)for(size_t j=0;j<i;j++){int x=b[i],y=b[j],s=D[sub(x,y)];if(s<0)continue;int z=sub(s,add(x,y));if(!on(z))changed=pencil.join(x,z)||changed;}if(!changed)break;}
 // Every outside point in a component has equal membership in a fragment
 // plane containing two points of the indicated line.
 for(auto [f,w,q]:owners){
  kind=1;context={f,w,q};
  for(auto& b:blocks){int i=N*f+sub(b[0],w);for(int z:b)merge(i,N*f+sub(z,w));}
 }
 map<int,vector<array<int,3>>> same;for(auto o:owners)same[pencil.root(o[2])].push_back(o);
 for(auto& [k,grp]:same){
  const auto [f,w,q]=grp[0];
  for(size_t j=1;j<grp.size();j++){
   auto [h,v,p]=grp[j];kind=2;context={f,w,q,h,v,p};
   for(int z=0;z<N;z++)merge(N*f+sub(z,w),N*h+sub(z,v));
  }
 }
 for(size_t i=1;i<owners.size();i++)for(size_t j=0;j<i;j++){
  auto [f,w,q]=owners[i];auto [h,v,p]=owners[j];
  if(pencil.root(q)!=pencil.root(p)){
   kind=3;context={f,w,q,h,v,p};merge(N*f+sub(p,w),N*h+sub(q,v));
  }
 }
 }
 vector<uint8_t> status(V);
 for(int i=0;i<V;i++)if(physical[i])status[global.root(K[i])]|=physical[i];
 int conflict=-1;for(int i=0;i<V;i++)if(status[i]==3){conflict=i;break;}
 if(conflict>=0){
  if(trace){
   Vec prev(V,-1);queue<int> todo;
   for(int i=0;i<V;i++)if(head[i]>=0&&prior[i]==1){prev[i]=-2;todo.push(i);}
   int end=-1;
   while(!todo.empty()&&end<0){
    int a=todo.front();todo.pop();
    for(int e=head[a];e>=0;){
     const auto& h=edges[e];int side=K[h.i]==a?0:1,b=K[side?h.i:h.j];
     if(prev[b]==-1){prev[b]=e;todo.push(b);if(prior[b]==2){end=b;break;}}
     e=h.next[side];
    }
   }
   if(end<0)throw runtime_error("missing positive-to-negative equality path");
   vector<int> path;int a=end;
   while(prev[a]>=0){int e=prev[a];path.push_back(e);const auto& h=edges[e];a=K[h.i]==a?K[h.j]:K[h.i];}
   reverse(path.begin(),path.end());cout<<"path "<<a<<" "<<end<<" "<<path.size()<<char(10);
   for(int e:path){const auto& h=edges[e];cout<<"edge "<<h.line<<" "<<h.kind<<" "<<h.i<<" "<<h.j;
    for(auto x:h.data)cout<<" "<<x;cout<<char(10);}
  }
  int positive=-1,exterior=-1;
  for(int i=0;i<V;i++)if(physical[i]&&global.root(K[i])==conflict){
   if(physical[i]==1&&positive<0)positive=i;
   if(physical[i]==2&&exterior<0)exterior=i;
  }
  cout<<"conflict "<<count<<" "<<merges<<" "<<positive<<" "<<exterior<<char(10);
  return 0;
 }
 int maximum=0,overfull=-1;long long pos=0,negCount=0;
 for(int f=0;f<F;f++)if(f!=2){
  int total=0;
  for(int x=0;x<N;x++){
   int i=f*N+x;physical[i]=status[global.root(K[i])];total+=physical[i]==1;negCount+=physical[i]==2;
  }
  pos+=total;maximum=max(maximum,total);if(total>27&&overfull<0)overfull=f;
 }
 save(argv[6],physical);
 cout<<"consistent "<<count<<" "<<merges<<" "<<pos<<" "<<negCount<<" "<<maximum<<" "<<overfull<<char(10);
}

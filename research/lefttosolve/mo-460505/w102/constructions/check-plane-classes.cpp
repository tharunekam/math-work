// Glue forced planes of translated, known noncollinear triples. The component
// coordinates record additive offsets and the translation stabilizer they imply.
#include "check-partial-hulls.cpp"
#include <array>
#include <iostream>
#include <unordered_map>
using namespace std;
namespace {
struct Node {int parent,off=0,mass=1;bool expanded=false,queued=false;int scanned=0;vector<short> pts,stab{0};};
struct DSU {
 vector<Node> v;unordered_map<int,int> ids;vector<int> pending;bool saturating=false,four=false;int fail=0;long long edges=0,checked=0;int witness[7]{};
 int get(int key){auto t=ids.find(key);if(t!=ids.end())return t->second;
  int id=v.size();ids[key]=id;Node x;x.parent=id;x.pts={0,(short)(key/n),(short)(key%n)};v.push_back(std::move(x));return id;}
 pair<int,int> root(int x){if(v[x].parent==x)return {x,0};auto [r,off]=root(v[x].parent);v[x].off=add[v[x].off][off];v[x].parent=r;return {r,v[x].off};}
 void enqueue(int R){if(saturating&&(!v[R].expanded||four)&&!v[R].queued){v[R].queued=true;pending.push_back(R);}}
 void insert_raw(int R,int x){auto& p=v[R].pts;if(find(p.begin(),p.end(),x)==p.end()){p.push_back(x);if(p.size()>27)fail=1;enqueue(R);}}
 void point(int R,int x){for(int s:v[R].stab){insert_raw(R,add[x][s]);if(fail)return;}}
 void stabilize(int R,int k){auto& st=v[R].stab;if(find(st.begin(),st.end(),k)!=st.end())return;
   int old=st.size();for(int i=0;i<old;++i){int a=st[i];st.push_back(add[a][k]);st.push_back(sub[a][k]);}if(st.size()>27){fail=2;return;}
   int count=v[R].pts.size();for(int i=0;i<count&&!fail;++i){int a=v[R].pts[i];insert_raw(R,add[a][k]);insert_raw(R,sub[a][k]);}}
 void link(int x,int y,int delta){++edges;auto [i,xi]=root(x);auto [j,yj]=root(y);
    int k=sub[add[delta][yj]][xi]; // P_i(root) = k + P_j(root)
    if(i==j){stabilize(i,k);return;}
    if(v[i].mass<v[j].mass){swap(i,j);k=neg[k];}
    v[j].parent=i;v[j].off=neg[k];v[i].mass+=v[j].mass;v[i].expanded|=v[j].expanded;
    for(int s:v[j].stab){stabilize(i,s);if(fail)return;}
    for(int p:v[j].pts){point(i,add[k][p]);if(fail)return;}
 }
};
pair<int,int> normal(int x,int y,int z){int key=n*n,anchor=0;
 int a[3]={x,y,z};for(int i=0;i<3;++i){int first=sub[a[(i+1)%3]][a[i]],second=sub[a[(i+2)%3]][a[i]];
    if(first>second)swap(first,second);int k=first*n+second;if(k<key){key=k;anchor=a[i];}}
 return {key,anchor};}
bool nonlinear(const short* D,int x,int y,int z){int pts[3]={x,y,z};for(int i=0;i<3;++i){int a=pts[i],b=pts[(i+1)%3],t=pts[(i+2)%3],d=D[sub[a][b]];if(d>=0)return sub[d][add[a][b]]!=t;}return false;}
}
#include "vector-host-availability.hpp"
int classes(const short*D,int*witness,long long*stats,bool saturate,bool fours=false,short* shorts=nullptr,bool hosts=false){
 init();DSU S;vector<int> avail;for(int a=1;a<n;++a)if(D[a]>=0)avail.push_back(a);
 array<int,n> marks{};array<int,28> X{};int stamp=0;unordered_map<int,bool> processed;
 for(size_t i=0;i<avail.size()&&!S.fail;++i)for(size_t j=i+1;j<avail.size()&&!S.fail;++j){
   int a=avail[i],b=avail[j];auto [key,offset]=normal(0,a,b);if(processed.count(key))continue;
   if(!nonlinear(D,0,a,b))continue; // zero plus a,b is genuinely a plane generator
   processed[key]=true;int u=S.get(key);++S.checked;++stamp;int sz=3;X[0]=0;X[1]=a;X[2]=b;marks[0]=marks[a]=marks[b]=stamp;
   for(int k=0;k<sz&&!S.fail;++k)for(int l=0;l<k&&!S.fail;++l){int x=X[k],y=X[l],d=D[sub[x][y]];if(d<0)continue;int z=sub[d][add[x][y]];
     if(marks[z]!=stamp){X[sz++]=z;marks[z]=stamp;if(sz>=28)S.fail=3;}}
   auto [r,dist]=S.root(u);for(int k=0;k<sz&&!S.fail;++k)S.point(r,sub[sub[X[k]][offset]][dist]);
   if(S.v[r].expanded && !S.fail)continue;
   for(int k=0;k<sz&&!S.fail;++k)for(int l=0;l<k&&!S.fail;++l)for(int m=0;m<l&&!S.fail;++m){
     int x=X[k],y=X[l],z=X[m];if(!nonlinear(D,x,y,z))continue;
     auto [vkey,anchor]=normal(x,y,z);int v=S.get(vkey);S.link(u,v,sub[anchor][offset]);
     if(!S.fail&&add[add[x][y]][z]==0) {auto [R,O]=S.root(v);S.stabilize(R,sub[y][x]);}
     if(S.fail){witness[2]=x;witness[3]=y;witness[4]=z;witness[5]=key;witness[6]=vkey;}
   }
   if(S.fail){witness[0]=a;witness[1]=b;}
   else if(sz==27)S.v[S.root(u).first].expanded=true;
 }
 if(saturate&&!S.fail){
  S.saturating=true;S.four=fours;
  unordered_map<long long,pair<int,int>> quads;
  for(int r=0;r<(int)S.v.size();++r)if(S.v[r].parent==r)S.enqueue(r);
  for(size_t idx=0;idx<S.pending.size()&&!S.fail;++idx){
   int r=S.pending[idx];S.v[r].queued=false;
   if(S.v[r].parent!=r||(S.v[r].expanded&&!fours))continue;
   const auto X=S.v[r].pts;int start=S.v[r].scanned;S.v[r].scanned=X.size();
   for(int k=start;k<(int)X.size()&&!S.fail;++k)for(int l=0;l<k&&!S.fail;++l){
    int x=X[k],y=X[l],d=D[sub[x][y]];
    if(!S.v[r].expanded&&d>=0){auto [R,off]=S.root(r);S.point(R,sub[sub[d][add[x][y]]][off]);}
    for(int m=0;m<l&&!S.fail;++m){
     int z=X[m];
     if(fours&&d<0&&D[sub[x][z]]<0&&D[sub[y][z]]<0){
      for(int p=0;p<m&&!S.fail;++p){
       int t=X[p];if(D[sub[x][t]]>=0||D[sub[y][t]]>=0||D[sub[z][t]]>=0)continue;
       const int B[4]={x,y,z,t};long long best=1LL*n*n*n;int anchor=0;
       for(int h=0;h<4;++h){int U[3]={sub[B[(h+1)%4]][B[h]],sub[B[(h+2)%4]][B[h]],sub[B[(h+3)%4]][B[h]]};sort(U,U+3);
        long long label=(1LL*U[0]*n+U[1])*n+U[2];if(label<best){best=label;anchor=B[h];}}
       auto [it,fresh]=quads.emplace(best,make_pair(r,anchor));
       if(!fresh){auto [other,ref]=it->second;S.link(r,other,sub[anchor][ref]);}
       if(S.fail){witness[0]=r;witness[1]=x;witness[2]=y;witness[3]=z;witness[4]=t;witness[5]=anchor;witness[6]=0;}
      }
     }
     if(S.v[r].expanded||!nonlinear(D,x,y,z))continue;
     auto [key,anchor]=normal(x,y,z);int v=S.get(key);S.link(r,v,anchor);
     if(!S.fail&&add[add[x][y]][z]==0){auto [R,off]=S.root(r);S.stabilize(R,sub[y][x]);}
     if(S.fail){witness[2]=x;witness[3]=y;witness[4]=z;witness[5]=key;witness[6]=r;}
    }
   }
  }
 }
 if(shorts&&!S.fail){
  array<int,n> in{},spanstamp{};int gen=0;
  for(int r=0;r<(int)S.v.size()&&!S.fail;++r)if(S.v[r].parent==r){
   auto &X=S.v[r].pts;if(X.size()<5)continue;++gen;
   for(int x:X)in[x]=gen;
   vector<int> lines;
   for(size_t i=1;i<X.size();++i)for(size_t j=0;j<i;++j){
    int x=X[i],y=X[j],z=neg[add[x][y]],d=sub[x][y];
    if(z>x&&z>y&&in[z]==gen&&D[d]!=0)lines.push_back(d);
   }
   if(lines.empty())continue;
   vector<int>B{0};spanstamp[0]=gen;
   for(int x:X)if(spanstamp[x]!=gen){int sz=B.size();
    for(int k=0;k<sz;++k)for(int z:{add[B[k]][x],sub[B[k]][x]}){B.push_back(z);spanstamp[z]=gen;}
    if(B.size()>27)break;
   }
   if(B.size()<=27)continue;
   for(int d:lines){if(D[d]>0){S.fail=4;witness[0]=r;witness[1]=d;break;}
    shorts[d]=shorts[neg[d]]=0;}
  }
 }
 if(hosts&&!S.fail){HostRequirements req;
  for(int r=0;r<(int)S.v.size();++r)if(S.v[r].parent==r)req.observe(D,S.v[r].pts);
  S.fail=req.check(D,witness);
 }
 stats[0]=S.v.size();stats[1]=S.edges;stats[2]=S.checked;return S.fail;
}
extern "C" int check_plane_classes(const short*D,int*w,long long*s){return classes(D,w,s,false);}
extern "C" int saturate_plane_classes(const short*D,int*w,long long*s){return classes(D,w,s,true);}
extern "C" int intersect_plane_classes(const short*D,int*w,long long*s){return classes(D,w,s,true,true);}
extern "C" int one_short_pass(const short*D,short*table,int*w,long long*s){copy(D,D+n,table);return classes(D,w,s,true,true,table);}
// Repeat class closure after every batch of certified native line directions.
int force_shorts(const short*D,int*w,long long*s,int* count,bool hosts){
 array<short,n> table;copy(D,D+n,table.begin());init();*count=0;
 array<bool,n> holes{};for(int d:table)if(d>0)holes[d]=holes[neg[d]]=true;
 for(;;){array<short,n> before=table;int r=classes(before.data(),w,s,true,true,table.data());if(r)return r;
  vector<int> sh;for(int d=1;d<n;++d)if(table[d]==0&&d<neg[d]){
   if(holes[d]){w[0]=d;return 5;}
   for(int e:sh)if(table[add[d][e]]==0||table[sub[d][e]]==0){w[0]=d;w[1]=e;return 6;}
   sh.push_back(d);if(before[d]<0)++*count;
  }
  if(table==before)return hosts?classes(table.data(),w,s,true,true,nullptr,true):0;
 }
}
extern "C" int force_plane_shorts(const short*D,int*w,long long*s,int*c){return force_shorts(D,w,s,c,false);}
extern "C" int possible_vector_hosts(const short*D,int*w,long long*s,int*c){return force_shorts(D,w,s,c,true);}
#ifdef CHECK_PLANE_CLASSES_MAIN
int main(){short D[n];fill(D,D+n,-1);int a,b;while(cin>>a>>b)D[a]=b;int w[7]{};long long st[3]{};int r=check_plane_classes(D,w,st);
 cout<<"status="<<r<<" nodes="<<st[0]<<" unions="<<st[1]<<" seeds="<<st[2]<<" witness";for(int a:w)cout<<' '<<a;cout<<'\n';}
#endif

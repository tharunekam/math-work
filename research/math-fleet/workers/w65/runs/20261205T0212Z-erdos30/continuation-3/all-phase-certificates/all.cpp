// Enumerate relative phases a; intersections of wrap intervals certify every b.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
struct Pair {uint16_t d,e;};
struct Cross {array<Pair,3> p{}; uint8_t n=0;};
struct Row {
 int r;array<int,8> y;array<int,16> vertex;
};
using Intervals=vector<pair<int,int>>; // half-open integer intervals in [0,V)
struct Model {
 int q,V;
 vector<int> D,E;
 vector<uint16_t> dFrom,eFrom;
 vector<Cross> cross;
 Model(int n,int poly):q(n),V(q*q-1),dFrom(V,UINT16_MAX),eFrom(V,UINT16_MAX),cross(V){
  vector<int> power(V);int x=1;
  for(int i=0;i<V;i++){power[i]=x;x<<=1;if(x&q*q)x^=poly;if(i+1<V)assert(x!=1);}
  assert(x==1);
  for(int i=0;i<V;i++)if((power[i]^power[(long long)q*i%V])==1)D.push_back(i);
  assert((int)D.size()==q);
  for(int d:D)E.push_back(5*d%V);
  sort(E.begin(),E.end());
  for(int i=0;i<q;i++)for(int j=0;j<q;j++){
   if(i!=j){
    int rd=(D[i]-D[j]+V)%V,re=(E[i]-E[j]+V)%V;
    assert(dFrom[rd]==UINT16_MAX&&eFrom[re]==UINT16_MAX);
    dFrom[rd]=j;eFrom[re]=j;
   }
   Cross& c=cross[(D[i]-E[j]+V)%V];
   assert(c.n<3);c.p[c.n++]={(uint16_t)i,(uint16_t)j};
  }
 }
 int mod(int x) const {return x<0?x+V:x>=V?x-V:x;}
 bool row(int a,int r,Row& z) const{
  int plus=mod(a+r),minus=mod(a-r);
  if(cross[plus].n!=3 || cross[minus].n!=3 || dFrom[r]==UINT16_MAX)return false;
  z.r=r;
  int count=0;
  auto add=[&](int y,int old,int next){
   z.y[count]=y;z.vertex[2*count]=old;z.vertex[2*count+1]=next;count++;
  };
  add(D[dFrom[r]],dFrom[r],dFrom[V-r]);
  add(mod(E[eFrom[r]]+a),q+eFrom[r],q+eFrom[V-r]);
  for(auto [d,e]:cross[plus].p)add(mod(E[e]+a),q+e,d);
  for(auto [d,e]:cross[minus].p)add(D[d],d,q+e);
  return true;
 }
 Intervals intersect(const Intervals& active,const Row& z) const{
  array<pair<int,int>,16> segments;int n=0;
  for(int y:z.y){
   int left=mod(V-y-z.r),end=left+z.r;
   segments[n++]={left,min(V,end)};
   if(end>V)segments[n++]={0,end-V};
  }
  sort(segments.begin(),segments.begin()+n);
  int m=0;
  for(int j=0;j<n;j++){
   auto [s,t]=segments[j];
   if(m==0||s>segments[m-1].second)segments[m++]={s,t};
   else segments[m-1].second=max(segments[m-1].second,t);
  }
  Intervals out;size_t i=0;int j=0;
  while(i<active.size()&&j<m){
   auto [s,t]=active[i];auto [u,v]=segments[j];
   if(max(s,u)<min(t,v))out.push_back({max(s,u),min(t,v)});
   if(t<=v)i++;
   if(v<=t)j++;
  }
  return out;
 }
 bool wraps(const Row& z,int b) const{
  for(int y:z.y)if(mod(y+b)>=V-z.r)return true;
  return false;
 }
 void check(const vector<Row>& rows) const {
  // Independent endpoint-event test: a nonempty simultaneous good region
  // either contains 0 or starts at a wrap-interval left endpoint.
  auto survive=[&](int b){for(const Row& z:rows)if(!wraps(z,b))return false;return true;};
  assert(!survive(0));
  for(const Row& z:rows)for(int y:z.y)assert(!survive(mod(V-y-z.r)));
 }
};
int main(int argc,char**argv){
 if(argc<4)return 2;
 int q=atoi(argv[1]),maxgroups=atoi(argv[2]),arg=atoi(argv[3]);
 int poly=q==32?0x409:q==128?0x402b:q==512?0x40027:q==2048?0x400003:0;
 assert(poly);
 Model m(q,poly);int L=arg>0?min(arg,m.V/2):m.V/16;
 vector<int> hist(maxgroups+1),fewest;int minseen=maxgroups,largest_r=0,max_group_size=0;
 uint64_t numGroups=0,cls=0,digest=1469598103934665603ULL;
 vector<int> used(2*q,-1);
 // A stamp tied to a is enough because used[] only records completed groups.
 for(int a=0;a<m.V;a++){
  int k=0;
  Intervals active{{0,m.V}};vector<Row> group;
  for(int r=1;r<=L&&k<maxgroups;r++){
   Row row;
   if(!m.row(a,r,row))continue;
   bool free=true;for(int id:row.vertex)if(used[id]==a){free=false;break;}
   if(!free)continue;
   Intervals next=m.intersect(active,row);
   if(next==active)continue;
   active.swap(next);group.push_back(row);
   if(!active.empty())continue;
   m.check(group);
   for(const Row& z:group)for(int id:z.vertex){used[id]=a;}
   for(const Row& z:group){digest^=(uint64_t)(a+1)*m.V+z.r;digest*=1099511628211ULL;}
   k++;numGroups++;cls+=group.size();max_group_size=max(max_group_size,(int)group.size());largest_r=max(largest_r,r);
   group.clear();active={{0,m.V}};
  }
  hist[k]++;
  if(k<minseen){minseen=k;fewest.clear();}
  if(k==minseen && fewest.size()<32)fewest.push_back(a);
 }
 cout<<"{\"q\":"<<q<<",\"period\":"<<m.V<<",\"r_limit\":"<<L<<",\"group_cap\":"<<maxgroups
     <<",\"certified_missing_minimum\":"<<minseen<<",\"histogram\":[";
 for(size_t i=0;i<hist.size();i++){if(i)cout<<",";cout<<hist[i];}
 cout<<"],\"first_minimum_examples\":[";
 for(size_t i=0;i<fewest.size();i++){if(i)cout<<",";cout<<fewest[i];}
 cout<<"],\"certified_groups\":"<<numGroups<<",\"certified_r_classes_in_groups\":"<<cls
     <<",\"largest_used_r\":"<<largest_r<<",\"max_group_size\":"<<max_group_size<<",\"fnv64\":\""<<hex<<digest<<"\"}"<<endl;
}

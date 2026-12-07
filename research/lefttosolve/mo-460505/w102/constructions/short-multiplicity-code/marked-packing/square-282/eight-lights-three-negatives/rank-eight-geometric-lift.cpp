#include "canonical-ten-geometry.hpp"
#include <sstream>
int pairing(int u,int v){int d=0;for(int i=0;i<8;i++){d+=(u%3)*(v%3);u/=3;v/=3;}return d%3;}
array<int,4> lineR(int a,int b){auto q=secant(a,b);array<int,4>L{a,b,q[0],q[1]};sort(L.begin(),L.end());return L;}
int main(){
 prepare();ifstream in("standard-ten.txt");int id,m,n,s,d;vector<Shape> cases;vector<int> masks;
 while(in>>id>>m>>n>>s>>d){Shape x;for(auto& b:x.blocks)for(auto& j:b)in>>j;for(int i=0;i<n;i++){int v;in>>v;x.coords.push_back(rep(v));}if(s==8){if(d!=1)throw runtime_error("discriminant");cases.push_back(x);masks.push_back(m);}}
 vector<array<bool,6561>> ok(cases.size());
 for(int i=0;i<(int)cases.size();i++){
  for(int a=1;a<6561;a++)if(a==rep(a)){auto x=cases[i];for(int& v:x.coords)v=rep(quotient(a,v));array<bool,N> ignored{};ok[i][a]=protected_points(x,ignored);}
 }
 vector<int> isot,unit;for(int x=1;x<6561;x++)if(x==rep(x)){auto v=pairing(x,x);if(v==0)isot.push_back(x);if(v==1)unit.push_back(x);}
 vector<int> counted(cases.size()),eligibleRad(cases.size());uint64_t lines=0,all=0;
 for(int a:isot)for(int b:isot)if(a<b&&!pairing(a,b)){
  auto R=lineR(a,b);if(R[0]!=a||R[1]!=b)continue;lines++;int vmask=0;
  for(int i=0;i<(int)cases.size();i++)if(all_of(R.begin(),R.end(),[&](int x){return ok[i][x];})){vmask|=1<<i;eligibleRad[i]++;}
  for(int u:unit){if(pairing(a,u)||pairing(b,u))continue;
   array<int,9> V;int k=0;for(int v:{0,a,opposite[a]})for(int w:{0,b,opposite[b]})V[k++]=rep(sum(u,sum(v,w)));
   if(u!=*min_element(V.begin(),V.end()))continue;++all;
   for(int i=0;i<(int)cases.size();i++)if(vmask>>i&1&&all_of(V.begin(),V.end(),[&](int x){return ok[i][x];}))counted[i]++;
  }
 }
 cout<<"isotropic-rays "<<isot.size()<<" unit-rays "<<unit.size()<<" isotropic-lines "<<lines<<" rank-one-squares "<<all<<endl;
 for(int i=0;i<(int)cases.size();i++)cout<<masks[i]<<" valid projections "<<count(ok[i].begin(),ok[i].end(),true)<<" valid radical lines "<<eligibleRad[i]<<" applicable kernels "<<counted[i]<<endl;
}

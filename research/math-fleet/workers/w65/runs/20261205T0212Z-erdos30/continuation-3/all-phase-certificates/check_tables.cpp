// Exhaust all unshifted geometric lookup tables against their definitions.
#include "model.hpp"
int main(){
 for(auto [q,p]:array<pair<int,int>,3>{{{128,0x402b},{512,0x40027},{2048,0x400003}}}){
  Model m(q,p);long long crossCount=0;
  for(int t=0;t<m.V;t++){
   bool internal=(t%(q+1)!=0);
   assert((m.dFrom[t]!=UINT16_MAX)==internal && (m.eFrom[t]!=UINT16_MAX)==internal);
   if(internal){
    int v=m.V-t;
    assert(m.mod(m.D[m.dFrom[v]]-m.D[m.dFrom[t]])==t);
    assert(m.mod(m.E[m.eFrom[v]]-m.E[m.eFrom[t]])==t);
   }
   const auto& c=m.cross[t];
   crossCount+=c.n;
   for(int i=0;i<c.n;i++){
    auto [d,e]=c.p[i];assert(m.mod(m.D[d]-m.E[e])==t);
    for(int j=0;j<i;j++)assert(d!=c.p[j].d&&e!=c.p[j].e);
   }
  }
  assert(crossCount==(long long)q*q);
  cout<<q<<" "<<m.V<<" "<<crossCount<<endl;
 }
}

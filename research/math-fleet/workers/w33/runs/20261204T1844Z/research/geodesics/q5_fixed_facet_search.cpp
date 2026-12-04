// Exact conditional Q5 search. Read (label, fixed Q4 facet mask,
// vertical site mask) cases on stdin. Enumerate every maximal square-free
// variable facet allowed by the mixed faces; reject non-saturated global
// graphs and certify positive-D candidates by exact directional/stellar
// lexicographic replacements. No solver or numerical tolerances.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;using U=uint32_t;
struct Case{string label;U fixed,sites;};
vector<pair<int,int>> edges4;array<array<int,4>,16> e4;
vector<U> faces4;array<U,16> siteinc{};array<U,32> endpoints_mask{};
array<array<int,16>,5> lift0;
array<array<int,8>,2> halves;
inline int pc(U x){return popcount(x);}
void init(){
 int id=0;for(int v=0;v<16;v++)for(int j=0;j<4;j++)if(!(v>>j&1)){
  int u=v^(1<<j);e4[v][j]=e4[u][j]=id;edges4.emplace_back(v,u);
  siteinc[v]|=1u<<id;siteinc[u]|=1u<<id;endpoints_mask[id]=(1u<<v)|(1u<<u);id++;
 }assert(id==32);
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int v=0;v<16;v++)if(!(v&((1<<i)|(1<<j)))){
  U f=0;for(int e:{e4[v][i],e4[v][j],e4[v^(1<<i)][j],e4[v^(1<<j)][i]})f|=1u<<e;faces4.push_back(f);
 }
 for(int i=0;i<5;i++)for(int v=0;v<16;v++)lift0[i][v]=(v&((1<<i)-1))|((v>>i)<<(i+1));
 int p[2]={0,0};for(int v=0;v<16;v++){int a=pc(v)%2;halves[a][p[a]++]=v;}
}
struct Probe{
 Case c;U allowed=~0u;vector<U> constraints;array<vector<U>,32> peredge;
 long long nodes=0,facets=0,above=0,pos=0,sat=0,dnormal=0,joint=0;
 bool stop_on_joint=false;vector<U> dir_masks,joint_masks;vector<array<U,3>> failed_directions;
 explicit Probe(Case k):c(k){
  for(int e=0;e<32;e++)if((c.fixed>>e&1u)&&((c.sites&endpoints_mask[e])==endpoints_mask[e]))allowed&=~(1u<<e);
  for(U f:faces4)if((f&allowed)==f){constraints.push_back(f);for(U s=f;s;s&=s-1)peredge[countr_zero(s)].push_back(f);}
 }
 bool private_witness(U removed){
  for(U s=removed;s;s&=s-1){int i=countr_zero(s);U bit=1u<<i;bool ok=false;
   for(U f:peredge[i])if((f&removed)==bit){ok=true;break;}
   if(!ok)return false;
  }return true;
 }
 bool dir_ok(const array<U,32>&H,const array<int,32>&deg,int i,U &improvement){
  array<int,16> w{};int current_n=0,current_w=0;array<unsigned,8> ban{};
  for(int x=0;x<16;x++){int v=lift0[i][x],u=v^(1<<i),has=(H[v]>>i)&1u;w[x]=deg[v]+deg[u]-2*has+1;current_n+=has;current_w+=has*w[x];}
  for(int a=0;a<8;a++){int v=lift0[i][halves[0][a]];for(int b=0;b<8;b++){
   int u=lift0[i][halves[1][b]];U diff=v^u;if(pc(diff)!=1)continue;int j=countr_zero(diff);
   if((H[v]>>j&1u)&&(H[v^(1<<i)]>>j&1u))ban[a]|=1u<<b;
  }}
  array<unsigned,256> forbid{};array<int,256> wa{},wb{};
  for(int s=1;s<256;s++){int a=countr_zero(unsigned(s)),r=s&(s-1);forbid[s]=forbid[r]|ban[a];wa[s]=wa[r]+w[halves[0][a]];wb[s]=wb[r]+w[halves[1][a]];}
  for(int s=0;s<256;s++){unsigned t=255u^forbid[s];int cnt=pc(s)+pc(t);if(cnt>current_n||(cnt==current_n&&wa[s]+wb[t]<current_w)){
   improvement=0;for(int j=0;j<8;j++){if(unsigned(s)>>j&1u)improvement|=1u<<halves[0][j];if(t>>j&1u)improvement|=1u<<halves[1][j];}return false;
  }}
  return true;
 }
 bool stars_ok(const array<U,32>&H,const array<int,32>&deg){
  for(int v=0;v<32;v++){
   U old=H[v];int d=deg[v],oldw=0;array<int,5>w{};array<U,5> bad{};
   for(int i=0;i<5;i++){w[i]=2*(deg[v^(1<<i)]-int(old>>i&1u))+1;if(old>>i&1u)oldw+=w[i];}
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)if((H[v^(1<<i)]>>j&1u)&&(H[v^(1<<j)]>>i&1u)){bad[i]|=1u<<j;bad[j]|=1u<<i;}
   for(U t=0;t<32;t++){int nd=pc(t);if(nd<d)continue;bool ok=true;int ww=0;
    for(U s=t;s;s&=s-1){int i=countr_zero(s);if(bad[i]&t){ok=false;break;}ww+=w[i];}
    if(ok&&(nd>d||(nd==d&&ww<oldw)))return false;
   }
  }return true;
 }
 void check(U variable){
  facets++;int m=pc(c.fixed)+pc(c.sites)+pc(variable);if(m<40)return;above++;
  array<int,32>deg{};int energy=0;
  for(int v=0;v<16;v++){int a=pc(c.fixed&siteinc[v])+int(c.sites>>v&1u),b=pc(variable&siteinc[v])+int(c.sites>>v&1u);deg[v]=a;deg[v+16]=b;energy+=a*a+b*b;}
  int twiceD=energy-10*m+160;assert(twiceD%2==0);if(twiceD<=0)return;pos++;
  array<U,32>H{};
  for(int v=0;v<16;v++){
   H[v]=H[v+16]=((c.sites>>v)&1u)<<4;
   for(int i=0;i<4;i++){H[v]|=((c.fixed>>e4[v][i])&1u)<<i;H[v+16]|=((variable>>e4[v][i])&1u)<<i;}
  }
  for(int v=0;v<32;v++)for(int i=0;i<5;i++)if(!(v>>i&1)&&!(H[v]>>i&1u)){
   bool b=false;for(int j=0;j<5;j++)if(j!=i&&(H[v]>>j&1u)&&(H[v^(1<<i)]>>j&1u)&&(H[v^(1<<j)]>>i&1u)){b=true;break;}
   if(!b)return;
  }sat++;
  for(int i=0;i<5;i++){U change=0;if(!dir_ok(H,deg,i,change)){failed_directions.push_back({variable,unsigned(i),change});return;}}
  dnormal++;if(dir_masks.size()<4)dir_masks.push_back(variable);
  if(!stars_ok(H,deg))return;
  joint++;if(joint_masks.size()<4)joint_masks.push_back(variable);
 }
 void rec(U removed,U keep){
  nodes++;U branch=0;int best=5;
  for(U f:constraints)if(!(f&removed)){U permitted=f&~keep;int size=pc(permitted);if(size==0)return;if(size<best){best=size;branch=permitted;}}
  if(best==5){check(allowed&~removed);return;}
  while(branch){U bit=branch&-branch;branch^=bit;U next=removed|bit;
   if(private_witness(next))rec(next,keep);
   if(stop_on_joint&&joint)return;
   keep|=bit;
  }
 }
 void report(){
  cout<<"{\"label\":\""<<c.label<<"\",\"fixed\":"<<c.fixed<<",\"sites\":"<<c.sites<<",\"allowed\":"<<allowed<<",\"initial_full_squares\":"<<constraints.size()<<",\"nodes\":"<<nodes<<",\"maximal_facets\":"<<facets<<",\"at_least_40_edges\":"<<above<<",\"positive_D\":"<<pos<<",\"positive_D_and_saturated\":"<<sat<<",\"positive_D_direction_normal\":"<<dnormal<<",\"positive_D_joint_normal\":"<<joint<<",\"example_direction_masks\":[";
  for(size_t i=0;i<dir_masks.size();i++){if(i)cout<<",";cout<<dir_masks[i];}cout<<"],\"example_joint_masks\":[";
  for(size_t i=0;i<joint_masks.size();i++){if(i)cout<<",";cout<<joint_masks[i];}cout<<"],\"improving_direction_certificates\":[";
  for(size_t i=0;i<failed_directions.size();i++){if(i)cout<<",";auto t=failed_directions[i];cout<<"["<<t[0]<<","<<t[1]<<","<<t[2]<<"]";}cout<<"]}"<<endl;
 }
};
int main(){init();Case c;while(cin>>c.label>>c.fixed>>c.sites){Probe p(c);p.rec(0,0);p.report();}}

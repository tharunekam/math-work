// Independent exhaustive Q4 replay. No facet decomposition, link graph,
// independent-set solver, or shared search code. Recurse over the 28
// unfixed edges, prune only full squares / unreachable edge threshold,
// test edge saturation, and explicitly rebuild every potentially
// improving full-direction or single-star replacement.
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using namespace std;
using Mask=uint32_t;
struct Face {Mask all, opposite1, opposite2; bool has0;};
vector<Face> faces;
array<pair<int,int>,32> endpoints;
array<array<int,4>,16> eid;
array<vector<Mask>,32> blockers;
array<array<Mask,256>,4> direction_options;
array<Mask,4> direction_full{};
array<array<Mask,16>,16> star_options;
array<Mask,16> star_full{};
vector<int> free_edges;
array<int,16> degree{};
long long leaves=0,saturated=0,target_candidates=0,dirD=0,dirQ=0,jointD=0,jointQ=0;
vector<unsigned long long> jointQmasks;
bool squarefree(Mask g){for(auto f:faces)if((g&f.all)==f.all)return false;return true;}
int energy(Mask g){int z=0;for(int v=0;v<16;v++){int d=popcount(g&star_full[v]);z+=d*d;}return z;}
bool blocked(Mask g,int e){for(Mask t:blockers[e])if((g&t)==t)return true;return false;}
bool better(Mask h,int m,int E){int k=popcount(h);if(k<m)return false;if(!squarefree(h))return false;return k>m||energy(h)<E;}
void inspect(Mask g,int m,int E){
 leaves++;
 for(int e=0;e<32;e++)if(!(g&(1u<<e))&&!blocked(g,e))return;
 saturated++;
 int D=0,Qi=0;
 for(auto f:faces){Mask h=g&f.all;int c=(h==0)-(h==f.opposite1||h==f.opposite2);D+=c;if(f.has0)Qi+=2*c;}
 assert(2*D==E-8*m+48);
 if(D<=0&&Qi<=0)return;
 target_candidates++;
 for(int i=0;i<4;i++){
  Mask outside=g&~direction_full[i];
  for(Mask choice:direction_options[i])if(better(outside|choice,m,E))return;
 }
 dirD+=D>0;dirQ+=Qi>0;
 for(int v=0;v<16;v++){
  Mask outside=g&~star_full[v];
  for(Mask choice:star_options[v])if(better(outside|choice,m,E))return;
 }
 jointD+=D>0;jointQ+=Qi>0;if(Qi>0)jointQmasks.push_back(g);
}
void rec(int at,Mask g,int m,int E){
 if(m+int(free_edges.size())-at<16)return;
 if(at==int(free_edges.size())){inspect(g,m,E);return;}
 int e=free_edges[at];
 rec(at+1,g,m,E);
 if(blocked(g,e))return;
 auto[a,b]=endpoints[e];
 int nE=E+2*degree[a]+2*degree[b]+2;
 degree[a]++;degree[b]++;
 rec(at+1,g|(1u<<e),m+1,nE);
 degree[a]--;degree[b]--;
}
int main(){
 int e=0;
 for(int v=0;v<16;v++)for(int i=0;i<4;i++)if(!(v>>i&1)){
  int u=v^(1<<i);eid[v][i]=eid[u][i]=e;endpoints[e]={v,u};
  star_full[v]|=1u<<e;star_full[u]|=1u<<e;direction_full[i]|=1u<<e;e++;
 }
 assert(e==32);
 Mask fixed=0;
 for(int v=0;v<16;v++)for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)if(!(v&((1<<i)|(1<<j)))){
  Mask a=1u<<eid[v][i],b=1u<<eid[v][j],c=1u<<eid[v^(1<<i)][j],d=1u<<eid[v^(1<<j)][i];
  Mask all=a|b|c|d;faces.push_back({all,a|d,b|c,i==0});
  if(v==0&&i==0&&j==1)fixed=all;
  for(Mask x:{a,b,c,d})blockers[countr_zero(x)].push_back(all^x);
 }
 assert(faces.size()==24&&popcount(fixed)==4);
 for(int k=0;k<32;k++)if(!(fixed&(1u<<k)))free_edges.push_back(k);
 for(int i=0;i<4;i++){
  vector<int> es;for(int k=0;k<32;k++)if(direction_full[i]&(1u<<k))es.push_back(k);
  for(int s=1;s<256;s++)direction_options[i][s]=direction_options[i][s&(s-1)]|(1u<<es[countr_zero(unsigned(s))]);
 }
 for(int v=0;v<16;v++)for(int s=1;s<16;s++)star_options[v][s]=star_options[v][s&(s-1)]|(1u<<eid[v][countr_zero(unsigned(s))]);
 rec(0,0,0,0);
 cout<<"{\n  \"dimension\":4,\n  \"normalized_free_edge_variables\":28,\n  \"density_threshold_edges\":16,\n  \"square_free_graphs_at_threshold\":"<<leaves<<",\n  \"edge_saturated_graphs_at_threshold\":"<<saturated<<",\n  \"saturated_positive_D_or_Q0\":"<<target_candidates<<",\n  \"positive_D_after_all_directions\":"<<dirD<<",\n  \"positive_Q0_after_all_directions\":"<<dirQ<<",\n  \"positive_D_after_joint_normalization\":"<<jointD<<",\n  \"positive_Q0_after_joint_normalization\":"<<jointQ<<",\n  \"joint_positive_Q0_masks\":[";
 for(size_t k=0;k<jointQmasks.size();k++){if(k)cout<<",";cout<<jointQmasks[k];}
 cout<<"]\n}\n";
}

// Exhaustive finite Q4 test with one normalized empty face. Each graph
// is decomposed into its two Q3 facets and a subset of eight vertical
// sites. A positive D or Q_0 needs an empty face; orient that face to
// directions 0,1 at the origin (and its positive axis to 0 for Q_0).
// Only the final normal-form tests prune candidates, using exact integers.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using U=uint32_t;
int id4[16][4], id3[8][3];
vector<pair<int,int>> edges3;
vector<U> faces4, faces3;
vector<array<int,4>> faceedges;
vector<array<int,2>> faceaxes;
vector<int> maxsets[4096];
int alphas[4096];
U maps[4][2][12], vert[4][8];
int sitebase[4][8];
array<int,8> deg3[4096];
int sumd3[4096][256], energy3[4096];
U expanded[2][4096], vertical[256];
inline int pc(U x){return popcount(x);}
bool free4(U m){for(U f:faces4) if((m&f)==f)return false;return true;}
int energy4(U m){int E=0;for(int v=0;v<16;v++){int d=0;for(int i=0;i<4;i++)d+=(m>>id4[v][i])&1u;E+=d*d;}return E;}
int insertbit(int x,int i){return (x&((1<<i)-1))|((x>>i)<<(i+1));}
void init(){
 int at=0;for(int v=0;v<16;v++)for(int i=0;i<4;i++)if(!(v>>i&1)){id4[v][i]=id4[v^(1<<i)][i]=at++;}assert(at==32);
 at=0;for(int v=0;v<8;v++)for(int i=0;i<3;i++)if(!(v>>i&1)){id3[v][i]=id3[v^(1<<i)][i]=at++;edges3.emplace_back(v,v^(1<<i));}assert(at==12);
 for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int v=0;v<16;v++)if(!(v&((1<<i)|(1<<j)))){
  array<int,4> z={id4[v][i],id4[v][j],id4[v^(1<<i)][j],id4[v^(1<<j)][i]};U f=0;for(int e:z)f|=1u<<e;
  faces4.push_back(f);faceedges.push_back(z);faceaxes.push_back({i,j});
 }
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(int v=0;v<8;v++)if(!(v&((1<<i)|(1<<j)))){
  U f=0;for(int e:{id3[v][i],id3[v][j],id3[v^(1<<i)][j],id3[v^(1<<j)][i]})f|=1u<<e;faces3.push_back(f);
 }
 for(int i=0;i<4;i++){
  for(int x=0;x<8;x++){sitebase[i][x]=insertbit(x,i);vert[i][x]=1u<<id4[sitebase[i][x]][i];}
  for(int side=0;side<2;side++)for(int e=0;e<12;e++){
   auto [a,b]=edges3[e];int v=insertbit(a,i)|(side<<i);int k=countr_zero(unsigned(a^b));if(k>=i)k++;
   maps[i][side][e]=1u<<id4[v][k];
  }
 }
 for(int f=0;f<4096;f++){
  int best=-1;
  for(int s=0;s<256;s++){
   bool legal=true;for(int e=0;e<12;e++)if(f>>e&1){auto[a,b]=edges3[e];if((s>>a&1)&&(s>>b&1)){legal=false;break;}}
   if(!legal)continue;
   int size=pc(s);if(size>best){best=size;maxsets[f].clear();}if(size==best)maxsets[f].push_back(s);
  }
  alphas[f]=best;
  for(int v=0;v<8;v++){int d=0;for(int i=0;i<3;i++)d+=(f>>id3[v][i])&1;deg3[f][v]=d;energy3[f]+=d*d;}
  for(int s=1;s<256;s++){int v=countr_zero(unsigned(s));sumd3[f][s]=sumd3[f][s&(s-1)]+deg3[f][v];}
  for(int side=0;side<2;side++)for(int e=0;e<12;e++)if(f>>e&1)expanded[side][f]|=maps[3][side][e];
 }
 for(int s=1;s<256;s++){int v=countr_zero(unsigned(s));vertical[s]=vertical[s&(s-1)]|vert[3][v];}
}
bool dirnormal(U mask,int i,int m,int E){
 int F[2]={0,0};for(int side=0;side<2;side++)for(int e=0;e<12;e++)if(mask&maps[i][side][e])F[side]|=1<<e;
 int L=F[0]&F[1],a=alphas[L];if(pc(F[0])+pc(F[1])+a!=m)return false;
 int mine=10000;for(int s:maxsets[L])mine=min(mine,energy3[F[0]]+energy3[F[1]]+2*(sumd3[F[0]][s]+sumd3[F[1]][s]+a));
 return mine==E;
}
bool starnormal(U mask,int m,int E){
 for(int v=0;v<16;v++){
  U old=0;for(int i=0;i<4;i++)old|=1u<<id4[v][i];U outside=mask&~old;
  for(int s=0;s<16;s++){
   int nm=pc(outside)+pc(s);if(nm<m)continue;U g=outside;for(int i=0;i<4;i++)if(s>>i&1)g|=1u<<id4[v][i];
   if(!free4(g))continue;
   if(nm>m||energy4(g)<E)return false;
  }
 }
 return true;
}
pair<int,int> defect(U m){int D=0,D0=0;for(int k=0;k<24;k++){
 auto z=faceedges[k];int a=m>>z[0]&1u,b=m>>z[1]&1u,c=m>>z[2]&1u,d=m>>z[3]&1u;
 int val=!(a||b||c||d);val-=((a&&d&&!b&&!c)||(b&&c&&!a&&!d));D+=val;if(faceaxes[k][0]==0)D0+=val;
 }return {D,2*D0};}
int main(){
 init();vector<int> Fs,Fs0;for(int f=0;f<4096;f++){
  bool good=true;for(U sq:faces3)if((unsigned(f)&sq)==sq)good=false;if(!good)continue;Fs.push_back(f);if(!(unsigned(f)&faces3[0]))Fs0.push_back(f);
 }assert(Fs.size()==2902&&Fs0.size()==240);
 long long pairs=0,halfPairs=0,verticalCandidates=0,positiveD=0,positiveQ=0,dirD=0,dirQ=0,jointD=0,jointQ=0;
 U firstD=0,firstQ=0;
 for(int a:Fs0)for(int b:Fs){
  pairs++;int L=a&b,k=alphas[L],m=pc(a)+pc(b)+k;if(m<16)continue;halfPairs++;
  int E=10000;for(int s:maxsets[L])E=min(E,energy3[a]+energy3[b]+2*(sumd3[a][s]+sumd3[b][s]+k));
  for(int s:maxsets[L]){
   int es=energy3[a]+energy3[b]+2*(sumd3[a][s]+sumd3[b][s]+k);if(es!=E)continue;verticalCandidates++;
   U g=expanded[0][a]|expanded[1][b]|vertical[s];assert(pc(g)==m);auto [D,Q]=defect(g);assert(2*D==E-8*m+48);
   if(D<=0&&Q<=0)continue;
   positiveD+=D>0;positiveQ+=Q>0;
   if(!dirnormal(g,0,m,E)||!dirnormal(g,1,m,E)||!dirnormal(g,2,m,E))continue;
   dirD+=D>0;dirQ+=Q>0;if(!starnormal(g,m,E))continue;
   jointD+=D>0;jointQ+=Q>0;if(D>0&&!firstD)firstD=g;if(Q>0&&!firstQ)firstQ=g;
  }
 }
 cout<<"{\n  \"dimension\":4,\n  \"density_threshold_edges\":16,\n  \"q3_facets\":"<<Fs.size()<<",\n  \"q3_facets_with_normalized_empty_face\":"<<Fs0.size()<<",\n  \"facet_pairs\":"<<pairs<<",\n  \"pairs_meeting_edge_threshold_at_vertical_maximum\":"<<halfPairs<<",\n  \"vertical_lex_optimal_completions_at_threshold\":"<<verticalCandidates<<",\n  \"positive_D_before_other_normalizations\":"<<positiveD<<",\n  \"positive_Q0_before_other_normalizations\":"<<positiveQ<<",\n  \"positive_D_after_all_directions\":"<<dirD<<",\n  \"positive_Q0_after_all_directions\":"<<dirQ<<",\n  \"positive_D_after_joint_normalization\":"<<jointD<<",\n  \"positive_Q0_after_joint_normalization\":"<<jointQ<<",\n  \"first_joint_positive_D_mask\":"<<firstD<<",\n  \"first_joint_positive_Q0_mask\":"<<firstQ<<"\n}\n";
}

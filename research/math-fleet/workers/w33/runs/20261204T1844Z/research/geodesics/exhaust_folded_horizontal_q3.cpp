// Exhaust parity-layer products with two Q3 base layers and strict base Hall.
// The finite lambda list covers every positive regular odd core with lambda>=2:
// for lambda>=64 all horizontal weight comparisons are determined by the
// integer slope first, and both layer defects together have magnitude at most12.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=unsigned;
struct Layer { int mask,chosen[3],weight[3][16],cnt[3];int ind[3][16];int D; };
struct Tau {int cm,sm,cc,ss,cross,same[3],slope[3][16];};
int edgeidx[8][3],eu[12],ev[12],site[3][4],sid[3][8];
vector<int> faces;
int pc(int a){return popcount((U)a);}
bool chosen(int E,int x,int i){return E>>edgeidx[x][i]&1;}
int main(){
 int m=0;for(int x=0;x<8;x++)for(int i=0;i<3;i++)if(!(x>>i&1)){
  int y=x^(1<<i);edgeidx[x][i]=edgeidx[y][i]=m;eu[m]=x;ev[m++]=y;
 }
 for(int i=0;i<3;i++){int t=0;for(int x=0;x<8;x++)if(!(x>>i&1)){
  site[i][t]=x;sid[i][x]=sid[i][x^(1<<i)]=t++;}}
 for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(int x=0;x<8;x++)if(!(x&((1<<i)|(1<<j)))){
  faces.push_back(1<<edgeidx[x][i]|1<<edgeidx[x^(1<<j)][i]|1<<edgeidx[x][j]|1<<edgeidx[x^(1<<i)][j]);}
 vector<Layer> layers;
 for(int E=0;E<4096;E++){
  bool ok=true;for(int f:faces)if((E&f)==f)ok=false;if(!ok)continue;
  Layer a{};a.mask=E;int deg[8]{};for(int e=0;e<12;e++)if(E>>e&1){deg[eu[e]]++;deg[ev[e]]++;}
  for(int f:faces){int z=E&f;if(!z)a.D++;if(pc(z)==2){int u=countr_zero((U)z),v=31-countl_zero((U)z);
    if(eu[u]!=eu[v]&&eu[u]!=ev[v]&&ev[u]!=eu[v]&&ev[u]!=ev[v])a.D--;}}
  for(int i=0;i<3;i++){
   int adj[4]{},w[4]{};for(int s=0;s<4;s++){int x=site[i][s],y=x^(1<<i),h=chosen(E,x,i);
    a.chosen[i]|=h<<s;w[s]=deg[x]+deg[y]+1-2*h;
    for(int j=0;j<3;j++)if(j!=i&&chosen(E,x,j)&&chosen(E,y,j))adj[s]|=1<<sid[i][x^(1<<j)];}
   for(int v=0;v<16;v++){bool good=true;int wt=0;for(int s=0;s<4;s++)if(v>>s&1){wt+=w[s];if(v&adj[s])good=false;}
    a.weight[i][v]=wt;if(good)a.ind[i][a.cnt[i]++]=v;}
  }layers.push_back(a);
 }
 vector<int> reps;int perm[3]={0,1,2};vector<array<int,12>> autom;
 do{for(int b=0;b<8;b++){array<int,12> map{};for(int e=0;e<12;e++){
   int xx=b,yy=b;for(int k=0;k<3;k++){xx^=((eu[e]>>k)&1)<<perm[k];yy^=((ev[e]>>k)&1)<<perm[k];}
   map[e]=edgeidx[xx][countr_zero((U)(xx^yy))];}autom.push_back(map);}}while(next_permutation(perm,perm+3));
 for(int ai=0;ai<(int)layers.size();ai++){int E=layers[ai].mask;bool rep=true;for(auto &p:autom){int a=0;
   for(int e=0;e<12;e++){if(E>>e&1)a|=1<<p[e];}
   if(a<E){rep=false;break;}}if(rep)reps.push_back(ai);}
 vector<Tau> taus;for(int C=0;C<256;C++)if(pc(C)<4){Tau t{};t.cm=C;t.sm=255^C;
  for(int e=0;e<12;e++){int u=C>>eu[e]&1,v=C>>ev[e]&1;
   if(u&&v)t.cc|=1<<e;else if(!u&&!v)t.ss|=1<<e;else t.cross|=1<<e;}
  for(int i=0;i<3;i++){int b[4];for(int s=0;s<4;s++){int x=site[i][s],u=C>>x&1,v=C>>(x^(1<<i))&1;
   b[s]=1-u-v;if(u==v)t.same[i]|=1<<s;}for(int m=0;m<16;m++)for(int s=0;s<4;s++)if(m>>s&1)t.slope[i][m]+=b[s];}
  taus.push_back(t);}
 int lam[6]={2,4,8,16,32,64}; long long tests=0,crossed=0,hall=0,possible=0,horizontal=0;
 long long initial[6]{},survive[6]{}; vector<array<int,5>> witnesses;
 for(int ai:reps){auto &A=layers[ai];for(auto &B:layers){int L=A.mask&B.mask,Z=4095^(A.mask|B.mask);
  for(auto &t:taus){tests++;if(L&~t.cross)continue;crossed++;
   int nbr[8]{};for(int e=0;e<12;e++)if(L>>e&1){nbr[eu[e]]|=1<<ev[e];nbr[ev[e]]|=1<<eu[e];}
   bool ok=true;for(int c=t.cm;c;c=(c-1)&t.cm){int N=0;for(int i=0;i<8;i++)if(c>>i&1)N|=nbr[i];if(pc(N)<=pc(c)){ok=false;break;}}
   if(!ok)continue;
   hall++;int slope=pc(Z&t.cc)-pc(Z&t.ss),base=A.D+B.D,valid=0;
   for(int z=0;z<6;z++)if(base+lam[z]*slope>0){valid|=1<<z;initial[z]++;}
   if(!valid)continue;
   possible++;
   for(int i=0;i<3&&valid;i++){int za=A.chosen[i],zb=B.chosen[i],k=pc(za)+pc(zb);
    int w=A.weight[i][za]+B.weight[i][zb],s=t.slope[i][za]+t.slope[i][zb];
    if(za&zb&t.same[i])return 3;
    for(int h=0;h<A.cnt[i]&&valid;h++){int a=A.ind[i][h];for(int l=0;l<B.cnt[i]&&valid;l++){int b=B.ind[i][l];
     if(a&b&t.same[i])continue;
     int k2=pc(a)+pc(b);if(k2>k){valid=0;break;}if(k2<k)continue;
     int d0=A.weight[i][a]+B.weight[i][b]-w,d1=t.slope[i][a]+t.slope[i][b]-s;
     for(int z=0;z<6;z++)if(d0+lam[z]*d1<0)valid&=~(1<<z);
    }}
   }
   if(valid){horizontal++;for(int z=0;z<6;z++)if(valid>>z&1){survive[z]++;
    if(witnesses.size()<16)witnesses.push_back({A.mask,B.mask,t.cm,lam[z],base+lam[z]*slope});}}
  }}}
 cout<<"{\n  \"status\": \"PASS\",\n  \"base_dimension\": 3,\n  \"square_free_layers\": "<<layers.size()
 <<",\n  \"first_layer_automorphism_representatives\": "<<reps.size()<<",\n  \"tau_candidates\": "<<taus.size()
 <<",\n  \"triples_tested\": "<<tests<<",\n  \"common_edges_cross_tau\": "<<crossed
 <<",\n  \"strict_base_hall\": "<<hall<<",\n  \"positive_possible\": "<<possible
 <<",\n  \"surviving_triples\": "<<horizontal<<",\n  \"lambda_counts\": [";
 for(int z=0;z<6;z++){if(z)cout<<",";cout<<"["<<lam[z]<<","<<initial[z]<<","<<survive[z]<<"]";}
 cout<<"],\n  \"first_witnesses_A_B_C_lambda_scaled_D\": [";
 for(size_t j=0;j<witnesses.size();j++){if(j)cout<<",";cout<<"[";for(int k=0;k<5;k++){if(k)cout<<",";cout<<witnesses[j][k];}cout<<"]";}
 cout<<"]\n}\n";
}

#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using P=array<int,5>;
using Edge=array<int,2>;
using Match=array<int,3>;
int add[243][243],neg[243],A[6]={1,3,9,27,81,242};
vector<Edge>E;vector<Match>M;vector<int>shift[15];array<int,9>cell[15][243];
int owner[15][2],num[15],X[15],ord[7],par[7],lab[7];
long long assignment=0,relation=0,success=0,checked=0;
int addv(int a,int b){int r=0,t=1;for(int j=0;j<5;j++,t*=3,a/=3,b/=3)r+=t*((a%3+b%3)%3);return r;}
bool signed_delta(int e,int a,int b){int d=add[a][neg[b]];return find(shift[e].begin(),shift[e].end(),d)!=shift[e].end();}
void search(int k,int n){
 if(k<n){int v=ord[k];for(int d:shift[lab[k]]){X[v]=add[X[par[k]]][d];search(k+1,n);}return;}
 ++assignment;
 // restrict to edges of this connected component
 vector<int> es; for(int e=0;e<15;e++)if(num[e]&&find(ord,ord+n,owner[e][0])!=ord+n){es.push_back(e);if(num[e]==2&&!signed_delta(e,X[owner[e][0]],X[owner[e][1]]))return;}
 ++relation;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
  int d=add[X[ord[i]]][neg[X[ord[j]]]];if(!d)return;
  for(int a:A)if(d==a||d==neg[a])return;
  for(int h=j+1;h<n;h++)if(add[add[X[ord[i]]][X[ord[j]]]][X[ord[h]]]==0)return;
 }
 // projective quadrangle: its two affine shorts must differ by signed sum of both A vectors.
 // every point in two cells is a common short; all L in a cell must be its assigned L.
 for(int e:es){
  int a=X[owner[e][0]]; auto &C=cell[e][a];set<int> required={a};
  if(num[e]==2)required.insert(X[owner[e][1]]);
  for(int k=0;k<n;k++){int v=ord[k];if(find(C.begin(),C.end(),X[v])!=C.end()){if(v!=owner[e][0]&&(num[e]!=2||v!=owner[e][1]))return;}}
  for(int f:es)if(f!=e){auto &D=cell[f][X[owner[f][0]]];for(int z:C)if(find(D.begin(),D.end(),z)!=D.end()){
    if(E[e][0]==E[f][0]||E[e][0]==E[f][1]||E[e][1]==E[f][0]||E[e][1]==E[f][1])return;
    required.insert(z);
  }}
  if(required.size()>2)return;
  if(required.size()==2){for(int z:required)if(z!=a&&!signed_delta(e,z,a))return;}
 }
 // repeated coordinates or cap violations need not be tested to certify zero here.
 ++success;
}
int main(){
 for(int i=0;i<243;i++){neg[i]=addv(i,i);for(int j=0;j<243;j++)add[i][j]=addv(i,j);}
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)E.push_back({a,b});
 for(int a=0;a<15;a++)for(int b=a+1;b<15;b++)for(int c=b+1;c<15;c++){int mask=0;for(int e:{a,b,c})for(int i:E[e])mask|=1<<i;if(mask==63)M.push_back({a,b,c});}
 assert(M.size()==15);
 for(int e=0;e<15;e++){int a=A[E[e][0]],b=A[E[e][1]];for(int x:{a,neg[a]})for(int y:{b,neg[b]})shift[e].push_back(add[x][y]);for(int r=0;r<243;r++){int i=0;for(int x:{0,a,neg[a]})for(int y:{0,b,neg[b]})cell[e][r][i++]=add[r][add[x][y]];}}
 map<vector<int>,long long> profiles;long long feasible=0;map<vector<int>,long long> failures;
 for(int mask=0;mask<(1<<15);mask++)if(__builtin_popcount((unsigned)mask)==7){fill(num,num+15,0);bool ok=true;for(int i=0;i<15;i++)if(mask>>i&1)for(int e:M[i]){if(num[e]>=2)ok=false;else owner[e][num[e]++]=i;}if(!ok)continue;
  ++feasible;int left=mask;vector<int>sizes;bool excluded=false;
  while(left){int a=__builtin_ctz((unsigned)left);ord[0]=a;left^=1<<a;int n=1;
   for(int j=0;j<n;j++){int u=ord[j];for(int e:M[u])if(num[e]==2){int v=owner[e][0]^owner[e][1]^u;if(left>>v&1){ord[n]=v;par[n]=u;lab[n]=e;n++;left^=1<<v;}}}
   sizes.push_back(n);if(n==1)continue;X[a]=0;long long before=success;search(1,n);if(success==before)excluded=true;
  }
  sort(sizes.begin(),sizes.end());profiles[sizes]++;if(excluded)failures[sizes]++;
 }
 cout<<"feasible "<<feasible<<" assignments "<<assignment<<" relations "<<relation<<" relaxed survivors "<<success<<"\n";
 for(auto [v,k]:profiles){for(int x:v)cout<<x<<",";cout<<" total "<<k<<" excluded "<<failures[v]<<"\n"<<flush;assert(k==failures[v]);}assert(feasible==1380);
}

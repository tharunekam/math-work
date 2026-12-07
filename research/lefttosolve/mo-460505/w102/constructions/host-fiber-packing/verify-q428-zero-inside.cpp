// Independent enumeration of all affine 2-flats and their four-point caps.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=729;
int A[N][N],ng[N],pr[N];
int main(int argc,char**argv){
 assert(argc==3);ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
 for(int i=0;i<N;i++){int q=i,h=1;while(h<N){ng[i]+=((3-q%3)%3)*h;q/=3;h*=3;}pr[i]=min(i,ng[i]);
 for(int j=0;j<N;j++){int a=i,b=j,h=1;while(h<N){A[i][j]+=((a%3+b%3)%3)*h;a/=3;b/=3;h*=3;}}}
 int n;in>>n;vector<int>E(n);bool ok[N]={},F[N]={},edge[N][N]={};for(int &r:E){in>>r;ok[r]=true;}
 in>>n;for(int i=0,r;i<n;i++){in>>r;F[r]=true;}
 vector<int>K(9);for(int &s:K)in>>s;
 in>>n;for(int i=0,r,t;i<n;i++){in>>r>>t;edge[r][t]=edge[t][r]=true;}
 vector<array<int,4>> res;int spaces=0,cosets=0;
 for(int a=1;a<N;a++)if(pr[a]==a)for(int b=a+1;b<N;b++)if(pr[b]==b){
  array<int,4> P{a,b,pr[A[a][b]],pr[A[a][ng[b]]]};sort(P.begin(),P.end());if(P[0]!=a||P[1]!=b)continue;
  spaces++;array<int,9>D{};int k=0;for(int u:{0,a,ng[a]})for(int v:{0,b,ng[b]})D[k++]=A[u][v];
  bool seen[N]={};for(int r=0;r<N;r++)if(!seen[r]){
   cosets++;array<int,9>C{};bool fail=false;vector<int>L;
   for(int i=0;i<9;i++){int x=A[r][D[i]];C[i]=x;seen[x]=true;if(F[x])fail=true;if(ok[x])L.push_back(x);}
   if(fail||L.size()<4)continue;sort(L.begin(),L.end());
   for(int i=0;i<(int)L.size();i++)for(int j=i+1;j<(int)L.size();j++)for(int k=j+1;k<(int)L.size();k++)for(int l=k+1;l<(int)L.size();l++){
    array<int,4>Q{L[i],L[j],L[k],L[l]};bool good=true;
    for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)if(!edge[Q[u]][Q[v]])good=false;
    // No three affine points sum to zero. This directly tests the cap,
    // without enumerating or using the equal-sum opposite pairs.
    for(int u=0;u<4;u++)for(int v=u+1;v<4;v++)for(int w=v+1;w<4;w++)if(A[A[Q[u]][Q[v]]][Q[w]]==0)good=false;
    if(!good)continue;
    for(int x:Q)for(int s:K)for(int z:C)if(z==A[x][s]||z==A[x][ng[s]])good=false;
    if(good)res.push_back(Q);
   }
  }
 }
 assert(spaces==11011&&cosets==891891);sort(res.begin(),res.end());assert(adjacent_find(res.begin(),res.end())==res.end());
 out<<'[';bool first=true;for(auto Q:res){if(!first)out<<',';first=false;out<<'['<<Q[0]<<','<<Q[1]<<','<<Q[2]<<','<<Q[3]<<']';}out<<']';assert(out);
 cout<<"spaces "<<spaces<<" cosets "<<cosets<<" quadruples "<<res.size()<<'\n';
}

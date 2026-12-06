#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <cassert>
#include <omp.h>
using namespace std;using I=int64_t;
struct Row {int parity,mask,loss;array<I,64>a,b;I N;};
struct Result{I N;array<I,19> min;int endpoint;};
int main(int argc,char**argv){int V[]={7,11,13,17,19,23,29,31};I ranks[256][2]={};ifstream f(argc>1?argv[1]:"new_caps.txt");int s;I r,t;while(f>>s>>r>>t){ranks[s][0]=r;ranks[s][1]=t;}assert(f.eof());
vector<Row> rows;int E[2]={117,69}; // even bits 0,2,4,5,6; odd bits 0,2,6
for(int par=0;par<2;par++)for(int mask=1;mask<256;mask++)if(__builtin_popcount((unsigned)mask)==6){vector<int> u,act;for(int j=0;j<8;j++)if(mask>>j&1){if(E[par]>>j&1)act.push_back(u.size());u.push_back(j);}for(int loss=0;loss<(1<<(int)act.size());loss++){Row z;z.parity=par;z.mask=mask;z.loss=loss;int A[6],B[6];for(int j=0;j<6;j++)A[j]=B[j]=V[u[j]];for(int j=0;j<(int)act.size();j++)(loss>>j&1?A:B)[act[j]]--;z.a[0]=z.b[0]=1;for(int k=1;k<64;k++){int j=__builtin_ctz((unsigned)k);z.a[k]=z.a[k^(1<<j)]*A[j];z.b[k]=z.b[k^(1<<j)]*B[j];}z.N=z.a[63]+z.b[63];rows.push_back(z);}}
assert(rows.size()==562);vector<Result> results(rows.size());
#pragma omp parallel for schedule(dynamic)
for(int z=0;z<(int)rows.size();z++){
 const Row& row=rows[z];const auto&A=row.a;const auto&B=row.b;const I N=row.N;I R[64]={},T[64]={};int u[6],j=0;for(int i=0;i<8;i++)if(row.mask>>i&1)u[j++]=i;vector<int>P,H;for(int m=1;m<64;m++){int k=__builtin_popcount((unsigned)m);if(k<2)continue;int global=0;for(int i=0;i<6;i++)if(m>>i&1)global|=1<<u[i];R[m]=ranks[global][0];T[m]=ranks[global][1];assert(R[m]+T[m]>0&&R[m]+T[m]<=min(A[m],B[m]));if(k==2)P.push_back(m);else H.push_back(m);}assert(P.size()==15&&H.size()==42);
 for(int w=1;w<64;w++)if(__builtin_popcount((unsigned)w)==4){I aa=0,bb=0;for(int m=1;m<64;m++)if((m&w)==m){aa+=(R[m]+T[m])*A[w^m];bb+=(R[m]+T[m])*B[w^m];}assert(aa<A[w]&&bb<B[w]);}
 Result out;out.N=N;out.min.fill(N);out.endpoint=-1;
 // Independent expansion with disjoint pair matchings, plus max-plus
 // cardinality convolution. No coordinate recurrence or sorted marginals.
 vector<pair<int,int>> dis;vector<array<int,3>> tri;
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)if(!(P[i]&P[j])){dis.emplace_back(P[i],P[j]);for(int k=j+1;k<15;k++)if(!(P[k]&(P[i]|P[j])))tri.push_back({P[i],P[j],P[k]});}
 assert(dis.size()==45&&tri.size()==15);
 for(int e=0;e<32768;e++){
  I ca[64]={},cb[64]={};for(int i=0;i<15;i++){int m=P[i];ca[m]=R[m]+((e>>i&1)?T[m]:0);cb[m]=R[m]+((e>>i&1)?0:T[m]);}
  I base=N;for(int p:P)base-=ca[p]*A[63^p]+cb[p]*B[63^p];
  for(auto [p,q]:dis)base+=ca[p]*ca[q]*A[63^p^q]+cb[p]*cb[q]*B[63^p^q];
  for(auto z:tri)base-=ca[z[0]]*ca[z[1]]*ca[z[2]]+cb[z[0]]*cb[z[1]]*cb[z[2]];
  I dp[19];fill(dp,dp+19,-(I(1)<<60));dp[0]=0;int used=0;
  auto gains=[&](int h){I p=A[63^h],q=B[63^h];for(int v:P)if(!(h&v)){p-=ca[v]*A[63^h^v];q-=cb[v]*B[63^h^v];}assert(p>0&&q>0);return array<I,2>{R[h]*(p+q)+T[h]*q,R[h]*(p+q)+T[h]*p};};
  for(int h:H){auto g=gains(h);if(__builtin_popcount((unsigned)h)!=3){I one=max(g[0],g[1]);for(int k=min(18,used+1);k>=1;k--)dp[k]=max(dp[k],dp[k-1]+one);used++;continue;}int v=63^h;if(h>v)continue;auto gg=gains(v);I one=max(max(g[0],g[1]),max(gg[0],gg[1])),two=0;for(int i=0;i<2;i++)for(int j=0;j<2;j++){I ha=R[h]+i*T[h],hb=R[h]+(1-i)*T[h],va=R[v]+j*T[v],vb=R[v]+(1-j)*T[v];two=max(two,g[i]+gg[j]-ha*va-hb*vb);}assert(two>=one&&two<=2*one);for(int k=min(18,used+2);k>=1;k--){dp[k]=max(dp[k],dp[k-1]+one);if(k>=2)dp[k]=max(dp[k],dp[k-2]+two);}used+=2;}
  assert(used==42);for(int k=0;k<=18;k++){I v=base-dp[k];if(v<out.min[k]){out.min[k]=v;if(k==16)out.endpoint=e;}}
 }
 results[z]=out;
}
for(int z=0;z<(int)rows.size();z++){auto&r=rows[z];auto&o=results[z];cout<<r.parity<<' '<<r.mask<<' '<<r.loss<<' '<<o.N;for(auto x:o.min)cout<<' '<<x;cout<<' '<<o.endpoint<<'\n';}
}

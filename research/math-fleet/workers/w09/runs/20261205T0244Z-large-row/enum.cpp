#include <bits/stdc++.h>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std; using boost::multiprecision::cpp_int; using U=uint64_t;
const U P=(1ULL<<61)-1;
U add(U a,U b){U c=a+b;return c>=P?c-P:c;} U neg(U a){return a?P-a:0;} U mul(U a,U b){return (__uint128_t)a*b%P;} U powm(U a,U b){U r=1;for(;b;b>>=1,a=mul(a,a))if(b&1)r=mul(r,a);return r;}
struct Edge{int t,h,d;U w;}; struct Half{U w;uint64_t mask;int lo,hi;};
int main(int argc,char**argv){int lim=argc>1?atoi(argv[1]):48,N,K;cin>>N>>K;vector<int>T(N),H(N),A(N),B(N);for(auto*p:{&T,&H,&A,&B})for(int&v:*p)cin>>v;map<int,vector<Edge>>g;U inv[256];for(int i=1;i<256;i++)inv[i]=powm(i,P-2);for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(T[i]!=H[j]&&A[i]!=B[j]){int d=H[j]-T[i];g[T[i]+H[j]].push_back({i,j,d,d>0?inv[d]:neg(inv[-d])});}long long counts[9][2]={};
for(auto&[s,E]:g){ // at most 100 arcs; use 128-bit mask? C90 has max <=72, use index array halves instead of mask for >64
 struct HH{U w;array<unsigned char,4> idx;};
 auto run=[&](int k,int maxspan){int a=k/2,b=k-a;vector<HH> L,R;array<unsigned char,4> ix{};auto gen=[&](auto&&self,vector<HH>&out,int depth,int size,int start,U w)->void{if(depth==size){out.push_back({w,ix});return;}if(depth>=4)abort();for(int i=start;i<(int)E.size();i++){if(abs(E[i].d)>maxspan)continue;bool ok=1;for(int j=0;j<depth;j++)if(abs(E[i].d)==abs(E[ix[j]].d)){ok=0;break;}if(!ok)continue;ix[depth]=i;self(self,out,depth+1,size,i+1,add(w,E[i].w));}};
 gen(gen,L,0,a,0,0);gen(gen,R,0,b,0,0);sort(R.begin(),R.end(),[](const HH&x,const HH&y){return x.w<y.w;});
 for(auto&l:L){auto it=lower_bound(R.begin(),R.end(),neg(l.w),[](const HH&x,U w){return x.w<w;});for(;it!=R.end()&&it->w==neg(l.w);++it){if(l.idx[a-1]>=it->idx[0])continue;int ids[8],d[8],parent[256];for(int i=0;i<a;i++)ids[i]=l.idx[i];for(int i=0;i<b;i++)ids[a+i]=it->idx[i];iota(parent,parent+K,0);auto find=[&](int x){while(parent[x]!=x)x=parent[x];return x;};bool ok=1;for(int i=0;i<k;i++){auto e=E[ids[i]];d[i]=e.d;for(int j=0;j<i;j++)if(abs(d[i])==abs(d[j]))ok=0;int x=find(A[e.t]),y=find(B[e.h]);if(x==y)ok=0;parent[x]=y;}if(!ok)continue;
 // exact neutral via common product, whose signed factors are <= 99
 cpp_int prod=1,sum=0;for(int i=0;i<k;i++)prod*=d[i];for(int i=0;i<k;i++)sum+=prod/d[i];if(sum!=0)continue;
 // reject reducible rows; any proper neutral subset has at least 3 edges and complement >=3.
 if(k>=6){for(int mask=1;mask<(1<<k)-1;mask++){int z=__builtin_popcount((unsigned)mask);if(z<3||z>k-3||!(mask&1))continue;U q=0;for(int i=0;i<k;i++)if(mask>>i&1)q=add(q,E[ids[i]].w);if(q==0){cpp_int exact=0;for(int i=0;i<k;i++)if(mask>>i&1)exact+=prod/d[i];if(exact==0){ok=0;break;}}}}if(!ok)continue;
 cout<<k;for(int i=0;i<k;i++)cout<<' '<<E[ids[i]].t<<' '<<E[ids[i]].h;cout<<'\n';counts[k][s&1]++;
 }} };
 for(int k=3;k<=8;k++){if((s&1)&&(k&1))continue;run(k,k<=6?255:lim);}}
for(int k=3;k<=8;k++)cerr<<k<<" even="<<counts[k][0]<<" odd="<<counts[k][1]<<"\n";
}

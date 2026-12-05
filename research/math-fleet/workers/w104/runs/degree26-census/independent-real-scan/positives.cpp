#include <bits/stdc++.h>
using namespace std;using U=uint32_t;using W=uint64_t;const U F=1u<<26,M=F-1,P=67108935;
U can(U d){U a=d;for(int i=1;i<26;i++)a=min(a,d=(d*2)%M);return a;}
U inv(U a){long long r=M,s=a,u=0,v=1;while(s){long long q=r/s;tie(r,s)=make_pair(s,r-q*s);tie(u,v)=make_pair(v,u-q*v);}assert(r==1);return (u%M+M)%M;}
int main(){vector<U>E(F),L(F,UINT_MAX);U x=1;for(U i=0;i<M;i++){assert(L[x]==UINT_MAX);E[i]=x;L[x]=i;x<<=1;if(x&F)x^=P;}assert(x==1);ifstream in("classical.tsv");vector<U>ds;while(in>>x)if(x<=can(inv(x)))ds.push_back(x);vector<uint8_t>C(F);for(U d:ds){fill(C.begin(),C.end(),0);U maxc=0;for(U x=0;x<F;x+=2){U y=(x?E[W(L[x])*d%M]:0)^E[W(L[x^1])*d%M];assert(y);U c=++C[y];assert(c<=2);maxc=max(maxc,c);}assert(maxc==2);U n0=0,n2=0,n4=0;for(U c:C){n0+=c==0;n2+=c==1;n4+=c==2;}assert(W(n2)*2+W(n4)*4==F);cout<<d<<'\t'<<can(inv(d))<<'\t'<<n0<<'\t'<<n2<<'\t'<<n4<<endl;}}

#include <bits/stdc++.h>
using namespace std;
// Same log-table and cubic-gcd arithmetic as W104's previous cubic sieve.
// The independent packet additionally verifies using polynomial-basis arithmetic.
struct Field{int n,Q,M,p;vector<int>E,L;Field(int n):n(n),Q(1<<n),M(Q-1),E(M),L(Q){for(p=Q|1;p<2*Q;p+=2){fill(L.begin(),L.end(),-1);int x=1,k=0;while(x&&L[x]<0){E[k]=x;L[x]=k++;x<<=1;if(x&Q)x^=p;}if(k==M&&x==1)break;}assert(p<2*Q);}int pw(int x,int d)const{return x?E[(int64_t)L[x]*d%M]:0;}int mul(int x,int y)const{return x&&y?E[(L[x]+L[y])%M]:0;}int div(int x,int y)const{return x?E[(L[x]-L[y]+M)%M]:0;}};
bool irred(const Field& f,int t,int c){
 int a=0,b=1,e=0,t2=f.mul(t,t),tc=f.mul(t,c);
 for(int i=0;i<f.n;i++){int E=f.mul(e,e), A=f.mul(a,a)^f.mul(E,tc),B=f.mul(E,t2^c),C=f.mul(b,b)^f.mul(E,t2^t);a=A;b=B;e=C;}
 int u[4]={c,t,t,1},v[4]={a,b^1,e,0},du=3,dv=2;while(dv>=0&&!v[dv])dv--;
 while(dv>=0){while(du>=dv){int z=f.div(u[du],v[dv]);for(int j=0;j<=dv;j++)u[du-dv+j]^=f.mul(z,v[j]);while(du>=0&&!u[du])du--;}for(int j=0;j<4;j++)swap(u[j],v[j]);swap(du,dv);}return du==0;
}
int main(){for(int m:{7,9,11,13,15,17,19}){Field f(m);long long eligible=0,witness=0,miss=0;for(int b=3;b<=63;b+=2)for(int a=1;a<b;a++){if(gcd(a,b)!=1||gcd(b,f.M)!=1||gcd(b-a,f.M)!=1||(a==5&&b==7))continue;eligible++;int k=0;
for(int j=0;j<b;j++){long long v=1LL*j*f.M-a;if(v>=0&&v%b==0){k=v/b;break;}}assert((1LL*k*b+a)%f.M==0&&gcd(k+1,f.M)==1);bool found=false;for(int w=2;w<f.Q;w++){int wa=f.pw(w,a),wb=f.pw(w,b);if(wa==1||wb==1)continue;int t=f.div(wa,wa^1),c=f.div(wb,wb^1);if(f.mul(t,t)==c)continue;if(irred(f,t,c)){cout<<m<<' '<<f.p<<' '<<a<<' '<<b<<' '<<k<<' '<<w<<' '<<t<<' '<<c<<'\n';witness++;found=true;break;}}if(!found){miss++;cerr<<"MISS "<<m<<' '<<a<<' '<<b<<' '<<k<<'\n';}}cerr<<m<<" eligible="<<eligible<<" witnesses="<<witness<<" misses="<<miss<<'\n';}}

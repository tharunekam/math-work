// Exhaustive order-12 triangle branch; second-order lifting obstruction in F81.
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <map>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=uint8_t; constexpr int N=12,C=8+2*N; using Row=array<U,C+1>;
int mod(int a,int p){return (a%p+p)%p;}
int a2(int a,int b,int p){return mod(a%p+b%p,p)+p*mod(a/p+b/p,p);}
int m2(int a,int b,int p){return mod(a%p*(b%p)-(a/p)*(b/p),p)+p*mod(a%p*(b/p)+(a/p)*(b%p),p);}
int addF(int a,int b,int p){int q=p*p;return a2(a%q,b%q,p)+q*a2(a/q,b/q,p);}
int mulF(int a,int b,int p){int q=p*p;return a2(m2(a%q,b%q,p),m2(1+p,m2(a/q,b/q,p),p),p)+q*a2(m2(a%q,b/q,p),m2(a/q,b%q,p),p);}
int negF(int a,int p){int r=0,m=1;for(int i=0;i<4;i++){r+=m*mod(-(a%p),p);a/=p;m*=p;}return r;}
int lift(int a){int r=0,m=1;for(int i=0;i<4;i++){r+=m*(a%3);a/=3;m*=9;}return r;}
int div3(int a){int r=0,m=1;for(int i=0;i<4;i++){int d=a%9;if(d%3)abort();r+=m*(d/3);a/=9;m*=3;}return r;}
U add[81][81],mul[81][81],neg[81],inv[81],dif[81][81],co[81],norm[81][81],rhs[81][81];
void init(){for(int a=0;a<81;a++)for(int b=0;b<81;b++){add[a][b]=addF(a,b,3);mul[a][b]=mulF(a,b,3);if(!add[a][b])neg[a]=b;if(mul[a][b]==1)inv[a]=b;}for(int a=1;a<81;a++)if(!inv[a])abort();for(int a=0;a<81;a++){co[a]=a%9+9*neg[a/9];int z=1;for(int i=0;i<9;i++)z=mul[z][a];if(z!=co[a])abort();}for(int a=0;a<81;a++)for(int b=0;b<81;b++){dif[a][b]=add[a][neg[b]];norm[a][b]=mul[dif[a][b]][co[dif[a][b]]];if((a!=b&&(norm[a][b]==0||norm[a][b]>8))||(a==b&&norm[a][b]))abort();int x=addF(lift(a),negF(lift(b),9),9),y=addF(lift(co[a]),negF(lift(co[b]),9),9);rhs[a][b]=div3(addF(lift(norm[a][b]),negF(mulF(x,y,9),9),9));}}
struct System{ Row bas[C]{};bool pivot[C]{};vector<int> trail; bool inconsistent=false;
void insert(Row r){for(int k=0;k<C;k++){if(!r[k])continue;if(!pivot[k]){auto s=inv[r[k]];for(int j=k;j<=C;j++)r[j]=mul[r[j]][s];bas[k]=r;pivot[k]=true;trail.push_back(k);return;}auto s=neg[r[k]];for(int j=k+1;j<=C;j++)r[j]=add[r[j]][mul[s][bas[k][j]]];}if(r[C])inconsistent=true;}
Row solve(){Row x{};for(int k=C-1;k>=0;k--)if(pivot[k]){x[k]=bas[k][C];for(int j=k+1;j<C;j++)x[k]=add[x[k]][neg[mul[bas[k][j]][x[j]]]];}return x;}
};
System H;int pts[N];unsigned colors=1;uint64_t nodes[N+1]{},rejects=0,leaves=0,secondreject=0,secondpass=0,nonrigid=0;map<int,int> nullities;
Row edge(int i,int j){int p=pts[i],q=pts[j];Row r{};int c=norm[p][q]-1;r[c]=2;auto x=dif[p][q],y=co[x];r[8+2*i]=y;r[9+2*i]=x;r[8+2*j]=neg[y];r[9+2*j]=neg[x];return r;}
void extend(int n,int p){pts[n]=p;for(int j=0;j<n;j++){colors|=1u<<(norm[p][pts[j]]-1);H.insert(edge(n,j));}}
void fix(System& s,int k,int val){Row r{};r[k]=1;r[C]=val;s.insert(r);}
void analyze(){int active=2*N+__builtin_popcount(colors),nullity=active-H.trail.size();nullities[nullity]++;System J=H;fix(J,12,2);if(J.inconsistent){
// Kernel vanishes at x_2, so minimal correction m<e/2. A lifted left-null relation kills
// all linear terms to valuation >=e+m, leaving quadratic term at 2m.
System L=H;int free=-1;for(int k=0;k<C;k++)if(!H.pivot[k]&&(k>=8||(colors&(1u<<k)))){if(free!=-1)abort();free=k;}if(free<0)abort();fix(L,free,1);if(L.inconsistent||L.trail.size()!=size_t(active))abort();Row h=L.solve();if(h[12]||h[13])abort();System Q;for(int k:{0,8,9,10,11})fix(Q,k,0);for(int i=0;i<N;i++)for(int j=0;j<i;j++){Row r=edge(i,j);int dx=add[h[8+2*i]][neg[h[8+2*j]]],dy=add[h[9+2*i]][neg[h[9+2*j]]];r[C]=mul[dx][dy];Q.insert(r);}if(Q.inconsistent)secondreject++;else secondpass++;cout<<(Q.inconsistent?"EARLY_QUADRATIC_IMPOSSIBLE":"EARLY_QUADRATIC_SURVIVOR");for(int p:pts)cout<<" "<<p;cout<<"\n";return;}if(J.trail.size()!=size_t(active)){nonrigid++;return;}Row h=J.solve();if(h[12]!=2||h[13]!=1)abort(); // s=sqrt(-3), x=(1+s)/2, y=(1-s)/2
// F(base+s*h)/3 = F(base)/3 - quadratic(h) mod maximal ideal.
System K;for(int k:{0,8,9,10,11})fix(K,k,0);fix(K,12,1);fix(K,13,1); // (1/2-2)/3=-1/2=1 mod 3
for(int i=0;i<N;i++)for(int j=0;j<i;j++){Row r=edge(i,j);int dx=add[h[8+2*i]][neg[h[8+2*j]]],dy=add[h[9+2*i]][neg[h[9+2*j]]];r[C]=add[rhs[pts[i]][pts[j]]][mul[dx][dy]];K.insert(r);}if(K.inconsistent)secondreject++;else secondpass++;cout<<(K.inconsistent?"SECOND_ORDER_IMPOSSIBLE":"SECOND_ORDER_SURVIVOR");for(int p:pts)cout<<" "<<p;cout<<"\n";
}
void dfs(int n,int hi){nodes[n]++;if(n==N){leaves++;analyze();return;}for(int p=hi;p>=3+N-n-1;p--){int old=H.trail.size();unsigned saved=colors;extend(n,p);if(H.trail.size()==size_t(2*(n+1)+__builtin_popcount(colors)))++rejects;else dfs(n+1,p-1);colors=saved;while(H.trail.size()>size_t(old)){H.pivot[H.trail.back()]=false;H.trail.pop_back();}}}
int main(){init();for(int k:{0,8,9,10,11})fix(H,k,0);pts[0]=0;pts[1]=1;extend(2,2);dfs(3,80);cout<<"rejects "<<rejects<<" leaves "<<leaves<<" secondreject "<<secondreject<<" secondpass "<<secondpass<<" nonrigid "<<nonrigid<<"\nnullities";for(auto [k,v]:nullities)cout<<" "<<k<<":"<<v;cout<<"\nnodes";for(int n=3;n<=N;n++)cout<<" "<<nodes[n];cout<<"\n";}

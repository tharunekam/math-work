// F81 tower and its unramified lift modulo 9, using i^2=-1, j^2=1+i.
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=uint8_t; constexpr int N=13,C=8+2*N;using Row=array<U,C+1>;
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
Row bas[C];bool pivot[C];vector<int> trail;int pts[N];unsigned colors=1;bool inconsistent=false;uint64_t nodes[N+1]{},rejects=0,caprejects=0,leaves=0;
void insert(Row r){for(int k=0;k<C;k++){if(!r[k])continue;if(!pivot[k]){auto s=inv[r[k]];for(int j=k;j<=C;j++)r[j]=mul[r[j]][s];bas[k]=r;pivot[k]=true;trail.push_back(k);return;}auto s=neg[r[k]];for(int j=k+1;j<=C;j++)r[j]=add[r[j]][mul[s][bas[k][j]]];}if(r[C])inconsistent=true;}
void extend(int n,int p){for(int j=0;j<n;j++){int q=pts[j];Row r{};int c=norm[p][q]-1;colors|=1u<<c;r[c]=2;auto x=dif[p][q],y=co[x];r[8+2*n]=y;r[9+2*n]=x;r[8+2*j]=neg[y];r[9+2*j]=neg[x];r[C]=rhs[p][q];insert(r);}}
void dfs(int n,int hi){nodes[n]++;if(n==N){++leaves;if(leaves<=10){cout<<"SURVIVOR";for(int p:pts)cout<<" "<<p;cout<<"\n";}return;}for(int p=hi;p>=2+N-n-1;p--){bool cap=true;for(int j=0;j<n&&cap;j++)for(int k=0;k<j;k++)if(!add[add[pts[j]][pts[k]]][p]){cap=false;break;}if(!cap){++caprejects;continue;}int old=trail.size();unsigned saved=colors;bool was=inconsistent;extend(n,p);if(inconsistent&&trail.size()==size_t(2*(n+1)+__builtin_popcount(colors)))++rejects;else{pts[n]=p;dfs(n+1,p-1);}colors=saved;inconsistent=was;while(trail.size()>size_t(old)){pivot[trail.back()]=false;trail.pop_back();}}}
int main(){init();for(int k:{0,8,9,10,11}){Row r{};r[k]=1;insert(r);}pts[0]=0;pts[1]=1;dfs(2,80);cout<<"rejects "<<rejects<<" caprejects "<<caprejects<<" leaves "<<leaves<<" nodes";for(int n=2;n<=N;n++)cout<<" "<<nodes[n];cout<<"\n";}

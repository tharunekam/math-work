#include <array>
#include <vector>
#include <iostream>
#include <map>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=uint8_t; constexpr int N=ORDER,C=8+2*N; using Row=array<U,C+1>;
int mod(int a,int p){return (a%p+p)%p;}
array<int,4> digits(int a,int p){array<int,4>d{};for(int&i:d){i=a%p;a/=p;}return d;}
int enc(array<int,4>a,int p){int n=0;for(int i=3;i>=0;i--)n=n*p+mod(a[i],p);return n;}
int af(int a,int b,int p){auto x=digits(a,p),y=digits(b,p);for(int i=0;i<4;i++)x[i]+=y[i];return enc(x,p);}
int nf(int a,int p){auto x=digits(a,p);for(int&i:x)i=-i;return enc(x,p);}
int mf(int a,int b,int p){auto x=digits(a,p),y=digits(b,p);array<int,4> z{};for(int k=0;k<4;k++)for(int l=0;l<4;l++){int i=k%2+l%2,j=k/2+l/2,v=x[k]*y[l];auto accum=[&](int t){z[t%2+2*(j%2)]+=v*((t/2)%2?-1:1);};accum(i);if(j==2)accum(i+1);}return enc(z,p);}
U add[81][81],mul[81][81],neg[81],inv[81],dif[81][81],co[81],norm[81][81],rhs[81][81];
void init(){for(int a=0;a<81;a++)for(int b=0;b<81;b++){add[a][b]=af(a,b,3);mul[a][b]=mf(a,b,3);if(!add[a][b])neg[a]=b;if(mul[a][b]==1)inv[a]=b;}for(int a=1;a<81;a++)if(!inv[a])abort();for(int a=0;a<81;a++){int z=1;for(int i=0;i<9;i++)z=mul[z][a];co[a]=z;}for(int a=0;a<81;a++)for(int b=0;b<81;b++){dif[a][b]=add[a][neg[b]];norm[a][b]=mul[dif[a][b]][co[dif[a][b]]];if((a!=b&&(norm[a][b]==0||norm[a][b]>8))||(a==b&&norm[a][b]))abort();int x=af(enc(digits(a,3),9),nf(enc(digits(b,3),9),9),9),y=af(enc(digits(co[a],3),9),nf(enc(digits(co[b],3),9),9),9);auto d=digits(af(enc(digits(norm[a][b],3),9),nf(mf(x,y,9),9),9),9);for(int&i:d){if(i%3)abort();i/=3;}rhs[a][b]=enc(d,3);}}
struct System{ Row bas[C]{};bool pivot[C]{};vector<int> trail; bool inconsistent=false;
void insert(Row r){for(int k=C-1;k>=0;k--){if(!r[k])continue;if(!pivot[k]){auto s=inv[r[k]];for(int j=0;j<=k;j++)r[j]=mul[r[j]][s];r[C]=mul[r[C]][s];bas[k]=r;pivot[k]=true;trail.push_back(k);return;}auto s=neg[r[k]];for(int j=0;j<k;j++)r[j]=add[r[j]][mul[s][bas[k][j]]];r[C]=add[r[C]][mul[s][bas[k][C]]];}if(r[C])inconsistent=true;}
Row solve(){Row x{};for(int k=0;k<C;k++)if(pivot[k]){x[k]=bas[k][C];for(int j=0;j<k;j++)x[k]=add[x[k]][neg[mul[bas[k][j]][x[j]]]];}return x;}
};
System H;int pts[N];unsigned colors=1;uint64_t nodes[N+1]{},rejects=0,leaves=0,early=0,second=0,earlypass=0,secondpass=0,nonrigid=0;map<int,int> nullities;
Row edge(int i,int j){int p=pts[i],q=pts[j];Row r{};int c=norm[p][q]-1;r[c]=2;auto x=dif[p][q],y=co[x];r[8+2*i]=y;r[9+2*i]=x;r[8+2*j]=neg[y];r[9+2*j]=neg[x];return r;}
void extend(int n,int p){pts[n]=p;for(int j=0;j<n;j++){colors|=1u<<(norm[p][pts[j]]-1);H.insert(edge(n,j));}}
void fix(System& s,int k,int val){Row r{};r[k]=1;r[C]=val;s.insert(r);}
void analyze(){int active=2*N+__builtin_popcount(colors),nullity=active-H.trail.size();nullities[nullity]++;if(nullity!=1){nonrigid++;return;}System J=H;fix(J,12,2);bool isearly=J.inconsistent;Row h{};if(isearly){System L=H;int free=-1;for(int k=0;k<C;k++)if(!H.pivot[k]&&(k>=8||(colors&(1u<<k)))){if(free!=-1)abort();free=k;}if(free<0)abort();fix(L,free,1);if(L.inconsistent||L.trail.size()!=size_t(active))abort();h=L.solve();if(h[12]||h[13])abort();}else{if(J.trail.size()!=size_t(active))abort();h=J.solve();if(h[12]!=2||h[13]!=1)abort();}
System K;for(int k:{0,8,9,10,11})fix(K,k,0);if(!isearly){fix(K,12,1);fix(K,13,1);}for(int i=0;i<N;i++)for(int j=0;j<i;j++){Row r=edge(i,j);int q=mul[dif[h[8+2*i]][h[8+2*j]]][dif[h[9+2*i]][h[9+2*j]]];r[C]=isearly?q:add[rhs[pts[i]][pts[j]]][q];K.insert(r);}if(isearly){if(K.inconsistent)early++;else earlypass++;}else{if(K.inconsistent)second++;else secondpass++;}if(!K.inconsistent){cout<<(isearly?"EARLY_SURVIVOR":"SECOND_SURVIVOR");for(int p:pts)cout<<" "<<p;cout<<"\n";}}
void dfs(int n,int lo){nodes[n]++;if(n==N){leaves++;analyze();return;}for(int p=lo;p<=81-(N-n);p++){int old=H.trail.size();unsigned saved=colors;extend(n,p);if(H.trail.size()==size_t(2*(n+1)+__builtin_popcount(colors)))++rejects;else dfs(n+1,p+1);colors=saved;while(H.trail.size()>size_t(old)){H.pivot[H.trail.back()]=false;H.trail.pop_back();}}}
int main(){init();for(int k:{0,8,9,10,11})fix(H,k,0);pts[0]=0;pts[1]=1;extend(2,2);dfs(3,3);cout<<"order "<<N<<" rejects "<<rejects<<" leaves "<<leaves<<" early "<<early<<" second "<<second<<" earlypass "<<earlypass<<" secondpass "<<secondpass<<" nonrigid "<<nonrigid<<"\nnullities";for(auto [k,v]:nullities)cout<<" "<<k<<":"<<v;cout<<"\nnodes";for(int n=3;n<=N;n++)cout<<" "<<nodes[n];cout<<"\n";}

#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <algorithm>
using namespace std;
using U=uint8_t; using Row=array<U,43>;
U addt[81][81],mult[81][81],neg[81],inv[81],conj[81],color[81][81],dx[81][81],dy[81][81],rhs[81][81];
int dig(int a,int k){while(k--)a/=3;return a%3;}
int enc(const int *a){int n=0;for(int k=3;k>=0;k--)n=3*n+(a[k]%3+3)%3;return n;}
void prod(const int*a,const int*b,int*c){int t[7]={};for(int i=0;i<4;i++)for(int j=0;j<4;j++)t[i+j]+=a[i]*b[j];for(int k=6;k>=4;k--){t[k-4]+=t[k];t[k-3]-=t[k];}for(int k=0;k<4;k++)c[k]=t[k];}
void init(){for(int a=0;a<81;a++)for(int b=0;b<81;b++){int x[4],y[4],z[4];for(int k=0;k<4;k++){x[k]=dig(a,k);y[k]=dig(b,k);z[k]=x[k]+y[k];}addt[a][b]=enc(z);prod(x,y,z);mult[a][b]=enc(z);if(!addt[a][b])neg[a]=b;if(mult[a][b]==1)inv[a]=b;}for(int a=1;a<81;a++)if(!inv[a])abort();for(int a=0;a<81;a++){int b=1;for(int k=0;k<9;k++)b=mult[b][a];conj[a]=b;}for(int a=0;a<81;a++)for(int b=0;b<81;b++){dx[a][b]=addt[a][neg[b]];dy[a][b]=addt[conj[a]][neg[conj[b]]];color[a][b]=mult[dx[a][b]][dy[a][b]];int x[4],y[4],z[4];for(int k=0;k<4;k++){x[k]=dig(a,k)-dig(b,k);y[k]=dig(conj[a],k)-dig(conj[b],k);}prod(x,y,z);for(int k=0;k<4;k++){int d=dig(color[a][b],k)-z[k];if(d%3)abort();z[k]=d/3;}rhs[a][b]=enc(z);}}
const int pal[8]={1,2,42,43,44,75,76,77}; int idx[81];
Row basis[42]; bool used[42];vector<int> trail; int pts[17]; uint64_t nodes[18]={},bad=0,leaves=0;int maxn=2;
bool insert(Row r,int hi){for(int k=hi;k>=0;k--){if(!r[k])continue;if(!used[k]){U s=inv[r[k]];for(int j=0;j<=k;j++)r[j]=mult[s][r[j]];r[42]=mult[s][r[42]];basis[k]=r;used[k]=1;trail.push_back(k);return true;}U s=neg[r[k]];for(int j=0;j<k;j++)r[j]=addt[r[j]][mult[s][basis[k][j]]];r[42]=addt[r[42]][mult[s][basis[k][42]]];}return r[42]==0;}
bool inconsistent=false; unsigned mask=1;
void extend(int n,int p){for(int j=0;j<n;j++){int q=pts[j];Row r{};int c=idx[color[p][q]];if(c<0)abort();mask|=1u<<c;r[c]=2;r[8+2*n]=dy[p][q];r[9+2*n]=dx[p][q];r[8+2*j]=neg[dy[p][q]];r[9+2*j]=neg[dx[p][q]];r[42]=rhs[p][q];if(!insert(r,9+2*n))inconsistent=true;}}
void dfs(int n,vector<int> cand){nodes[n]++;maxn=max(maxn,n);if(n==17){leaves++;cout<<"SURVIVOR";for(int p:pts)cout<<" "<<p;cout<<endl;return;}while(cand.size()>=size_t(17-n)){int p=cand.front();cand.erase(cand.begin());int mark=trail.size();bool old=inconsistent;unsigned oldmask=mask;extend(n,p);if(!(inconsistent && trail.size()==size_t(2*(n+1)+__builtin_popcount(mask)))){pts[n]=p;vector<int> next;for(int q:cand){bool ok=true;for(int j=0;j<n;j++)if(addt[addt[p][q]][pts[j]]==0){ok=false;break;}if(ok)next.push_back(q);}dfs(n+1,next);}else bad++;inconsistent=old;mask=oldmask;while(trail.size()>size_t(mark)){used[trail.back()]=false;trail.pop_back();}}}
int main(int argc,char**argv){init();fill(idx,idx+81,-1);for(int k=0;k<8;k++)idx[pal[k]]=k;
for(int k:{0,8,9,10,11}){Row r{};r[k]=1;insert(r,k);}pts[0]=0;pts[1]=1;int lo=argc>1?atoi(argv[1]):3,hi=argc>2?atoi(argv[2]):81;for(int p=lo;p<hi;p++){int mark=trail.size();bool old=inconsistent;unsigned oldmask=mask;extend(2,p);if(inconsistent)abort();pts[2]=p;vector<int> c;for(int q=p+1;q<81;q++)if(addt[p][q]!=0&&addt[addt[p][q]][1]!=0&&q!=2)c.push_back(q);dfs(3,c);inconsistent=old;mask=oldmask;while(trail.size()>size_t(mark)){used[trail.back()]=false;trail.pop_back();}cerr<<"root "<<p<<" max "<<maxn<<" bad "<<bad<<" leaves "<<leaves<<" nodes ";for(int n=3;n<=17;n++)cerr<<nodes[n]<<",";cerr<<endl;} }

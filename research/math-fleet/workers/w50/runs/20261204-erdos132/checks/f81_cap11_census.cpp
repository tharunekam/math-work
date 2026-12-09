#include <bits/stdc++.h>
using namespace std;using U=uint8_t;using Row=array<U,43>;
#ifndef ORDER
#define ORDER 11
#endif
U a[81][81],m[81][81],ng[81],iv[81],cj[81],c[81][81],x[81][81],y[81][81],b[81][81];
int dig(int n,int i){while(i--)n/=3;return n%3;}
int enc(int *v){int n=0;for(int i=3;i>=0;i--)n=n*3+(v[i]%3+3)%3;return n;}
void prod(int *u,int *v,int *w){int t[7]={};for(int i=0;i<4;i++)for(int j=0;j<4;j++)t[i+j]+=u[i]*v[j];for(int k=6;k>=4;k--){t[k-4]+=t[k];t[k-3]-=t[k];}copy(t,t+4,w);}
void init(){for(int i=0;i<81;i++)for(int j=0;j<81;j++){int u[4],v[4],w[4];for(int k=0;k<4;k++){u[k]=dig(i,k);v[k]=dig(j,k);w[k]=u[k]+v[k];}a[i][j]=enc(w);prod(u,v,w);m[i][j]=enc(w);if(!a[i][j])ng[i]=j;if(m[i][j]==1)iv[i]=j;}for(int i=1;i<81;i++)assert(iv[i]);for(int i=0;i<81;i++){int j=1;for(int k=0;k<9;k++)j=m[j][i];cj[i]=j;}for(int i=0;i<81;i++)for(int j=0;j<81;j++){x[i][j]=a[i][ng[j]];y[i][j]=a[cj[i]][ng[cj[j]]];c[i][j]=m[x[i][j]][y[i][j]];int u[4],v[4],w[4];for(int k=0;k<4;k++){u[k]=dig(i,k)-dig(j,k);v[k]=dig(cj[i],k)-dig(cj[j],k);}prod(u,v,w);for(int k=0;k<4;k++){int d=dig(c[i][j],k)-w[k];assert(d%3==0);w[k]=d/3;}b[i][j]=enc(w);}}
int idx[81],pts[ORDER];Row bas[42];bool used[42],badflag;vector<int> tr;unsigned mask=1;uint64_t nodes[ORDER+1],bad=0,leaves=0;map<tuple<int,int,bool>,uint64_t> hist;
void ins(Row r,int hi){for(int k=hi;k>=0;k--){if(!r[k])continue;if(!used[k]){U s=iv[r[k]];for(int j=0;j<=k;j++)r[j]=m[s][r[j]];r[42]=m[s][r[42]];bas[k]=r;used[k]=1;tr.push_back(k);return;}U s=ng[r[k]];for(int j=0;j<k;j++)r[j]=a[r[j]][m[s][bas[k][j]]];r[42]=a[r[42]][m[s][bas[k][42]]];}if(r[42])badflag=true;}
void extend(int n,int p){for(int j=0;j<n;j++){int q=pts[j],k=idx[c[p][q]];assert(k>=0);mask|=1u<<k;Row r{};r[k]=2;r[8+2*n]=y[p][q];r[9+2*n]=x[p][q];r[8+2*j]=ng[y[p][q]];r[9+2*j]=ng[x[p][q]];r[42]=b[p][q];ins(r,9+2*n);}}
void dfs(int n,vector<int> cand){nodes[n]++;if(n==ORDER){leaves++;int k=__builtin_popcount(mask),nu=2*n+k-tr.size();hist[{k,nu,badflag}]++;cout<<"leaf "<<k<<" "<<nu<<" "<<badflag;for(int p:pts)cout<<" "<<p;cout<<'\n';return;}while(cand.size()>=size_t(ORDER-n)){int p=cand.front();cand.erase(cand.begin());int mark=tr.size();unsigned om=mask;bool ob=badflag;extend(n,p);if(!(badflag&&tr.size()==size_t(2*(n+1)+__builtin_popcount(mask)))){pts[n]=p;vector<int> next;for(int q:cand){bool ok=true;for(int j=0;j<n;j++)if(!a[a[p][q]][pts[j]]){ok=false;break;}if(ok)next.push_back(q);}dfs(n+1,next);}else bad++;mask=om;badflag=ob;while(tr.size()>size_t(mark)){used[tr.back()]=false;tr.pop_back();}}}
int main(){init();fill(idx,idx+81,-1);int pal[]={1,2,42,43,44,75,76,77};for(int k=0;k<8;k++)idx[pal[k]]=k;for(int k:{0,8,9,10,11}){Row r{};r[k]=1;ins(r,k);}pts[0]=0;pts[1]=1;vector<int> cand;for(int p=3;p<81;p++)cand.push_back(p);dfs(2,cand);cout<<"bad "<<bad<<" leaves "<<leaves<<" nodes";for(int n=2;n<=ORDER;n++)cout<<" "<<nodes[n];cout<<'\n';for(auto [k,v]:hist){auto [s,nu,i]=k;cout<<"hist "<<s<<" "<<nu<<" "<<i<<" "<<v<<'\n';}}

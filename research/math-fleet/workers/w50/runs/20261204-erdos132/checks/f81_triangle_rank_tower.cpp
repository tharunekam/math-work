// F81 = F9[j]/(j*j-(1+i)), F9 = F3[i]/(i*i+1).
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
#include <cstdlib>
using namespace std;
using U=uint8_t; constexpr int N=13, C=8+2*N; using Row=array<U,C>;
int a9(int a,int b){return (a%3+b%3)%3+3*((a/3+b/3)%3);}
int m9(int a,int b){return (a%3*(b%3)+6-(a/3)*(b/3))%3+3*((a%3*(b/3)+(a/3)*(b%3))%3);}
int a81(int a,int b){return a9(a%9,b%9)+9*a9(a/9,b/9);}
int m81(int a,int b){return a9(m9(a%9,b%9),m9(4,m9(a/9,b/9)))+9*a9(m9(a%9,b/9),m9(a/9,b%9));}
U add[81][81],mul[81][81],neg[81],inv[81],dif[81][81],co[81],norm[81][81];
void init(){for(int a=0;a<81;a++)for(int b=0;b<81;b++){add[a][b]=a81(a,b);mul[a][b]=m81(a,b);if(!add[a][b])neg[a]=b;if(mul[a][b]==1)inv[a]=b;}for(int a=1;a<81;a++)if(!inv[a])abort();for(int a=0;a<81;a++){co[a]=a%9+9*neg[a/9];int p=1;for(int i=0;i<9;i++)p=mul[p][a];if(p!=co[a])abort();}for(int a=0;a<81;a++)for(int b=0;b<81;b++){dif[a][b]=add[a][neg[b]];norm[a][b]=mul[dif[a][b]][co[dif[a][b]]];if((a!=b && (norm[a][b]==0 || norm[a][b]>8))||(a==b&&norm[a][b]))abort();}}
Row bas[C]; bool pivot[C]; vector<int> stackp; int pts[N]; unsigned colors=1; uint64_t nodes[N+1]{},rejects=0,leaves=0;
void insert(Row r){for(int k=0;k<C;k++){if(!r[k])continue;if(!pivot[k]){auto s=inv[r[k]];for(int j=k;j<C;j++)r[j]=mul[r[j]][s];bas[k]=r;pivot[k]=true;stackp.push_back(k);return;}auto s=neg[r[k]];for(int j=k+1;j<C;j++)r[j]=add[r[j]][mul[s][bas[k][j]]];}}
void extend(int n,int p){for(int j=0;j<n;j++){int q=pts[j];Row r{};int c=norm[p][q]-1;colors|=1u<<c;r[c]=2;auto x=dif[p][q],y=co[x];r[8+2*n]=y;r[9+2*n]=x;r[8+2*j]=neg[y];r[9+2*j]=neg[x];insert(r);}}
void dfs(int n,int hi){nodes[n]++;if(n==N){++leaves;if(leaves<=10){cout<<"SURVIVOR";for(int p:pts)cout<<" "<<p;cout<<"\n";}return;}for(int p=hi;p>=3+N-n-1;p--){int old=stackp.size();unsigned saved=colors;extend(n,p);if(stackp.size()==size_t(2*(n+1)+__builtin_popcount(colors)))++rejects;else{pts[n]=p;dfs(n+1,p-1);}colors=saved;while(stackp.size()>size_t(old)){pivot[stackp.back()]=false;stackp.pop_back();}}}
int main(){init();for(int k:{0,8,9,10,11}){Row r{};r[k]=1;insert(r);}pts[0]=0;pts[1]=1;extend(2,2);pts[2]=2;dfs(3,80);cout<<"rejects "<<rejects<<" leaves "<<leaves<<" nodes";for(int n=3;n<=N;n++)cout<<" "<<nodes[n];cout<<"\n";}

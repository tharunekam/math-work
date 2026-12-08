#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Mask=uint32_t;
using Q=array<int,4>;
using Tuple=array<Mask,4>;
constexpr int P=2187, M=112, F=9;
int mod(int n){return (n%3+3)%3;}
int add3(int a,int b,int digits){int x=0,p=1;while(digits--){x+=p*((a%3+b%3)%3);a/=3;b/=3;p*=3;}return x;}
int neg3(int a,int digits){int x=0,p=1;while(digits--){x+=p*mod(-a%3);a/=3;p*=3;}return x;}
int fm(int x,int y){return mod((x%3)*(y%3)-(x/3)*(y/3))+3*mod((x%3)*(y/3)+(x/3)*(y%3));}
int canon(int a){return min(a,neg3(a,7));}
const int ts[]={1,3,4,7};
vector<array<int,3>> physicalTriples;
int owner[P];bool bad1[M],bad2[M][M],bad3[M][M][M];
vector<Mask> local[4][5],normalized[4][5];
Mask forbidden[M][M][4];
void makeTriples(){for(int a=1;a<P;++a)if(canon(a)==a)for(int b=a+1;b<P;++b)if(canon(b)==b){int c=canon(add3(a,b,7)),d=canon(add3(a,neg3(b,7),7));if(c<b||d<b)continue;array<int,4> v{a,b,c,d};for(int k=0;k<4;++k){array<int,3> q{};int j=0;for(int l=0;l<4;++l)if(l!=k)q[j++]=v[l];physicalTriples.push_back(q);}}assert(physicalTriples.size()==397852);}
void record(int a,int b,int c){array<int,3> x{a,b,c};sort(x.begin(),x.end());a=x[0];b=x[1];c=x[2];if(a<0)return;if(a==c){bad1[a]=true;return;}if(a==b||b==c){bad2[a][c]=bad2[c][a]=true;return;}do{bad3[x[0]][x[1]][x[2]]=true;}while(next_permutation(x.begin(),x.end()));}
Mask translate(Mask a,int t){Mask b=0;for(int r=0;r<27;++r)if((a>>r)&1)b|=1u<<add3(r,t,3);return b;}
vector<int> list(Mask a){vector<int>x;while(a){int j=__builtin_ctz(a);x.push_back(j);a&=a-1;}return x;}
bool canonicalMask(Mask a){auto x=list(a);for(int r=1;r<27;++r)if(list(translate(a,r))<x)return false;return true;}
void enumerateLocal(int i,Mask a,int next){int n=__builtin_popcount(a);assert(n<=4);local[i][n].push_back(a);if(canonicalMask(a))normalized[i][n].push_back(a);auto v=list(a);for(int r=next;r<27;++r){int x=27*i+r;if(bad1[x])continue;bool ok=true;for(int s:v)if(bad2[x][27*i+s]){ok=false;break;}if(!ok)continue;for(int s:v)for(int t:v)if(s<t&&bad3[x][27*i+s][27*i+t])ok=false;if(ok)enumerateLocal(i,a|(1u<<r),r+1);}}
Mask forb(int i,int j,int k,Mask a,Mask b){Mask m=0;for(int r:list(a))for(int s:list(b))m|=forbidden[27*i+r][27*j+s][k];return m;}
void build(int lam,int beta,Q q){fill(owner,owner+P,-1);fill(&bad1[0],&bad1[0]+M,false);for(auto &a:bad2)fill(a,a+M,false);for(auto &a:bad3)for(auto &b:a)fill(b,b+M,false);for(auto &a:forbidden)for(auto &b:a)fill(b,b+4,0);
 for(int i=0;i<4;++i){assert(owner[q[i]]<0);owner[q[i]]=108+i;for(int r=0;r<27;++r)for(int u=0;u<9;++u){int t=ts[i],d=fm(fm(fm(u,u),u),t);int a=add3(fm(2,fm(fm(u,u),t)),fm(lam,d),2);int tr=add3(fm(beta,d),fm(fm(fm(beta,d),fm(beta,d)),fm(beta,d)),2);assert(tr<3);int x=canon(add3(r,a+9*tr,3)+27*fm(u,t)+243*t);assert(owner[x]<0);owner[x]=27*i+r;}}
 for(auto x:physicalTriples)record(owner[x[0]],owner[x[1]],owner[x[2]]);
 for(int a=108;a<M;++a){assert(!bad1[a]);for(int b=108;b<M;++b){assert(!bad2[a][b]);for(int c=108;c<M;++c)assert(!bad3[a][b][c]);}}
 for(int a=0;a<108;++a){for(int b=108;b<M;++b){if(bad2[a][b])bad1[a]=true;for(int c=108;c<M;++c)if(bad3[a][b][c])bad1[a]=true;}for(int b=0;b<108;++b){for(int c=108;c<M;++c)if(bad3[a][b][c])bad2[a][b]=true;for(int c=0;c<108;++c)if(bad3[a][b][c])forbidden[a][b][c/27]|=1u<<(c%27);}}
 // Different chart pairs cannot be incompatible by themselves, and no triple uses exactly two charts.
 for(int a=0;a<108;++a)for(int b=0;b<108;++b)if(a/27!=b/27){assert(!bad2[a][b]);assert(!forbidden[a][b][a/27]);assert(!forbidden[a][b][b/27]);}
 for(int i=0;i<4;++i){for(int s=0;s<=4;++s){local[i][s].clear();normalized[i][s].clear();}enumerateLocal(i,0,0);}}
set<Tuple> solve(int lam,int beta,Q q){build(lam,beta,q);set<Tuple> ans;
 for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){int k=-1,l=-1;for(int x=0;x<4;++x)if(x!=i&&x!=j){if(k==-1)k=x;else l=x;}
  for(int a=3;a<=4;++a)for(int b=3;b<=4;++b){int small=min(a,b),rem=12-a-b;if(rem>2*small)continue;for(Mask A:normalized[i][a])for(Mask B:normalized[j][b]){Mask x=forb(i,j,k,A,B),y=forb(i,j,l,A,B);for(int c=0;c<=small;++c){int d=rem-c;if(d<0||d>small)continue;for(Mask C:local[k][c])if(!(C&x)){Mask z=y|forb(i,k,l,A,C)|forb(j,k,l,B,C);for(Mask D:local[l][d])if(!(D&z)){Tuple result{};result[i]=A;result[j]=B;result[k]=C;result[l]=D;ans.insert(result);}}}}}}
 return ans;}
int main(){makeTriples();vector<Q> qa{{1,3,9,13},{1,4,9,12},{1,9,12,16},{9,10,12,13},{9,10,12,14}};vector<Q> qb{{1,3,9,13},{1,3,10,12},{1,3,10,14},{1,3,13,17},{1,4,9,12},{1,4,10,12},{1,4,10,13},{1,4,10,16},{1,4,12,15},{1,9,12,16},{1,9,13,16},{1,10,12,15},{1,10,12,16},{1,10,13,17},{1,10,14,17},{9,10,12,13},{9,10,12,14},{10,11,12,13},{10,11,12,15},{10,11,13,14},{10,11,13,17}};int total=0;
 for(auto form:vector<array<int,2>>{{0,0},{1,0},{0,1}}){int lam=form[0],beta=form[1];for(Q q:(beta?qb:qa)){auto ans=solve(lam,beta,q);cout<<"class "<<lam<<' '<<beta;for(int n:q)cout<<' '<<n;cout<<' '<<ans.size()<<'\n';for(auto x:ans){cout<<"tuple";for(auto n:x)cout<<' '<<n;cout<<'\n';}total+=ans.size();}}assert(total==1134);cout<<"physical triples "<<physicalTriples.size()<<" total "<<total<<'\n';}

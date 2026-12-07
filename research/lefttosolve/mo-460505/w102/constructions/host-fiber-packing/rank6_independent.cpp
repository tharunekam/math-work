#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
#include <set>
using namespace std;
constexpr int N=729;using B=bitset<N>;
int ad[N][N],ng[N],pr[N];
int plus3(int a,int b){int r=0;for(int j=1;j<N;j*=3,a/=3,b/=3)r+=j*((a%3+b%3)%3);return r;}
B span(vector<int> vs){B b;b[0]=1;for(int v:vs){B d;for(int i=0;i<N;i++)if(b[i]){d[ad[i][v]]=1;d[ad[i][ng[v]]]=1;}b|=d;}B p;for(int i=1;i<N;i++)if(b[i])p[pr[i]]=1;return p;}
B pts(vector<int> vs){B b;for(int v:vs)b[pr[v]]=1;return b;}
int main(){for(int i=0;i<N;i++)for(int j=0;j<N;j++){ad[i][j]=plus3(i,j);if(!ad[i][j])ng[i]=j;}for(int i=0;i<N;i++)pr[i]=min(i,ng[i]);
// Alternate permutation ordering and a path spanning tree in K3,3.
vector<array<int,3>> perm={{0,1,2},{0,2,1},{2,0,1},{2,1,0},{1,2,0},{1,0,2}};
vector<int> A={1,3,9,27,81,229};int L0=13;
struct Edge{int i,j,a,b;vector<int> dif;};vector<Edge>E;
for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=0;k<3;k++)if(perm[i][k]==perm[j][k]){Edge e{i,j,A[k],A[3+perm[i][k]],{}};for(int a:{e.a,ng[e.a]})for(int b:{e.b,ng[e.b]})e.dif.push_back(ad[a][b]);E.push_back(e);}
assert(E.size()==9);vector<Edge> tree;for(int i=0;i<5;i++){auto q=find_if(E.begin(),E.end(),[&](Edge e){return e.i==i&&e.j==i+1;});assert(q!=E.end());tree.push_back(*q);}
for(bool ext:{false,true}){long long total=0,relations=0,caps=0,planes=0,anchor=0;set<vector<int>> found;
for(int root=1;root<=(ext?243:242);root++){if(ext?root!=243:root!=pr[root])continue;
for(int m=0;m<1024;m++){vector<int>L={root};for(int i=0;i<5;i++)L.push_back(ad[L.back()][tree[i].dif[(m>>(2*i))&3]]);total++;
bool ok=true;for(auto e:E){int d=ad[L[e.j]][ng[L[e.i]]],s=ad[L[e.j]][L[e.i]];if(find(e.dif.begin(),e.dif.end(),d)==e.dif.end()&&(ext||find(e.dif.begin(),e.dif.end(),s)==e.dif.end())){ok=false;break;}}if(!ok)continue;relations++;
vector<int>S=A;S.push_back(L0);S.insert(S.end(),L.begin(),L.end());B Bp=pts(S);if(Bp.count()!=13||Bp[0])continue;for(int i=0;i<13;i++)for(int j=i+1;j<13;j++)if(Bp[pr[ad[S[i]][S[j]]]]||Bp[pr[ad[S[i]][ng[S[j]]]]])ok=false;if(!ok)continue;caps++;
vector<B> F={span({A[0],A[1],A[2]}),span({A[3],A[4],A[5]})};vector<B> M={pts({A[0],A[1],A[2],L0}),pts({A[3],A[4],A[5],L0})};
for(auto e:E){F.push_back(span({e.a,e.b,L[e.i]}));M.push_back(pts({e.a,e.b,L[e.i],L[e.j]}));}
B uni;for(int i=0;i<11;i++){if(F[i].count()!=13||(F[i]&Bp)!=M[i])ok=false;for(int j=0;j<i;j++)if((F[i]&F[j])!=(M[i]&M[j])||(F[i]&F[j]).count()>1)ok=false;uni|=F[i];}if(!ok)continue;planes++;assert(uni.count()==112);
vector<int> key;for(int l:L)key.push_back(pr[l]);found.insert(key);
for(int p=1;p<N;p++)if(p==pr[p]&&!uni[p]){bool good=true;for(int s:S)if(uni[pr[ad[p][s]]]||uni[pr[ad[p][ng[s]]]])good=false;anchor+=good;}
}}
cout<<"RANK6 "<<ext<<' '<<total<<' '<<relations<<' '<<caps<<' '<<planes<<' '<<found.size()<<' '<<anchor<<endl;assert(anchor==0);for(auto L:found){for(int l:L)cout<<l<<' ';cout<<endl;}
}}

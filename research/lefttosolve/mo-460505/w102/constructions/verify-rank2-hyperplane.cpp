#include <array>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
using M=uint32_t; const M ALL=(1u<<27)-1;
int A[27][27],N[27]; M tr(M m,int k){M s=0;while(m){int x=__builtin_ctz(m);m&=m-1;s|=1u<<A[x][k];}return s;}
M add(M m,M n){M s=0;while(n){int y=__builtin_ctz(n);n&=n-1;s|=tr(m,y);}return s;}
M neg(M m){M s=0;while(m){int x=__builtin_ctz(m);m&=m-1;s|=1u<<N[x];}return s;}
int pc(M m){return __builtin_popcount(m);} 
int main(){for(int a=0;a<27;a++)for(int b=0;b<27;b++){int x=a,y=b,p=1;for(int i=0;i<3;i++){A[a][b]+=((x%3+y%3)%3)*p;x/=3;y/=3;p*=3;}}for(int a=0;a<27;a++)N[a]=A[a][a];
M shortmask=0;for(int a=0;a<27;a++)if(a%3&&a/3%3&&a/9)shortmask|=1u<<a;
set<M> classes;for(int a=1;a<27;a++)for(int b=a+1;b<27;b++)for(int c=b+1;c<27;c++){
 array<int,4> v={0,a,b,c};bool ok=true;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){if(shortmask&(1u<<A[v[i]][N[v[j]]]))ok=false;for(int k=j+1;k<4;k++)if(A[A[v[i]][v[j]]][v[k]]==0)ok=false;}
 if(ok){M m=1|(1u<<a)|(1u<<b)|(1u<<c),canon=m;for(auto x:v)canon=min(canon,tr(m,N[x]));classes.insert(canon);}}
 vector<M> C(classes.begin(),classes.end()),bad;for(M m:C)bad.push_back(neg(add(add(m,m),m)));assert(C.size()==40);
 struct Trip{uint64_t cs;M comp;};vector<Trip> triples;for(int i=0;i<40;i++)for(int j=i;j<40;j++)for(int k=j;k<40;k++) {M s=add(add(C[i],C[j]),C[k]);if(pc(s)<=18)triples.push_back({(1ull<<i)|(1ull<<j)|(1ull<<k),ALL^neg(s)});}assert(triples.size()==1702);
 auto span=[&](int a,int b){M m=0;for(auto x:{0,a,N[a]})for(auto y:{0,b,N[b]})m|=1u<<A[x][y];return m;};
 long long bcount=0,bwithC=0,bwithtrip=0,lcount=0,passed=0,tests=0;
 for(int a=1;a<27;a++)for(int b=1;b<27;b++)for(int c=1;c<27;c++){
 // B(e1,e1)=a, B(e2,e2)=b, B(e1,e2)=c; all nonzero g require two independent columns.
 M p1=span(a,c),p2=span(c,b),pp=span(A[a][c],A[c][b]),pm=span(A[a][N[c]],A[c][N[b]]);
 if(pc(p1)!=9||pc(p2)!=9||pc(pp)!=9||pc(pm)!=9)continue;bcount++;
 int u=A[A[a][b]][N[c]],v=A[A[a][b]][c];M diag=(1u<<a)|(1u<<b)|(1u<<u)|(1u<<v);assert(pc(diag)==4&&!(diag&1));
 uint64_t eligible=0;for(int i=0;i<40;i++)if(!(bad[i]&diag))eligible|=1ull<<i;if(!eligible)continue;bwithC++;
 set<M> comps;for(auto &t:triples)if(!(t.cs&~eligible))for(int s=0;s<27;s++)comps.insert(tr(t.comp,s));if(comps.empty())continue;bwithtrip++;
 for(int l=0;l<27;l++)if(!(p1&(1u<<l)))for(int m=0;m<27;m++)if(!(p2&(1u<<m))&&!(pp&(1u<<A[l][m]))&&!(pm&(1u<<A[l][N[m]]))){lcount++;
  M D=1;for(auto t: {array<int,2>{a,l},array<int,2>{b,m},array<int,2>{u,A[l][m]},array<int,2>{v,A[l][N[m]]}}){D|=1u<<A[t[0]][t[1]];D|=1u<<A[t[0]][N[t[1]]];}assert(pc(D)==9);
  bool ok=false;for(auto comp:comps){tests++;if((D&comp)==D){ok=true;break;}}
  if(ok){passed++;if(passed<=3)cout<<"survivor "<<a<<","<<b<<","<<c<<","<<l<<","<<m<<"\n";}
 }
 }
 cout<<"B="<<bcount<<" B_with_C="<<bwithC<<" B_with_triples="<<bwithtrip<<" extensions="<<lcount<<" tested="<<tests<<" survivors="<<passed<<"\n";
}

// Bounded search on complete graphs. Begin with a torsion-free 2-tree, then attach
// every available triangle/tetrahedron elementary expansion and test completion.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using Vec=vector<int>;
using Matrix=vector<Vec>;

// A successful elimination returns explicit column indices of a unit minor. A
// failed run has no mathematical force. Row additions and row swaps cost no
// column changes. The product of the selected pivot entries is then ±1.
bool unit_minor(Matrix mat, mt19937& rng) {
 int h=mat.size(); if(!h)return true;
 int w=mat[0].size(); Vec perm(w); iota(perm.begin(),perm.end(),0); shuffle(perm.begin(),perm.end(),rng);
 for(int z=0;z<h;++z){
  int r=-1,c=-1; int best=1000000;
  for(int j=z;j<w;++j){int score=0,ii=-1;for(int i=z;i<h;++i)if(mat[i][perm[j]]){++score;if(abs(mat[i][perm[j]])==1)ii=i;}
   if(ii>=0&&score<best){best=score;r=ii;c=j;if(score==1)break;}}
  if(r<0)return false;swap(perm[z],perm[c]);swap(mat[z],mat[r]); int col=perm[z],u=mat[z][col];
  for(int i=z+1;i<h;++i)if(int a=mat[i][col])for(int j=z+1;j<w;++j){int jj=perm[j];long long nv=mat[i][jj]-(long long)a*u*mat[z][jj];if(abs(nv)>1000000)return false;mat[i][jj]=nv;}
 }
 return true;
}
int main(int argc,char** argv){
 int m=argc>1?atoi(argv[1]):8,trials=argc>2?atoi(argv[2]):1000,seed=argc>3?atoi(argv[3]):7;
 mt19937 rng(seed); vector<array<int,3>> tri;vector<array<int,4>> tet;map<array<int,3>,int> tid;map<pair<int,int>,int> ed;
 for(int i=1;i<m;i++)for(int j=i+1;j<m;j++)ed[{i,j}]=ed.size();
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){array<int,3> a={i,j,k};tid[a]=tri.size();tri.push_back(a);}
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++)for(int l=k+1;l<m;l++)tet.push_back({tid[{j,k,l}],tid[{i,k,l}],tid[{i,j,l}],tid[{i,j,k}]});
 int nt=tri.size(),r=ed.size(); Matrix start(r,Vec(nt));Vec init;
 for(int t=0;t<nt;t++){auto [i,j,k]=tri[t];start[ed[{j,k}]][t]=1;if(i){start[ed[{i,k}]][t]=-1;start[ed[{i,j}]][t]=1;}else init.push_back(t);}
 map<int,int> sizes; int misses=0,larget=0;
 for(int it=0;it<trials;it++){
  auto A=start;auto B=init;Vec taken(nt);for(int i:B)taken[i]=1;
  for(int s=0;s<8*r;s++){int j=rng()%nt; if(taken[j])continue;Vec opts;for(int i=0;i<r;i++)if(abs(A[i][j])==1)opts.push_back(i);if(opts.empty())continue;int i=opts[rng()%opts.size()];int u=A[i][j];bool large=0;
   for(int k=0;k<r&&!large;k++)if(k!=i&&A[k][j])for(int l=0;l<nt;l++)if(abs((long long)A[k][l]-(long long)A[k][j]*u*A[i][l])>200){large=1;break;}if(large)continue;
   for(int k=0;k<r;k++)if(k!=i){int c=A[k][j]*u;if(c)for(int l=0;l<nt;l++)A[k][l]-=c*A[i][l];}for(int l=0;l<nt;l++)A[i][l]*=u;taken[B[i]]=0;taken[j]=1;B[i]=j;
  }
  Vec chosen;bool keep=1;while(keep){keep=0;for(int t=0;t<(int)tet.size();t++){int z=-1,n=0;for(int v:tet[t])if(!taken[v]){z=v;++n;}if(n==1){taken[z]=1;chosen.push_back(t);keep=1;}}}
  Vec ind(nt,-1);int h=0;for(int i=0;i<nt;i++)if(!taken[i])ind[i]=h++;sizes[h]++;if(!h)continue;larget=max(larget,h);
  Matrix R(h,Vec(tet.size()));for(int t=0;t<(int)tet.size();t++)for(int k=0;k<4;k++)if(ind[tet[t][k]]>=0)R[ind[tet[t][k]]][t]=k%2?-1:1;
  bool ok=false;for(int a=0;a<8&&!ok;a++)ok=unit_minor(R,rng);
  if(!ok){misses++;cout<<"UNRESOLVED m="<<m<<" iter="<<it<<" B";for(auto x:B)cout<<' '<<x;cout<<" T";for(auto x:chosen)cout<<' '<<x;cout<<" missing="<<h<<'\n'<<flush;}
 }
 cout<<"m="<<m<<" trials="<<trials<<" seed="<<seed<<" unresolved="<<misses<<" max_missing="<<larget<<" missing_size_counts";for(auto [z,c]:sizes)cout<<' '<<z<<':'<<c;cout<<'\n';
}

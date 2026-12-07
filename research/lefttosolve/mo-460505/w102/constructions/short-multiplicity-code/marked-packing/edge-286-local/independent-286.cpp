// Independent relation-matrix audit for the four Petersen matching orbits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Blocks=array<array<int,4>,10>;
using Points=array<int,16>;
const int P[8]={1,3,9,27,81,243,729,2187};
uint16_t sumv[2187][2187],opp[2187],canonical[2187];
struct Vector{unsigned ones=0,twos=0;};
Vector negative(Vector a){return {a.twos,a.ones};}
Vector add(Vector a,Vector b){unsigned az=~(a.ones|a.twos),bz=~(b.ones|b.twos);
 return {(a.ones&bz)|(az&b.ones)|(a.twos&b.twos),(a.twos&bz)|(az&b.twos)|(a.ones&b.ones)};}
int coord(Vector a,int j){return ((a.ones>>j)&1)+2*((a.twos>>j)&1);}
int reduceRows(vector<Vector>& A,int cols,vector<int>& piv){
 int r=0;for(int j=0;j<cols;j++){int t=r;while(t<int(A.size())&&!coord(A[t],j))t++;if(t==int(A.size()))continue;
 swap(A[r],A[t]);if(coord(A[r],j)==2)A[r]=negative(A[r]);for(int i=0;i<int(A.size());i++)if(i!=r){int c=coord(A[i],j);if(c)A[i]=add(A[i],c==1?negative(A[r]):A[r]);}piv.push_back(j);r++;}return r;
}
struct DSU{int p[32];DSU(){iota(p,p+32,0);}int root(int x){return p[x]==x?x:p[x]=root(p[x]);}bool join(int i,int j){i=root(i);j=root(j);if(i==j)return false;p[i]=j;return true;}};
int shell(const Points& X,int n,const Blocks& B,const int category[16][16]){
 uint8_t is[2187]={};for(int i=0;i<n;i++){if(!X[i]||is[X[i]])return 0;is[X[i]]=1;}
 int16_t owner[2187]={};
 for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   int a=canonical[sumv[X[i]][X[j]]],b=canonical[sumv[X[i]][opp[X[j]]]];
   if(is[a]||is[b])return 0;
 }
 // Every nonshort of a ternary projective quadrangle's plane is on a secant.
 for(int i=0;i<10;i++){auto r=B[i];for(int k=0;k<4;k++)for(int l=0;l<k;l++){
   int a=X[r[k]],b=X[r[l]];for(int v:{canonical[sumv[a][b]],canonical[sumv[a][opp[b]]]}){if(owner[v]&&owner[v]!=i+1)return 1;owner[v]=i+1;}
 }}
 for(int i=0;i<5;i++)for(int j=5;j<n;j++)if(category[i][j]<0){
  int a=X[i],b=X[j];for(int v:{canonical[sumv[a][b]],canonical[sumv[a][opp[b]]]}){if(owner[v]&&owner[v]!=11+i)return 2;owner[v]=11+i;}
 }
 return 3;
}
int covarianceRank(const Points& X){
 vector<Vector>A(7);for(int i=0;i<7;i++)for(int j=0;j<7;j++){int s=0;for(int v=0;v<14;v++)s+=(X[v]/P[i]%3)*(X[v]/P[j]%3);
 if(s%3==1)A[i].ones|=1u<<j;else if(s%3==2)A[i].twos|=1u<<j;}
 vector<int> piv;return reduceRows(A,7,piv);
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream input(argv[1]);
 for(int x=0;x<2187;x++)for(int y=0;y<2187;y++)sumv[x][y]=(x%3+y%3)%3+3*sumv[x/3][y/3];
 for(int x=0;x<2187;x++){opp[x]=sumv[x][x];canonical[x]=min(x,int(opp[x]));}
 int n,type,same;
 while(input>>type>>same>>n){Blocks B;for(auto&r:B)for(int&i:r)input>>i;
   DSU tree;array<array<int,4>,10> gauge;int bits=0;int category[16][16];for(auto&r:category)fill(r,r+16,-1);
   for(int i=0;i<10;i++)for(int j=0;j<4;j++){gauge[i][j]=tree.join(n+i,B[i][j])?-1:bits++;for(int k=0;k<j;k++)category[B[i][j]][B[i][k]]=category[B[i][k]][B[i][j]]=i;}
   uint64_t levels[4]={},qcount=0,accepted6=0;array<uint64_t,8> ranks{},cov{};
   for(unsigned word=0;word<(1u<<bits);word++){
     vector<Vector> rel(10);
     for(int i=0;i<10;i++)for(int j=0;j<4;j++){bool neg=gauge[i][j]>=0 && (word&(1u<<gauge[i][j]));if(neg)rel[i].twos|=1u<<B[i][j];else rel[i].ones|=1u<<B[i][j];}
     vector<int> piv;int r=reduceRows(rel,n,piv),dimension=n-r;if(dimension>7)return 3;
     Points X{};int free=0;
     for(int k=0;k<n;k++)if(find(piv.begin(),piv.end(),k)==piv.end()){X[k]=P[free];for(int j=0;j<r;j++)X[piv[j]]+=((3-coord(rel[j],k))%3)*P[free];free++;}
     for(int i=0;i<n;i++)X[i]=canonical[X[i]];
     int f=shell(X,n,B,category);levels[f]++;if(f!=3)continue;ranks[dimension]++;
     if(dimension==6){accepted6++;cov[covarianceRank(X)]++;}
     if(dimension!=7)continue;
     for(int k=1;k<P[7];k++)if(k==canonical[k]){
       int z=0;while(!(k/P[z]%3))z++;
       int scale=k/P[z]%3;
       Points Y=X;
       for(int j=0;j<n;j++){int t=(X[j]/P[z]%3)*scale%3;Y[j]=canonical[t==0?X[j]:sumv[X[j]][t==1?opp[k]:k]];}
       if(shell(Y,n,B,category)==3){qcount++;cov[covarianceRank(Y)]++;}
     }
   }
   cout<<"orbit "<<type<<" same "<<same<<" words "<<(1u<<bits)<<" terminalStages";
   for(auto v:levels)cout<<' '<<v;
   cout<<" dimensions";for(auto v:ranks)cout<<' '<<v;
   cout<<" rankSixDirect "<<accepted6<<" rankSixImages "<<qcount<<" signedTensorRanks";for(auto v:cov)cout<<' '<<v;cout<<'\n';
 }
}

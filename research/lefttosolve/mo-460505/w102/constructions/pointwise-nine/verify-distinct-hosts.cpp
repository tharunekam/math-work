#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using Mat=array<array<int,7>,7>;
int mod(int n){return (n%3+3)%3;}
Mat identity(){Mat a{};for(int i=0;i<7;++i)a[i][i]=1;return a;}
Mat add(Mat a,const Mat&b,int s=1){for(int i=0;i<7;++i)for(int j=0;j<7;++j)a[i][j]=mod(a[i][j]+s*b[i][j]);return a;}
Mat mul(const Mat&a,const Mat&b){Mat c{};for(int i=0;i<7;++i)for(int j=0;j<7;++j){int n=0;for(int k=0;k<7;++k)n+=a[i][k]*b[k][j];c[i][j]=n%3;}return c;}
int rank3(Mat a){int r=0;for(int j=0;j<7&&r<7;++j){int p=r;while(p<7&&a[p][j]==0)++p;if(p==7)continue;swap(a[p],a[r]);int u=a[r][j];for(int k=j;k<7;++k)a[r][k]=a[r][k]*u%3;for(int i=r+1;i<7;++i){int v=a[i][j];for(int k=j;k<7;++k)a[i][k]=mod(a[i][k]-v*a[r][k]);}++r;}return r;}
array<int,4> decode(int n){array<int,4>a{};for(int&i:a){i=n%3;n/=3;}return a;}
int main(){Mat I=identity(),N{},Z{};for(int d=0;d<2;++d)for(int i=0;i<2;++i)N[2*(d+1)+i][2*d+i]=1;Mat g=add(I,N),g2=mul(g,g);uint64_t total=0,cubeok=0,hok=0,pairok=0,allok=0;
 for(int b=0;b<81;++b)for(int c=0;c<81;++c)for(int u0=0;u0<3;++u0)for(int u1=1;u1<3;++u1)for(int v0=0;v0<3;++v0)for(int v1=0;v1<3;++v1){++total;auto B=decode(b),C=decode(c);Mat L{};
  for(int d=0;d<3;++d){L[2*d][2*d+1]=1;for(int i=0;i<2;++i)for(int j=0;j<2;++j){if(d+1<3)L[2*(d+1)+i][2*d+j]=B[2*i+j];if(d+2<3)L[2*(d+2)+i][2*d+j]=C[2*i+j];}}
  L[4][6]=u0;L[5][6]=u1;L[6][0]=v0;L[6][1]=v1;assert(mul(L,N)==mul(N,L));Mat L2=mul(L,L);if(mul(L2,L)!=Z)continue;++cubeok;
  if(rank3(L)!=4||rank3(L2)!=2)continue;++hok;Mat h=add(I,L);Mat L1=add(mul(g,h),I,-1);if(rank3(L1)!=4||rank3(mul(L1,L1))!=2)continue;++pairok;Mat Llast=add(mul(g2,h),I,-1);if(rank3(Llast)!=4||rank3(mul(Llast,Llast))!=2)continue;++allok;
 }
 cout<<"matrices "<<total<<" cube_zero "<<cubeok<<" h_type "<<hok<<" h_and_gh_type "<<pairok<<" all_three_type "<<allok<<"\n";assert(total==354294&&allok==0);
}

// Independent verification by rank of the original six graph contact conditions.
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <vector>
using Four = std::array<int,4>;
using Rationals = std::array<mpq_class,4>;
struct K {
  int p;
  std::vector<int> inv, root;
  explicit K(int prime):p(prime),inv(prime),root(prime,-1) {
    for(int d=2;d<=p/d;++d) if(p%d==0) std::abort();
    for(int j=1;j<p;++j) { if(!inv[j]) for(int k=1;k<p;++k) if(j*k%p==1){inv[j]=k;inv[k]=j;break;} }
    for(int j=0;j<p;++j) root[j*j%p]=j;
  }
  int mod(long x)const{x%=p;return x<0?x+p:x;}
  int reduce(const mpq_class& x)const{
    int d=mpz_fdiv_ui(x.get_den_mpz_t(),p);if(!d)std::abort();
    return mpz_fdiv_ui(x.get_num_mpz_t(),p)*inv[d]%p;
  }
  // Expand the last two columns by their 2x2 minors. The first four are fixed.
  int minor(const int v[6][4],int a,int b)const {
    int A[4][4],n=0;
    for(int i=0;i<6;++i)if(i!=a&&i!=b){for(int j=0;j<4;++j)A[n][j]=v[i][j]; ++n;}
    int det=(a+b)%2 ? 1 : -1;
    for(int j=0;j<4;++j){
      int i=j;while(i<4&&!A[i][j])++i;if(i==4)return 0;
      if(i!=j){for(int h=0;h<4;++h)std::swap(A[i][h],A[j][h]);det=-det;}
      det=mod(det*A[j][j]);for(i=j+1;i<4;++i){int z=A[i][j]*inv[A[j][j]]%p;for(int h=j;h<4;++h)A[i][h]=mod(A[i][h]-z*A[j][h]);}
    }
    return det;
  }
  bool obstruction(const Rationals &rr,const Rationals &cc,Four mult)const{
    Four t,c;for(int j=0;j<4;++j){t[j]=reduce(rr[j]);c[j]=reduce(cc[j]);}
    if(std::set<int>(t.begin(),t.end()).size()!=4)std::abort();
    int pos[6],ord[6],mono[6][4]={},n=0;
    for(int i=0;i<4;++i)for(int j=0;j<mult[i];++j){
      pos[n]=i;ord[n]=j;
      for(int l=j;l<4;++l){int z=(j==0||j==l)?1:(l==2?2:3);for(int h=0;h<l-j;++h)z=z*t[i]%p;mono[n][l]=z;}++n;
    }
    int cof[6][6]={};for(int i=0;i<6;++i)for(int j=i+1;j<6;++j)cof[i][j]=minor(mono,i,j);
    for(int C=0;C<=p;++C){
      bool impossible=false,singular=false;int gamma[4][3]={};
      for(int i=0;i<4;++i){
        int b=C==p?1:mod(C+t[i]);if(root[b]<0){impossible=true;break;}
        if(!b&&mult[i]>1)singular=true;
        // Taylor-expand f(x) at the support, then use Y^2 = f coefficientwise.
        int f[3]={1,0,0};
        auto times=[&](int u){for(int h=2;h>0;--h)f[h]=mod(f[h]*u+f[h-1]);f[0]=f[0]*u%p;};
        for(int u:c)times(mod(u+t[i]));if(C!=p)times(b);
        int y=root[f[0]];if(y<0)std::abort();gamma[i][0]=y;
        if(mult[i]>1){if(!y){singular=true;continue;}gamma[i][1]=f[1]*inv[2*y%p]%p;}
        if(mult[i]>2){int a=gamma[i][1];gamma[i][2]=mod(f[2]-a*a)*inv[2*y%p]%p;}
      }
      if(impossible)continue;if(singular)return false;
      int J[6][2];for(int i=0;i<6;++i){int a=pos[i],k=ord[i];J[i][0]=gamma[a][k];J[i][1]=mod(t[a]*J[i][0]+(k?gamma[a][k-1]:0));}
      int pairs[4][4]={};for(int i=0;i<6;++i)for(int j=i+1;j<6;++j){
        auto &v=pairs[pos[i]][pos[j]];v=mod(v+cof[i][j]*mod(J[i][0]*J[j][1]-J[i][1]*J[j][0]));
      }
      for(int signs=0;signs<8;++signs){int val=0;for(int i=0;i<4;++i)for(int j=i;j<4;++j){
        int flip=((signs>>i)^(signs>>j))&1;val+=flip?-pairs[i][j]:pairs[i][j];
      }if(!mod(val))return false;}
    }
    return true;
  }
};
int main(){
  Rationals r,c;long long checked=0,skipped=0;int id;
  while(std::cin>>id){for(auto *arr:{&r,&c})for(auto &v:*arr)std::cin>>v;
    for(int i=0;i<4;++i)for(int j=i;j<4;++j){int p;std::cin>>p;if(!p){++skipped;continue;}
      if(p<0)continue;Four m{1,1,1,1};++m[i];++m[j];if(!K(p).obstruction(r,c,m)){std::cerr<<"rank obstruction failure "<<id<<" "<<i<<" "<<j<<" "<<p<<"\n";return 1;}++checked;}
  }
  std::cout<<checked<<" "<<skipped<<"\n";
}

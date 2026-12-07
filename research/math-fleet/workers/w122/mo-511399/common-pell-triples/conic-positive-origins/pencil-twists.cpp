#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>
using Z=mpz_class;
using U=uint64_t;
Z gcdZ(const Z&a,const Z&b){Z z;mpz_gcd(z.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return z;}
int mod(const Z&a,int p){return mpz_fdiv_ui(a.get_mpz_t(),p);}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 int M=std::atoi(argv[1]),X=std::atoi(argv[2]);assert(M>=1&&M<=1000&&X>0&&X<100000000);
 std::vector<int> ps;std::vector<std::vector<bool>> qr;
 for(int p=3;p<252;p+=2){bool ok=true;for(int q:ps){if(q*q>p)break;if(p%q==0){ok=false;break;}}if(!ok)continue;ps.push_back(p);std::vector<bool> f(p);for(int i=0;i<p;i++)f[i*i%p]=true;qr.push_back(f);}
 unsigned long aa,bb;Z cc;U shapes=0,models=0,survivors=0,marks=0,multi=0,maxMarks=0;
 std::vector<std::vector<U>> mask;for(int p:ps)mask.emplace_back(p);
 while(std::cin>>aa>>bb>>cc){shapes++;Z p0=cc*(bb-aa),q0=bb*(cc-aa),g0=gcdZ(p0,q0),p=p0/g0,q=q0/g0;
 for(int m=1;m<=M;m++)for(int n=m+1;n<=M;n++){
   if(std::gcd(m,n)!=1)continue;
   Z d=q*m-(q-p)*n;if(d<=0)break;
   Z C=p*m*n;Z gg=gcdZ(d,C),A=m*(d/gg),B=n*(d/gg);C/=gg;
   assert(A<B&&B<C&&gcdZ(A,gcdZ(B,C))==1&&p*B*(C-A)==q*C*(B-A));
   if(m==int(aa)&&n==int(bb))assert(A==aa&&B==bb&&C==cc);
   for(size_t i=0;i<ps.size();i++){
    int prime=ps[i],a=mod(A,prime),b=mod(B,prime),c=mod(C,prime);std::array<bool,252> row{};
    for(int r=0;r<prime;r++){int f=(1+a*r)%prime*((1+b*r)%prime)%prime*((1+c*r)%prime)%prime;row[r]=qr[i][f];}
    U v=0;for(int k=0;k<64;k++)if(row[k%prime])v|=U(1)<<k;
    for(int r=0;r<prime;r++){mask[i][r]=v;v=(v>>1)|(U(row[(r+64)%prime])<<63);}
   }
   models++;U count=0;
   for(int x=1;x<=X;x+=64){U v=~U(0);for(size_t j=0;j<ps.size()&&v;j++)v&=mask[j][x%ps[j]];
    while(v){int z=x+__builtin_ctzll(v);v&=v-1;if(z>X)continue;survivors++;
     Z F=(1+z*A)*(1+z*B)*(1+z*C);if(!mpz_perfect_square_p(F.get_mpz_t()))continue;Z y;mpz_sqrt(y.get_mpz_t(),F.get_mpz_t());assert(y*y==F);
     std::cout<<aa<<' '<<bb<<' '<<cc<<' '<<m<<' '<<n<<' '<<A<<' '<<B<<' '<<C<<' '<<z<<' '<<y<<'\n';count++;}
   }
   marks+=count;multi+=count>=2;maxMarks=std::max(maxMarks,count);
 }}
 std::cerr<<"shapes "<<shapes<<" M "<<M<<" xmax "<<X<<" models "<<models<<" positions "<<models*X<<" survivors "<<survivors<<" squares "<<marks<<" multiple "<<multi<<" max "<<maxMarks<<'\n';
}

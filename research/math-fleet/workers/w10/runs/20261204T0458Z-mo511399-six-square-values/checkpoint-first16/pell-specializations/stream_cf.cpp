#include <gmpxx.h>
#include <iostream>
#include <set>
#include <utility>
using Z=mpz_class;
Z sqrt_floor(const Z& a){Z r;mpz_sqrt(r.get_mpz_t(),a.get_mpz_t());return r;}
int main(){
 std::ios::sync_with_stdio(false);std::cin.tie(nullptr);Z b,c,xmax;int nk;
 if(!(std::cin>>b>>c>>xmax>>nk))return 2;
 Z L=b-1,umax=2*b*xmax+b+1;
 for(int i=0;i<nk;++i){
    Z k;unsigned long streams;std::cin>>k>>streams;
    Z D=b*k,h=sqrt_floor(D),vmax=sqrt_floor((umax*umax-L*L)/D);
    if(D==h*h)return 3;
    std::set<std::pair<Z,Z>> pairs;std::set<Z> xs;unsigned long terms=0;
    for(unsigned long r=0;r<streams;++r){
       Z g,M,z;std::cin>>g>>M>>z;
       if(!std::cin||(z*z-D)%M!=0||M*g*g!=L*L)return 4;
       Z vm=vmax/g,P=-z,Q=M,pa=0,qa=1,pb=1,qb=0;int sign=-1;
       for(;;){
          Z top=P+h+(Q<0?1:0),a;mpz_fdiv_q(a.get_mpz_t(),top.get_mpz_t(),Q.get_mpz_t());
          Z p=a*pb+pa,q=a*qb+qa;
          if(q>vm)break;
          Z nextP=a*Q-P,nextQ;
          Z n=D-nextP*nextP;
          mpz_divexact(nextQ.get_mpz_t(),n.get_mpz_t(),Q.get_mpz_t());
          if(nextQ==sign){
              Z u=M*p+z*q;
              if(u*u-D*q*q!=M)return 5;
              if(u>0&&g*u<=umax)pairs.insert({g*u,g*q});
          }
          P.swap(nextP);Q.swap(nextQ);pa.swap(pb);pb.swap(p);qa.swap(qb);qb.swap(q);
          sign=-sign;++terms;
       }
    }
    for(auto &pv:pairs){const Z&U=pv.first;const Z&V=pv.second;Z num=U-b-1,den=2*b;
       if(num<=0||num%den!=0||V%2!=0)continue;
       Z x=num/den,w=c*x+1;
       if(w%k!=0)continue;
       Z y2=w/k;
       if(!mpz_perfect_square_p(y2.get_mpz_t()))continue;
       Z F=(x+1)*(b*x+1)*w;
       if(!mpz_perfect_square_p(F.get_mpz_t()))return 6;
       xs.insert(x);
    }
    std::cout<<k<<' '<<streams<<' '<<terms<<' '<<pairs.size()<<' '<<xs.size();
    for(auto& v:xs)std::cout<<' '<<v;std::cout<<'\n';
 }
}

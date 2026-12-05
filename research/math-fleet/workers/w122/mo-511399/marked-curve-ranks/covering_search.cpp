#include <algorithm>
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using Z=mpz_class;
constexpr int primes[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47};
constexpr int wheel=3*5*7*11;
int mod(const Z& v,int p){return mpz_fdiv_ui(v.get_mpz_t(),p);}
int main(int argc,char**argv){
    if(argc!=3)return 2;const int s_max=std::atoi(argv[1]),q_max=std::atoi(argv[2]);Z a,b,c;int cos;
    std::array<Z,3> d;
    while(std::cin>>a>>b>>c>>cos>>d[0]>>d[1]>>d[2]){
        std::array<Z,3> e={-a*b,-a*c,-b*c};bool success=false;
        for(int i=0;i<3 && !success;++i){
            const int j=(i+1)%3,k=(i+2)%3;
            std::array<std::vector<char>,14> allow;
            for(int h=0;h<14;++h){
                int l=primes[h],di=mod(d[i],l),dj=mod(d[j],l),dk=mod(d[k],l),uj=mod(e[i]-e[j],l),uk=mod(e[i]-e[k],l);
                std::vector<bool> sq(l);for(int z=0;z<l;++z)sq[z*z%l]=true;allow[h].resize(l*l);
                for(int u=0;u<l;++u)for(int v=0;v<l;++v){
                    int m=(di*v*v)%l;
                    allow[h][u*l+v]=sq[dj*(uj*u*u+m)%l] && sq[dk*(uk*u*u+m)%l];
                }
            }
            for(int q=1;q<=q_max && !success;++q){
                std::array<int,14> off;for(int h=0;h<14;++h)off[h]=(q%primes[h])*primes[h];
                for(int r=0;r<wheel && !success;++r){
                    bool pass=true;
                    for(int h=0;h<4;++h)if(!allow[h][off[h]+r%primes[h]]){pass=false;break;}
                    if(!pass)continue;
                    for(int s=r?r:wheel;s<=s_max;s+=wheel){
                        bool ok=true;for(int h=4;h<14;++h)if(!allow[h][off[h]+s%primes[h]]){ok=false;break;}
                        if(!ok || std::gcd(s,q)!=1)continue;
                        Z m=d[i]*s*s;Z F=d[j]*((e[i]-e[j])*q*q+m),G=d[k]*((e[i]-e[k])*q*q+m);
                        if(F<=0 || G<=0 || !mpz_perfect_square_p(F.get_mpz_t()) || !mpz_perfect_square_p(G.get_mpz_t()))continue;
                        Z num=e[i]*q*q+m;Z y2=(num-e[0]*q*q)*(num-e[1]*q*q)*(num-e[2]*q*q);
                        if(y2<=0 || !mpz_perfect_square_p(y2.get_mpz_t()))std::abort();
                        std::cout<<"[["<<a<<","<<b<<","<<c<<"],"<<cos<<",["<<d[0]<<","<<d[1]<<","<<d[2]<<"],"
                                 <<i<<","<<s<<","<<q<<",\""<<num<<"\",\""<<sqrt(y2)<<"\"]\n";std::cout.flush();success=true;break;
                    }
                }
            }
        }
    }
}

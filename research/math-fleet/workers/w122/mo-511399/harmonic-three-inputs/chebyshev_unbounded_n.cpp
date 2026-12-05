#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <gmpxx.h>
using I=__int128_t;
using U=std::uint64_t;
mpz_class wide(I v){
    if(v<0)return -wide(-v);
    U limbs[2]={U(v),U(v>>64)};mpz_class z;
    mpz_import(z.get_mpz_t(),2,-1,sizeof(U),0,0,limbs);return z;
}
I step(I a,I b,I c){I p,v;if(__builtin_mul_overflow(a,b,&p)||__builtin_add_overflow(p,c,&v))std::abort();return v;}
I floor_div(I p,I q){I v=p/q;if(p%q&&((p<0)!=(q<0)))--v;return v;}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    U limit=std::stoull(argv[1]);if(!limit||limit>1000000000000ULL)return 2;
    U steps=0,accepted=0,ncount=0,norms=0,ntested=0;
    for(U ni=3;4*(I(ni)*ni-3)<21*I(limit);++ni){
        I n=ni,D=n*n-3,K0=n*(n*n-4);
        std::array<int,4> allowed{};int cnt=0;
        for(int a:{1,2,4,8})if(n*(n-2)%a==0&&(n*n-4)%a==0&&n*(n+2)%a==0)allowed[cnt++]=a;
        I Kmin=K0/allowed[cnt-1],Tmax=n+K0*limit,maxZ=Tmax/(n-1)+1;
        bool found=false;++ntested;
        for(I r=0;r<3;++r){if((r*r-D)%3)continue;
            I P=-r,Q=3,h0=0,h1=1,k0=1,k1=0;
            for(;;){
                I m=floor_div(P+n-1+(Q<0),Q);
                I h=step(m,h1,h0),k=step(m,k1,k0);if(k>maxZ)break;
                I T=step(3,h,r*k);++steps;
                if(T>n&&T<=Tmax&&(T-n)%Kmin==0){
                    mpz_class bigT=wide(T),bigK=wide(k),bigD=wide(D);
                    if(bigT*bigT-bigD*bigK*bigK==3){++norms;
                        for(int j=0;j<cnt;++j){
                            int a=allowed[j];I K=K0/a;if((T-n)%K)continue;
                            I b=(T-n)/K;if(b>limit||b<=0)continue;
                            std::cout<<ni<<" "<<a<<" "<<wide(b)<<" "<<bigK<<"\n";
                            ++accepted;found=true;
                        }
                    }
                }
                P=step(m,Q,-P);Q=step(-P,P,D)/Q;h0=h1;h1=h;k0=k1;k1=k;
            }
        }
        if(found)++ncount;
    }
    std::cerr<<"n tested "<<ntested<<", convergents "<<steps<<", norm-three candidates "<<norms
             <<", distinct n "<<ncount<<", raw tuples "<<accepted<<"\n";
}

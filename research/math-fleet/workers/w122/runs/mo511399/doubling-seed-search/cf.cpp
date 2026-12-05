#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <gmpxx.h>
using U=std::uint64_t;
using W=__uint128_t;
using Z=mpz_class;
int main(int argc,char**argv) {
    if(argc!=2) return 1;
    int digits=std::stoi(argv[1]);
    if(digits<1||digits>100000) return 2;
    Z V;
    mpz_ui_pow_ui(V.get_mpz_t(),10,digits);
    const Z cap=4*V+3;
    U x,d,e,classes=0,irr=0,steps=0,negativeUnit=0,progressions=0,known=0,hits=0;
    while(std::cin>>x>>d>>e){
        assert(x>0&&x<=1000000);
        ++classes;
        W D=W(x)*e;
        U h=U(std::sqrt((long double)D));
        while(W(h)*h>D)--h;
        while(W(h+1)*(h+1)<=D)++h;
        if(W(h)*h==D)continue;
        ++irr;
        U P=0,Q=x;
        Z pp=0,p=1,qq=1,q=0;
        bool even=true;
        for(;;){
            U a=(h+P)/Q;
            Z np=a*p+pp,nq=a*q+qq;
            if(np>cap)break;
            ++steps;
            U nextP=a*Q-P;
            W diff=D-W(nextP)*nextP;
            assert(W(nextP)*nextP<D && diff%Q==0 && diff/Q<=UINT64_MAX);
            U nextQ=U(diff/Q);
            if(even&&nextQ==1){
                ++negativeUnit;
                assert(e*nq*nq-x*np*np==1);
                if(np>=7&&mpz_fdiv_ui(np.get_mpz_t(),4)==3){
                    ++progressions;
                    Z v=(np-3)/4,L=4*x*(v+1)+1;
                    if(mpz_divisible_ui_p(L.get_mpz_t(),d)){
                        Z t2=L/d;
                        if(mpz_perfect_square_p(t2.get_mpz_t())){
                            if(v==x||4*v+1==x)++known;
                            else{
                                Z t,coef=Z(x+1)*d*e,s;
                                mpz_sqrt(t.get_mpz_t(),t2.get_mpz_t());
                                mpz_sqrt(s.get_mpz_t(),coef.get_mpz_t());
                                assert(s*s==coef);
                                Z y=t*nq*s;
                                assert(y*y==Z(x+1)*L*(1+x*np*np));
                                std::cout<<v<<' '<<x<<' '<<y<<'\n';
                                ++hits;
                            }
                        }
                    }
                }
            }
            P=nextP;Q=nextQ;even=!even;
            pp.swap(p);p.swap(np);qq.swap(q);q.swap(nq);
        }
    }
    std::cerr<<"digits="<<digits<<" classes="<<classes<<" irrational="<<irr
      <<" convergents="<<steps<<" norm="<<negativeUnit<<" correct_residue="<<progressions
      <<" universal="<<known<<" additional="<<hits<<'\n';
}

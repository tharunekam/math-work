// Exact GMP control on five explicitly constructed, large positive Pell indices.
#include <gmpxx.h>
#include <array>
#include <cassert>
#include <iostream>
using Z=mpz_class;
using Pair=std::array<Z,2>;
Pair mul(const Pair& a,const Pair& b){return {a[0]*b[0]+33*a[1]*b[1],a[0]*b[1]+a[1]*b[0]};}
Pair unit(unsigned n) {
    Pair a{1,0},b{1057,184};
    while(n){if(n%2)a=mul(a,b);n/=2;if(n)b=mul(b,b);}
    return a;
}
Pair point(int orbit,unsigned j){
    Pair z=mul(orbit?Pair{1574,274}:Pair{155,27},unit(j));
    assert((z[0]-23)%33==0);
    return {(z[0]-23)/33,z[1]};
}
std::array<Z,5> marks(const Pair& p){
    const Z& t=p[0]; const Z& s=p[1];
    return {t,4*t+1,(21*t+13-3*s)/2,(21*t+13+3*s)/2,
            (16*t*t+20*t+5)*(((144*t+276)*t+157)*t+24)};
}
int main(){
    std::cout<<"index\tseed_t\tverified_marks\tshared_input_bits\tshared_ordinate_bits\n";
    for(unsigned j:{64u,1956u,10000u,100000u}){
        Pair p=point(0,j),q=point(1,j);
        const auto a=marks(p),b=marks(q);
        assert(a[3]==b[2]);
        for(int o=0;o<2;++o){
            const auto& m=o?b:a; const Z& t=o?q[0]:p[0];
            Z B=12*t+7,C=(12*t+19)*t+8;
            std::size_t input_bits=0,ordinate_bits=0;
            for(int s=0;s<5;++s){
                const Z& x=m[s]; assert(x>0);for(int i=0;i<s;++i)assert(m[i]!=x);
                Z f=(x+1)*(B*x+1)*(C*x+1);
                Z y;mpz_sqrt(y.get_mpz_t(),f.get_mpz_t());assert(y*y==f);
                if(s==(o?2:3)){input_bits=mpz_sizeinbase(x.get_mpz_t(),2);ordinate_bits=mpz_sizeinbase(y.get_mpz_t(),2);}
            }
            std::cout<<j<<'\t'<<(o?47:4)<<"\t5\t"<<input_bits<<'\t'<<ordinate_bits<<std::endl;
        }
    }
}

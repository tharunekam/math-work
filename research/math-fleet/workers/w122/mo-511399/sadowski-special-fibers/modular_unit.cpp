#include <gmpxx.h>
#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
using Nat=std::uint64_t;
using Mat=std::array<mpz_class,4>;
const Mat id{1,0,0,1};
Mat product(const Mat &a,const Mat &b,const mpz_class &m) {
    Mat t{a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
          a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]};
    for(auto &v:t) if(v>=m)v%=m;
    return t;
}
class Accumulator {
    const mpz_class &mod;
    std::vector<Mat> stack;
    std::vector<bool> active;
    Mat block=id;
    mpz_class x,y;
    unsigned count=0;
    void flush() {
        Mat m=std::move(block);block=id;count=0;
        for(size_t i=0;i<=stack.size();i++) {
            if(i==stack.size()){stack.push_back(std::move(m));active.push_back(true);return;}
            if(!active[i]){stack[i]=std::move(m);active[i]=true;return;}
            m=product(stack[i],m,mod);active[i]=false;
        }
    }
public:
    explicit Accumulator(const mpz_class &m):mod(m){}
    void accept(Nat a) {
        mpz_mul_ui(x.get_mpz_t(),block[0].get_mpz_t(),a);x+=block[1];
        mpz_mul_ui(y.get_mpz_t(),block[2].get_mpz_t(),a);y+=block[3];
        swap(block[1],block[0]);swap(block[0],x);swap(block[3],block[2]);swap(block[2],y);
        if(++count==384)flush();
    }
    Mat finish() {
        if(count)flush();
        Mat r=id;
        for(size_t i=stack.size();i-->0;)if(active[i])r=product(r,stack[i],mod);
        return r;
    }
};
int main(){
    Nat D,h,period;unsigned mode;std::string hex;
    if(!(std::cin>>D>>h>>period>>mode>>hex))return 2;mpz_class m(hex,16);
    if(m<=1||h*h>=D||(__uint128_t)(h+1)*(h+1)<=D||mode>1||period==0)return 2;
    Accumulator acc(m);Nat p=mode?h:0,q=1,a=mode?2*h:h;
    for(Nat n=1;n<=period;n++) {
        acc.accept(a);p=a*q-p;
        if(p>h)return 3;
        Nat t=D-p*p;if(t%q)return 4;q=t/q;a=(p+h)/q;
        bool hit=mode?(p==h && q==1):(a==2*h);
        if(hit!=(n==period))return 5;
    }
    Mat t=acc.finish();mpz_class E,F;
    if(mode){E=(h*t[2]+t[3])%m;F=t[2];}
    else {E=t[0];F=t[2];}
    if(period%2){mpz_class e=(E*E+D*F*F)%m;F=2*E*F%m;E=e;}
    if((E*E-D*F*F-1)%m!=0)return 6;
    std::cout<<E.get_str(16)<<"\n"<<F.get_str(16)<<"\n";
}

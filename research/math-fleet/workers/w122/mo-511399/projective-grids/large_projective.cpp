// Exhaust the sole large three-input shape after the small-grid divisor enumeration.
// Each retained grid is rechecked with arbitrary-precision arithmetic.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <gmpxx.h>

using U = unsigned __int128;
using Z = mpz_class;
struct Ratio { U numerator,denominator; };

U natural(const char* input) {
    U value=0;
    for (const char* p=input;*p;++p) value=10*value+(*p-'0');
    return value;
}
Z exact(U value) {
    Z result;
    mpz_import(result.get_mpz_t(),1,-1,sizeof(U),0,0,&value);
    return result;
}
bool square(const Z& n) { return mpz_perfect_square_p(n.get_mpz_t()); }

int main(int argc,char** argv) {
    if (argc!=3) return 2;
    unsigned lower=std::stoul(argv[1]),upper=std::stoul(argv[2]);
    if(lower<1||lower>upper||upper>628460)return 2;
    const Z M("22466199759457357849"), N("22466164011505584484"), delta=M-N;
    const Ratio column[]={
        {natural("121434598423327"),natural("138782421759280")},
        {natural("36832181933412"),natural("294657515546875")}};
    const Ratio row[]={
        {natural("30512780332448"),natural("35747951773365")},
        {natural("148892643863419386517"),natural("1016702956396398747645")}};
    unsigned long total=0,candidates=0,integral=0,marked=0;
    for (unsigned a=1;a<=upper;++a) {
        for (unsigned x=(lower+a-1)/a;x<=upper/a;++x) {
            unsigned ax=a*x;
            U A=1+ax;
            for (unsigned reverse=0;reverse<2;++reverse) {
                Ratio r=column[reverse],s=row[reverse];
                U jmax=(r.numerator*A-1)/((r.denominator-r.numerator)*x);
                U imax=(s.numerator*A-1)/((s.denominator-s.numerator)*a);
                bool transpose=imax<jmax;
                unsigned c0=a,y0=x;
                if(transpose){std::swap(r,s);std::swap(c0,y0);std::swap(jmax,imax);}
                total+=static_cast<unsigned long>(jmax);
                U numerator=r.denominator*A;
                U denominator=r.numerator*A;
                U decrement=(r.denominator-r.numerator)*y0;
                for(U j=1;j<=jmax;++j){
                    denominator-=decrement;
                    U top=numerator*j;
                    if(top%denominator)continue;
                    ++candidates;
                    Z first=c0,second=y0,b=first+exact(top/denominator);
                    Z K=N-delta*ax,outerDen=K*b-M*first;
                    if(outerDen<=0)continue;
                    Z outerNum=M*second*b-N*ax+delta;
                    if(!mpz_divisible_p(outerNum.get_mpz_t(),outerDen.get_mpz_t()))continue;
                    Z y=outerNum/outerDen;
                    if(y<=second)continue;
                    Z sh=exact(s.numerator),st=exact(s.denominator),otherDiff=y-second;
                    Z midTop=sh*otherDiff*exact(A);
                    Z midBottom=st*exact(A)+(st-sh)*first*otherDiff;
                    if(!mpz_divisible_p(midTop.get_mpz_t(),midBottom.get_mpz_t()))continue;
                    Z mid1=first+exact(j),mid2=second+midTop/midBottom;
                    if(!(first<mid1&&mid1<b&&second<mid2&&mid2<y))continue;
                    ++integral;
                    std::array<Z,3> coefficients{first,mid1,b},heights{second,mid2,y};
                    if(transpose)std::swap(coefficients,heights);
                    bool valid=true;
                    for(const auto& h:heights){
                        Z product=1;
                        for(const auto& c:coefficients)product*=1+c*h;
                        if(!square(product)){valid=false;break;}
                    }
                    if(!valid)continue;
                    ++marked;
                    std::cout<<"hit "<<reverse;
                    for(const auto& c:coefficients)std::cout<<" "<<c;
                    for(const auto& h:heights)std::cout<<" "<<h;
                    std::cout<<"\n";
                }
            }
        }
    }
    std::cout<<"range "<<lower<<" "<<upper<<" divisions "<<total<<" integral-first "<<candidates
             <<" integral-grid "<<integral<<" marked "<<marked<<"\n";
}

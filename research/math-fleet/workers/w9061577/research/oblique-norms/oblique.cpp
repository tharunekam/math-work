// Search bounded binary-cubic norms against the original 3-pyramidal equality.
// Build: g++ -std=c++17 -O3 -Wall -Wextra oblique.cpp -lgmpxx -lgmp -o oblique
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using I = __int128_t;
using L = std::int64_t;
using U = std::uint64_t;

std::string decimal(I n) {
    if (n < 0) return "-" + decimal(-n);
    std::string s;
    do { s += static_cast<char>('0' + n % 10); n /= 10; } while (n);
    std::reverse(s.begin(), s.end());
    return s;
}
I positive(const char* p) {
    I n=0;
    if (!*p) throw std::invalid_argument("missing number");
    for (; *p; ++p) {
        if (*p<'0' || *p>'9' || n >= (I(1)<<120)/10) throw std::invalid_argument("positive integer out of range");
        n=10*n+(*p-'0');
    }
    return n;
}
L integer(const char* p) {
    L x=0;
    const char* q=p+std::char_traits<char>::length(p);
    const auto f=std::from_chars(p,q,x);
    if (f.ec!=std::errc() || f.ptr!=q) throw std::invalid_argument("invalid integer");
    return x;
}
L residue(I x,L m) { L y=static_cast<L>(x%m); return y<0?y+m:y; }
L inverse(L x,L m) {
    L a=residue(x,m), b=m, u=1, v=0;
    while (b) {
        const L q=a/b,rem=a%b,c=u-q*v;
        a=b;b=rem;u=v;v=c;
    }
    return a==1 ? residue(u,m) : -1;
}
struct Filter {
    L p;
    std::array<bool,81> square{};
    explicit Filter(L m) : p(m) {
        for (L i=0;i<p;i++) square[i*i%p]=true;
    }
    bool possible(L a,L b,L d,I e,I j) const {
        const L A=a%p,B=b%p,D=d%p,J=static_cast<L>(j%p);
        const L a2=A*A%p,d2=D*D%p,d3=D*d2%p;
        const L scaled=-static_cast<L>(e%p)+2*d3+A*d2-3*A*(B*B%p)-3*a2*B*J-(a2*A+2*d3)*(J*J%p);
        return square[residue(6*d3*(scaled%p),p)];
    }
};
int main(int argc,char** argv) try {
    const bool smooth=argc==13 && std::string(argv[1])=="--smooth";
    if (!smooth && argc!=10) throw std::invalid_argument("n dLo dHi centerNumer centerDen bRadius eMax minAbsJ maxAbsJ; or --smooth n dLo dHi centerNumer centerDen bRadius primeBound minAbsJ maxAbsJ minAbsE maxAbsE");
    if (smooth) argv++;
    const L n=integer(argv[1]), lo=integer(argv[2]),hi=integer(argv[3]),cn=integer(argv[4]),cd=integer(argv[5]),
        rad=integer(argv[6]),em=integer(argv[7]);
    const I jlo=positive(argv[8]),jhi=positive(argv[9]);
    const I emin=smooth?positive(argv[10]):1, emax=smooth?positive(argv[11]):em;
    if (n<1 || n>1000000 || lo<1 || hi<lo || hi>10000000000LL || cd<1 || rad<0 || rad>1000000 ||
        em<1 || em>(smooth?100000:8192) || emin<1 || emin>emax || jlo>jhi || (I(cn)<0?-I(cn):I(cn))*hi/cd+rad>200000000000LL) throw std::invalid_argument("bounds");
    const L N=24*n;
    const std::array<L,20> prime={5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79};
    std::vector<Filter> filters;
    for (L p:prime) filters.emplace_back(p);
    std::vector<std::vector<L>> roots(em+1);
    std::vector<bool> primeDivisor(em+1,true);
    primeDivisor[0]=primeDivisor[1]=false;
    for(L p=2;p*p<=em;p++) if(primeDivisor[p]) for(L j=p*p;j<=em;j+=p) primeDivisor[j]=false;
    std::vector<L> relevant;
    for (L e=1;e<=em;e++) {
        if(smooth && !primeDivisor[e])continue;
        for (L t=0;t<e;t++) if (residue((t*t%e)*t-t-N,e)==0) roots[e].push_back(t);
        if(!roots[e].empty()) relevant.push_back(e);
    }
    U norms=0,cases=0,odd=0,exact=0,hits=0;
    auto check=[&](L d,L b,L v,I H,I e){
        if (H%e) throw std::logic_error("bad norm progression");
        norms++;
        const I J0=H/e,absj=J0<0?-J0:J0;
        if (absj<jlo || absj>jhi) return;
        for (L sign:{L(1),L(-1)}) {
            const I J=sign*J0; const I E=sign*e;
            const L ar=residue(-I(residue(E,d))*v,d);cases++;
            for(L a=ar-2*d;a<=-d;a+=d) {
                if (residue(I(a)*static_cast<L>(J%(2*d))+b,2*d)!=d) continue;
                odd++;
                if (std::any_of(filters.begin(),filters.end(),[&](const Filter& f){return !f.possible(a,b,d,E,J);} )) continue;
                exact++;
                const mpz_class jp(decimal(J)),zp=(mpz_class(a)*jp+b)/d;
                if (mpz_class(d)*zp!=mpz_class(a)*jp+b) throw std::logic_error("nonintegral z");
                const mpz_class q=N-(zp*zp*zp-zp)-2*jp*(jp*jp-1),den=6*jp;
                if (!mpz_divisible_p(q.get_mpz_t(),den.get_mpz_t())) continue;
                const mpz_class sq=q/den;
                if (sq<0 || !mpz_perfect_square_p(sq.get_mpz_t())) continue;
                mpz_class r;
                mpz_sqrt(r.get_mpz_t(),sq.get_mpz_t());
                const std::array<mpz_class,3> raw={mpz_class(jp+r),mpz_class(jp-r),zp};
                if (std::any_of(raw.begin(),raw.end(),[](const mpz_class& x){return !mpz_odd_p(x.get_mpz_t());})) continue;
                mpz_class sum=0;
                std::array<mpz_class,3> V;
                for (int i=0;i<3;i++){V[i]=(raw[i]-1)/2;sum+=V[i]*(V[i]+1)*(2*V[i]+1)/6;}
                if (sum!=n) throw std::logic_error("invalid original equality");
                hits++;
                std::cout<<"WITNESS "<<n<<" "<<d<<" "<<b<<" "<<decimal(E)<<" "<<a<<" "<<V[0]<<" "<<V[1]<<" "<<V[2]<<"\n";
            }
        }
    
    };
    for (L d=lo;d<=hi;d++) {
        const L center=static_cast<L>(I(cn)*d/cd), l=center-rad,h=center+rad;
        std::vector<L> isq(2*rad+1);
        for (L b=l;b<=h;b++) {
            const L z=inverse(b,d);
            isq[b-l]=z<0?-1:residue(I(z)*z,d);
        }
        const I dd=I(d)*d,dc=dd*d;
        if (smooth) {
            const std::size_t count=isq.size();
            std::vector<I> norm(count),rem(count);
            std::vector<std::vector<std::pair<L,unsigned>>> factors(count);
            for(L b=l;b<=h;b++) {
                const I H=I(b)*b*b-I(b)*dd-I(N)*dc;
                norm[b-l]=H;rem[b-l]=H<0?-H:H;
            }
            for(L p:relevant) {
                if(d%p==0)continue;
                for(L t:roots[p])for(L b=l+residue(t*d-l,p);b<=h;b+=p) {
                    const auto i=static_cast<std::size_t>(b-l);
                    if(isq[i]<0 || !rem[i])continue;
                    unsigned power=0;
                    while(rem[i]%p==0) {rem[i]/=p;power++;}
                    if(!power)throw std::logic_error("sieve divisor missing");
                    factors[i].emplace_back(p,power);
                }
            }
            std::vector<I> divisors;
            for(std::size_t i=0;i<count;i++) {
                if(isq[i]<0 || !norm[i])continue;
                divisors.clear();divisors.push_back(1);
                for(const auto& [p,exp]:factors[i]) {
                    const auto initial=divisors.size();
                    I power=1;
                    for(unsigned a=1;a<=exp;a++) {
                        power*=p;
                        for(std::size_t k=0;k<initial;k++){
                            const I value=divisors[k]*power;
                            if(value<=emax)divisors.push_back(value);
                        }
                    }
                }
                for(I value:divisors) {
                    if(value>=emin)check(d,l+static_cast<L>(i),isq[i],norm[i],value);
                    const I comp=value*rem[i];
                    if(rem[i]>1 && emin<=comp && comp<=emax)check(d,l+static_cast<L>(i),isq[i],norm[i],comp);
                }
            }
            continue;
        }
        for (L e:relevant) {
            if (std::gcd(e,d)!=1) continue;
            for (L t:roots[e]) for (L b=l+residue(t*d-l,e);b<=h;b+=e) {
                const L v=isq[b-l];
                if (v<0) continue;
                const I H=I(b)*b*b-I(b)*dd-I(N)*dc;
                if (!H) continue;
                check(d,b,v,H,e);
            }
        }
    }
    std::cout<<"{\"n\":"<<n<<",\"dLo\":"<<lo<<",\"dHi\":"<<hi<<",\"centerNumer\":"<<cn<<",\"centerDen\":"<<cd
      <<",\"bRadius\":"<<rad<<",\"eMax\":"<<em<<",\"minAbsJ\":\""<<decimal(jlo)<<"\",\"maxAbsJ\":\""<<decimal(jhi)
      <<"\",\"smoothMode\":"<<(smooth?"true":"false")<<",\"minQuotient\":\""<<decimal(emin)<<"\",\"maxQuotient\":\""<<decimal(emax)
      <<"\",\"coprimeNorms\":"<<norms<<",\"heightCases\":"<<cases<<",\"oddZ\":"<<odd<<",\"exact\":"<<exact<<",\"witnesses\":"<<hits<<"}\n";
} catch (const std::exception& e) {std::cerr<<e.what()<<"\n";return 2;}

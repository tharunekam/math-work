// Enumerate primitive Pythagorean directions subject to a list of rational ratios.
#include <array>
#include <algorithm>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>
using u64=std::uint64_t;
constexpr std::array<int,12> ps={31,37,41,43,47,53,59,61,67,71,73,79};
struct Ratio {int id;mpz_class a,b;};
struct Filter {int p;std::vector<int> inverse;std::vector<u64> masks;};
void run(const std::vector<Ratio>& rr,int H){
    std::array<Filter,12> filters;
    for(std::size_t j=0;j<ps.size();++j){
        const int p=ps[j];auto& x=filters[j];x.p=p;x.inverse.assign(p,0);x.masks.assign(p+1,0);x.inverse[1]=1;
        for(int i=2;i<p;++i)x.inverse[i]=p-p/i*x.inverse[p%i]%p;
        std::vector<bool> qr(p);for(int i=0;i<p;++i)qr[i*i%p]=true;
        for(std::size_t k=0;k<rr.size();++k){
            int a=mpz_fdiv_ui(rr[k].a.get_mpz_t(),p),b=mpz_fdiv_ui(rr[k].b.get_mpz_t(),p);
            for(int t=0;t<p;++t)if(qr[((a*t%p)*(a*t%p)+b*b)%p])x.masks[t]|=1ULL<<k;
            x.masks[p]|=1ULL<<k;
        }
    }
    u64 directions=0,survived=0,success=0;
    const auto test=[&](u64 num,u64 den){
        ++directions;u64 bits=~0ULL;
        for(std::size_t j=0;j<ps.size()&&bits;++j){
            auto& x=filters[j];const int v=den%x.p;
            bits&=x.masks[v?num%x.p*x.inverse[v]%x.p:x.p];
        }
        while(bits){const int k=__builtin_ctzll(bits);bits&=bits-1;++survived;
            const mpz_class A=rr[k].a*num,B=rr[k].b*den,N=A*A+B*B;
            if(mpz_perfect_square_p(N.get_mpz_t())){
                ++success;std::cout<<"point "<<rr[k].id<<" "<<num<<" "<<den<<"\n";
            }
        }
    };
    for(int m=2;m<=H;++m)for(int n=1+(m%2);n<m;n+=2)if(std::gcd(m,n)==1){
        const u64 a=u64(m)*m-u64(n)*n,b=2ULL*m*n;
        test(a,b);test(b,a);
    }
    std::cout<<"block "<<rr.front().id<<" "<<rr.size()<<" "<<directions<<" "<<survived<<" "<<success<<std::endl;
}
int main(int argc,char**argv){
    if(argc!=2)return 2;int H=std::stoi(argv[1]);if(H<2||H>1000000)return 3;
    std::vector<Ratio> all;Ratio r;while(std::cin>>r.id>>r.a>>r.b){
        if(r.a<=0||r.b<=0||r.a==r.b)return 4;all.push_back(r);
    }
    for(std::size_t i=0;i<all.size();i+=64)
        run(std::vector<Ratio>(all.begin()+i,all.begin()+std::min(i+64,all.size())),H);
}

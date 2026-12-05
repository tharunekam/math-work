#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <vector>
using Z=mpz_class;
using U=std::uint64_t;
constexpr int primes[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
constexpr int np=sizeof(primes)/sizeof(*primes);
Z gcdZ(const Z& a,const Z& b){Z c;mpz_gcd(c.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return c;}
struct Table{
    unsigned p;std::vector<U> mask;
    explicit Table(unsigned mod):p(mod),mask(p*p*p){
        std::vector<bool> qr(p);for(unsigned w=0;w<p;++w)qr[w*w%p]=true;
        for(unsigned a=0;a<p;++a)for(unsigned b=a;b<p;++b)for(unsigned c=b;c<p;++c){
            U bits=0;for(unsigned x=0;x<p;++x)if(qr[(1+a*x)%p*((1+b*x)%p)%p*((1+c*x)%p)%p])bits|=U(1)<<x;
            mask[(a*p+b)*p+c]=bits;
        }
    }
    U get(const std::array<Z,3>& slopes) const{
        std::array<unsigned,3>d;for(int i=0;i<3;++i)d[i]=mpz_fdiv_ui(slopes[i].get_mpz_t(),p);
        std::sort(d.begin(),d.end());return mask[(d[0]*p+d[1])*p+d[2]];
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;const unsigned bound=std::stoul(argv[1]);std::vector<Table> tables;for(auto p:primes)tables.emplace_back(p);
    std::array<Z,3>s;unsigned n,models=0;U checks=0;std::map<unsigned,unsigned> histogram;
    while(std::cin>>s[0]>>s[1]>>s[2]>>n){
        std::vector<Z> special(n),marks;for(auto&x:special)std::cin>>x;
        auto test=[&](const Z&x){Z f=(1+s[0]*x)*(1+s[1]*x)*(1+s[2]*x);++checks;if(mpz_perfect_square_p(f.get_mpz_t()))marks.push_back(x);};
        std::array<U,np> masks;for(int j=0;j<np;++j)masks[j]=tables[j].get(s);
        for(unsigned v=1;v<=105;++v){
            if(!(masks[0]>>(v%3)&masks[1]>>(v%5)&masks[2]>>(v%7)&1))continue;
            for(unsigned x=v;x<=bound;x+=105){
                bool possible=true;for(int j=3;j<np;++j){if(!(masks[j]>>(x%primes[j])&1)){possible=false;break;}}
                if(possible)test(Z(x));
            }
        }
        for(auto &x:special)if(x>bound)test(x);
        std::sort(marks.begin(),marks.end());marks.erase(std::unique(marks.begin(),marks.end()),marks.end());++models;++histogram[marks.size()];
        std::cout<<"[["<<s[0]<<","<<s[1]<<","<<s[2]<<"],[";bool comma=false;for(auto&x:marks){if(comma)std::cout<<",";std::cout<<x;comma=true;}std::cout<<"]]\n";
    }
    std::cerr<<models<<" models, "<<checks<<" exact tests, mark count histogram";for(auto [n,h]:histogram)std::cerr<<" "<<n<<":"<<h;std::cerr<<"\n";
}

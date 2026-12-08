// Search rational abscissas m/q^2 on all ten triple elliptic quotients.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>

using S64=std::int64_t;
using U64=std::uint64_t;
using Labels=std::array<std::pair<S64,S64>,5>;
struct PrimeTable { int p; std::vector<unsigned short> accepted; };
const std::array<std::array<int,3>,10> triples{{{0,1,2},{0,1,3},{0,1,4},{0,2,3},{0,2,4},
    {0,3,4},{1,2,3},{1,2,4},{1,3,4},{2,3,4}}};
const std::array<int,22> primes{401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541};

int residue(S64 value,int p) { int v=int(value%p);return v>=0 ? v : v+p; }
int inverse(int x,int p) {
    int answer=1,exponent=p-2;
    for(;exponent;exponent/=2,x=x*x%p) if(exponent%2)answer=answer*x%p;
    return answer;
}

std::vector<PrimeTable> filters(const Labels& labels) {
    std::vector<PrimeTable> all;
    for(int p:primes) {
        PrimeTable t{p,std::vector<unsigned short>(p)};
        std::vector<int> symbol(p,-1);symbol[0]=0;
        for(int x=1;x<p;++x)symbol[x*x%p]=1;
        std::array<int,5> c;
        for(int j=0;j<5;++j) c[j]=residue(labels[j].first,p)*inverse(residue(labels[j].second,p),p)%p;
        for(int x=0;x<p;++x)for(int k=0;k<10;++k) {
            int qr=1;
            for(int j:triples[k]) {
                if(labels[j].second%p==0){qr=0;break;}
                qr*=symbol[(x+c[j])%p];
            }
            if(qr>=0)t.accepted[x]|=static_cast<unsigned short>(1u<<k);
        }
        all.push_back(t);
    }
    return all;
}

int main(int argc,char** argv) {
    if(argc!=3) return 2;
    const int limit=std::stoi(argv[1]),maxq=std::stoi(argv[2]);
    if(limit<1||limit>1000000||maxq<1||maxq>100) return 3;
    int id;
    while(std::cin>>id) {
        Labels labels;
        for(auto& c:labels)if(!(std::cin>>c.first>>c.second))return 4;
        auto all=filters(labels);
        U64 rationalInputs=0,modularSurvivors=0,singular=0,positive=0;
        for(int q=1;q<=maxq;++q) {
            const S64 qq=S64(q)*q;
            std::vector<std::vector<unsigned short>> scaled;
            for(const auto& t:all) {
                int inv=inverse(int(qq%t.p),t.p);
                std::vector<unsigned short> row(t.p);
                for(int x=0;x<t.p;++x) row[x]=t.accepted[x*inv%t.p];
                scaled.push_back(row);
            }
            for(int m=-limit;m<=limit;++m) {
                if(std::gcd(std::abs(m),q)!=1)continue;
                ++rationalInputs;
                unsigned mask=1023u;
                for(std::size_t j=0;j<all.size()&&mask;++j)
                    mask&=scaled[j][residue(m,all[j].p)];
                while(mask) {
                    int k=std::countr_zero(mask);mask&=mask-1;
                    ++modularSurvivors;
                    mpz_class squareTest=1;
                    for(int j:triples[k]) {
                        const mpz_class a(labels[j].first),b(labels[j].second);
                        squareTest*=(m*b+a*qq)*b;
                    }
                    if(squareTest==0){++singular;continue;}
                    if(squareTest<0||!mpz_perfect_square_p(squareTest.get_mpz_t())) continue;
                    ++positive;
                    std::cout<<"point "<<id<<' '<<k<<' '<<m<<' '<<q<<'\n';
                }
            }
        }
        std::cout<<"seed "<<id<<' '<<rationalInputs<<' '<<modularSurvivors<<' '<<singular<<' '<<positive<<'\n';
    }
}

// Screen two-coordinate alternatives for supplied pairs on which both individual axes failed.
#include <gmpxx.h>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using Int = mpz_class;
std::set<int> failed_axes(const char* path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("missing axis file");
    std::set<int> ids;
    int i,k,tries; Int d,p;
    while(in>>i>>k>>d>>p>>tries) if(!k) ids.insert(i);
    return ids;
}
int main(int argc,char** argv) {
    if(argc!=7) { std::cerr<<"root ordinary-axis squared-axis start-pair pair-count output\n"; return 2; }
    Int m(argv[1]),square=m*m;
    const auto ordinary=failed_axes(argv[2]),squared=failed_axes(argv[3]);
    const int first=std::stoi(argv[4]),count=std::stoi(argv[5]);
    if(first<0||count<1) throw std::runtime_error("invalid range");
    std::ofstream out(argv[6]); if(!out)throw std::runtime_error("cannot open output");
    std::vector<Int> f{0,1};
    while(f.back()<=square+2*m)f.push_back(f[f.size()-1]+f[f.size()-2]);
    std::vector<Int> y;for(const auto& v:f)y.push_back(v*v);
    std::vector<int> primes;
    for(int n=3;n<=3500;n+=2){
        bool prime=true;for(int p:primes){if(p*p>n)break;if(n%p==0){prime=false;break;}}
        if(prime)primes.push_back(n);
    }
    std::vector<std::vector<unsigned short>> mods(f.size(),std::vector<unsigned short>(primes.size()));
    for(size_t s=2;s<f.size();++s)for(size_t a=0;a<primes.size();++a)
        mods[s][a]=mpz_fdiv_ui(f[s].get_mpz_t(),primes[a]);
    // The coprime stride gives an exact permutation of the complete ordinary range.
    int top=2;while(f[top+1]<=square/2)++top;
    const int length=top-1;int stride=997;
    while(std::gcd(stride,length)!=1)++stride;
    int index=0,found=0;
    std::set<Int> seen;
    for(int j:squared)for(int i:ordinary){
        Int u=f[i]+y[j],target=square+u;
        if(u>2*m||(!mpz_odd_p(f[i].get_mpz_t())&&!mpz_odd_p(f[j].get_mpz_t()))||!seen.insert(u).second)continue;
        if(index++<first)continue;
        if(index>first+count){std::cout<<"processed "<<count<<" screened "<<found<<std::endl; return 0;}
        const int id=index-1;bool ok=false;int tests=0;
        for(int distance=1;distance<=int(f.size())&&!ok;++distance){
            for(int t:{j+distance,j-distance}){
                if(t<2||t>=int(f.size())||y[t]>square/2)continue;
                Int base=target-y[t];
                std::vector<int> reject;for(auto p:primes)reject.push_back(mpz_fdiv_ui(base.get_mpz_t(),p));
                int slot=(i-2+distance*17)%length;
                for(int step=0;step<length;step++,slot=(slot+stride)%length){
                    const int s=2+slot;
                    if(s==i)continue;
                    if(((mpz_odd_p(f[s].get_mpz_t())+mpz_odd_p(f[t].get_mpz_t()))%2)!=mpz_odd_p(u.get_mpz_t()))continue;
                    if(!mpz_odd_p(f[s].get_mpz_t())&&!mpz_odd_p(f[t].get_mpz_t()))continue;
                    size_t a=0;while(a<primes.size()&&reject[a]!=mods[s][a])++a;
                    if(a<primes.size())continue;
                    Int candidate=base-f[s];if(candidate<=2||candidate==square||!mpz_odd_p(candidate.get_mpz_t()))continue;
                    ++tests;if(!mpz_probab_prime_p(candidate.get_mpz_t(),32))continue;
                    if(candidate+f[s]+y[t]!=square+u||t==j||s==i)throw std::runtime_error("incorrect original witness");
                    out<<id<<' '<<i<<' '<<j<<' '<<s<<' '<<t<<' '<<u<<' '<<candidate<<' '<<tests<<'\n'<<std::flush;
                    ++found;ok=true;break;
                }
                if(ok)break;
            }
        }
        if(!ok){out<<id<<' '<<i<<' '<<j<<" 0 0 "<<u<<" 0 "<<tests<<'\n'<<std::flush;}
    }
    std::cout<<"exhausted input at "<<index<<" screened "<<found<<std::endl;
}

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using U=std::uint64_t;
using Wide=unsigned __int128;

U power(U a,U e,U n) {
    U result=1;
    for (;e;e>>=1) {
        if (e&1) result=Wide(result)*a%n;
        a=Wide(a)*a%n;
    }
    return result;
}

bool prime(U n) {
    if (n<2) return false;
    for(U p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47})
        if(n%p==0)return n==p;
    U d=n-1;
    unsigned s=0;
    while(!(d&1)){d>>=1;++s;}
    for(U a:std::array<U,7>{2,325,9375,28178,450775,9780504,1795265022}) {
        if(a%n==0) continue;
        U x=power(a%n,d,n);
        if(x==1 || x==n-1) continue;
        bool passed=false;
        for(unsigned j=1;j<s;++j){
            x=Wide(x)*x%n;
            if(x==n-1){passed=true;break;}
        }
        if(!passed)return false;
    }
    return true;
}

int main(int argc,char**argv) {
    if(argc!=5)return 2;
    std::ifstream input(argv[1]);
    const unsigned parity=std::stoul(argv[2]);
    const U lower=std::stoull(argv[3]),upper=std::stoull(argv[4]);
    if(!input || parity>1 || lower<5 || upper<lower ||
       upper>9000000000000000000ULL)return 2;
    std::vector<U> fib{1,2};
    while(Wide(fib.back())+fib[fib.size()-2]<=upper)
        fib.push_back(fib.back()+fib[fib.size()-2]);
    std::set<U> shifts;
    for(U a:fib)for(U b:fib){
        const Wide u=Wide(a)+Wide(b)*b;
        if(u<=upper-3 && ((a|b)&1) && (U(u)&1)!=parity)shifts.insert(U(u));
    }
    std::set<U> tested;
    unsigned minimum=std::numeric_limits<unsigned>::max();
    U winner=0,D,M,r;
    unsigned input_parity,k;
    while(input>>D>>input_parity>>M>>r>>k) {
        std::vector<U> wheel(k);
        U product=2;
        for(auto& q:wheel){if(!(input>>q)||!prime(q)||std::gcd(product,q)!=1)return 2;product*=q;}
        if(product!=M || r>=M || (r&1)!=input_parity)return 2;
        if(input_parity!=parity) continue;
        std::vector<U> survivors;
        for(U u:shifts)if(std::gcd((r+M-u%M)%M,M)==1)survivors.push_back(u);
        const U first=lower<=r?r:r+U((Wide(lower-r)+M-1)/M)*M;
        for(U n=first;n<=upper;){
            if(tested.insert(n).second){
                unsigned found=0;
                for(U q:wheel)if(n>=q && shifts.contains(n-q))++found;
                for(U u:survivors){
                    if(u>n-3||found>=minimum)break;
                    found+=prime(n-u);
                }
                if(found<minimum){
                    winner=n;minimum=found;
                    std::cout<<"minimum "<<n<<" "<<found<<" "<<tested.size()<<'\n'<<std::flush;
                    if(!found)return 1;
                }
            }
            if(upper-n<M)break;
            n+=M;
        }
    }
    if(!input.eof()||tested.empty())return 2;
    std::cout<<"summary "<<parity<<" "<<lower<<" "<<upper<<" "<<tested.size()
             <<" "<<winner<<" "<<minimum<<'\n';
}

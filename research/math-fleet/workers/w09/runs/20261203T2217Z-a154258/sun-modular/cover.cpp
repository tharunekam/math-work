#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=uint64_t;
struct Check {
    unsigned goal;
    std::vector<unsigned> primes;
    std::vector<std::vector<unsigned char>> residues;
    U calls=0,budget;
    unsigned depth=0;
    bool establish(const std::vector<unsigned>& keep,const std::vector<unsigned>& remaining,unsigned h) {
        if(++calls>=budget)throw std::runtime_error("budget exhausted");
        if(keep.size()<goal) return false;
        depth=std::max(depth,h);
        const int target=int(keep.size()-goal)+1;
        unsigned maxsum=0;
        using Fiber=std::array<unsigned,160>;
        std::array<Fiber,32> freq;
        std::array<unsigned,32> maxf{};
        for(auto q:remaining){
            std::fill_n(freq[q].begin(),primes[q],0U);
            for(auto j:keep)++freq[q][residues[q][j]];
            maxf[q]=*std::max_element(freq[q].begin(),freq[q].begin()+primes[q]);
            maxsum+=maxf[q];
        }
        if(int(maxsum)<target)return true;
        unsigned best=remaining[0],min_branches=10000;
        for(auto q:remaining){
            unsigned branches=0;
            for(unsigned v=0;v<primes[q];++v)
                if(freq[q][v]&&int(maxsum-maxf[q]+freq[q][v])>=target)++branches;
            if(branches<min_branches){best=q; min_branches=branches;}
        }
        std::vector<unsigned> rest,child;rest.reserve(remaining.size());child.reserve(keep.size());
        for(auto q:remaining)if(q!=best)rest.push_back(q);
        for(unsigned v=0;v<primes[best];++v){
            if(!freq[best][v]||int(maxsum-maxf[best]+freq[best][v])<target)continue;
            child.clear();for(auto j:keep)if(residues[best][j]!=v)child.push_back(j);
            if(!establish(child,rest,h+1))return false;
        }
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    std::ifstream in(argv[1]);std::vector<U> shifts; U x;while(in>>x)shifts.push_back(x);
    unsigned largest=std::stoul(argv[2]);
    if(largest>149||shifts.empty())return 2;
    Check c;c.goal=std::stoul(argv[3]);c.budget=std::stoull(argv[4]);
    for(unsigned p=19;p<=largest;p+=2){bool ok=true;for(unsigned q=2;q*q<=p;++q)if(p%q==0)ok=false;if(ok)c.primes.push_back(p);}
    constexpr int M=255255;
    std::vector<bool> unit(M);for(int i=0;i<M;++i)unit[i]=std::gcd(M,i)==1;
    std::vector<unsigned> base(shifts.size());for(unsigned i=0;i<shifts.size();++i)base[i]=shifts[i]%M;
    std::vector<unsigned> inds;
    for(unsigned q=0;q<c.primes.size();++q){inds.push_back(q);std::vector<unsigned char> row;for(auto s:shifts)row.push_back(s%c.primes[q]);c.residues.push_back(std::move(row));}
    unsigned count=0;
    try{
        for(int r=0;r<M;++r){
            std::vector<unsigned> keep;
            for(unsigned a=0;a<shifts.size();++a){int k=r-static_cast<int>(base[a]);if(k<0)k+=M;if(unit[k])keep.push_back(a);}
            if(!c.establish(keep,inds,0))break;
            ++count;
        }
    }catch(const std::runtime_error& e){std::cerr<<e.what()<<'\n';}
    std::cout<<"{\"mod_3_to_17\":"<<M<<",\"base_residues_certified\":"<<count<<",\"calls\":"<<c.calls
     <<",\"deepest_branch\":"<<c.depth<<",\"max_prime\":"<<largest<<",\"survivors_guaranteed\":"<<c.goal<<",\"complete\":"<<(count==M?"true":"false")<<"}\n";
    return count==M?0:1;
}

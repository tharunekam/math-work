// Independent divisor-sieve replay using rows of fixed dyadic exponent.
#include <bit>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

// Compute ceil(log2(53^v)) from the exact base-2^32 digits of 53^v.
std::vector<int> fifty_three_heights(int bits) {
    std::vector<int> heights{0};
    std::vector<std::uint32_t> digits{1};
    for (;;) {
        std::uint64_t carry=0;
        for (auto& digit:digits) {
            const std::uint64_t next=static_cast<std::uint64_t>(digit)*53+carry;
            digit=static_cast<std::uint32_t>(next);
            carry=next>>32;
        }
        if(carry)digits.push_back(static_cast<std::uint32_t>(carry));
        const int height=32*static_cast<int>(digits.size()-1)+std::bit_width(digits.back());
        if(height>bits)break;
        heights.push_back(height);
    }
    return heights;
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const int knownBits=std::stoi(argv[4]), knownCount=std::stoi(argv[5]);
    const int bits=std::stoi(argv[2]);
    const int trial=std::stoi(argv[3]);
    if (knownBits<2048 || knownBits>bits || knownCount<1 || bits<2048 || bits>12000 || trial<53 || trial>1000000) return 2;
    const auto heights=fifty_three_heights(bits);
    const int nv=static_cast<int>(heights.size());
    std::vector<std::uint8_t> admissible((bits+1)*nv);
    std::vector<bool> composite(std::max(bits,trial)+1);
    composite[0]=composite[1]=true;
    for(int p=2;p*p<static_cast<int>(composite.size());++p) {
        if(composite[p])continue;
        for(int q=p*p;q<static_cast<int>(composite.size());q+=p)composite[q]=true;
    }
    for(int u=1;u<=bits;++u) {
        for(int v=0;v<nv;++v) {
            const int height=heights[v]+u;
            if(height>bits)break;
            if(height>knownBits && (v==0 ? !composite[u] : std::gcd(u,v)==1)) {
                admissible[u*nv+v]=1;
            }
        }
    }
    std::vector<int> bucket(trial+1);
    std::vector<int> next(nv);
    for(int q=3;q<=trial;q+=2) {
        if(q==53 || composite[q]) continue;
        std::fill_n(bucket.begin(),q,-1);
        std::int64_t residue=1;
        for(int v=0;v<nv;++v) {
            next[v]=bucket[residue];
            bucket[residue]=v;
            residue=residue*53%q;
        }
        const int inverse_two=(q+1)/2;
        residue=1;
        for(int u=1;u<=bits;++u) {
            residue=residue*inverse_two%q;
            for(int v=bucket[residue];v!=-1;v=next[v])admissible[u*nv+v]=0;
        }
    }
    int previous=0;
    std::ifstream file(argv[1]);
    std::string line;
    while(std::getline(file,line)){
        if(line.empty() || line.front()=='{')continue;
        int u,v;std::istringstream pair(line);
        if(!(pair>>u>>v) || u<1 || u>bits || v<0 || v>=nv ||
                heights[v]+u>knownBits || admissible[u*nv+v])return 3;
        admissible[u*nv+v]=1;
        ++previous;
    }
    if(previous!=knownCount)return 4;
    const int top=nv-1;
    std::int64_t capacity=0,count=0;
    for(int u=1;u<=bits;++u) {
        int personal=0;
        while(personal+1<nv && heights[personal+1]<=u) ++personal;
        for(int v=0;v<nv;++v) {
            if(admissible[u*nv+v]){
                ++count;
                capacity+=top-personal;
            }
        }
    }
    std::cout<<bits<<" "<<count<<" "<<capacity<<"\n";
}

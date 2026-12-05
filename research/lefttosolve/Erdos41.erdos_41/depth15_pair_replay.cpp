#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Word = std::uint64_t;
constexpr int max_depth = 15;
constexpr int max_value = 2200;
constexpr int limb_count = 2*max_value/64 + 3;
using Bits = std::array<Word,limb_count>;
void insert(Bits &set, int x) {set[x/64] |= Word(1)<<(x%64);}
bool contains(const Bits &set, int x) {return (set[x/64]>>(x%64))&1;}
Word extract(const Bits &set, int start) {
    // The only negative starts queried lie in [-63,-1]. The set contains no negative indices.
    if(start<0) return start> -64 ? set[0]<<(-start) : 0;
    int off=start/64, b=start%64;
    return b ? (set[off]>>b)|(set[off+1]<<(64-b)) : set[off];
}
struct Layer {
    Bits pair_sums{}, differences{};
    std::array<int,max_depth*(max_depth+1)/2> sums{};
    int num_sums=0;
};
struct Verification {
    std::array<Layer,max_depth+1> layers;
    std::array<int,max_depth> row{}, cap{}, example{};
    std::array<std::uint64_t,max_depth+1> visits{};
    int depth;
    std::array<int,5> prefix{};
    bool fixed_prefix=false;
    void extend(int k) {
        ++visits[k];
        if(k==depth){example=row;return;}
        const auto &s=layers[k];
        const int maximum=k?row[k-1]:0;
        int lower=k?maximum+1:0, upper=k?cap[k]:0;
        if(fixed_prefix && k<5) {
            lower=std::max(lower,prefix[k]);
            upper=std::min(upper,prefix[k]);
        }
        if(upper<lower)return;
        // Positive differences of two old pair-sums, truncated to the largest needed value.
        Bits four_differences{};
        for(int i=0;i<s.num_sums;++i) {
            int p=s.sums[i], last=std::min(upper,2*maximum-p)/64;
            for(int w=0;w<=last;++w) four_differences[w]|=extract(s.pair_sums,64*w+p);
        }
        for(int w=lower/64;w<=upper/64;++w) {
            Word bad=0;
            for(int i=0;i<k;++i)bad|=extract(four_differences,64*w-row[i]);
            Word choices=~bad;
            if(w==lower/64)choices&=~Word(0)<<(lower%64);
            if(w==upper/64&&upper%64!=63)choices&=(Word(1)<<(upper%64+1))-1;
            while(choices) {
                int x=64*w+__builtin_ctzll(choices);choices&=choices-1;
                bool legal=true;
                if(2*x<=3*maximum)for(int j=0;j<s.num_sums;++j) {
                    int d=2*x-s.sums[j]; // strictly positive since x > maximum except at the empty row.
                    if(d<=maximum&&contains(s.differences,d)){legal=false;break;}
                }
                if(!legal)continue;
                row[k]=x;
                auto &next=layers[k+1]; next=s;
                for(int j=0;j<=k;++j) {
                    int p=x+row[j];
                    insert(next.pair_sums,p);
                    next.sums[next.num_sums++]=p;
                    insert(next.differences,x-row[j]);
                }
                extend(k+1);
            }
        }
    }
};
int main(int argc,char **argv){
    if(argc!=5 && argc!=10){std::cerr<<"usage: verify_pair_differences DEPTH NUM DEN STRICT_0_OR_1 [A1 A2 A3 A4 A5]\n";return 2;}
    Verification v{};v.depth=std::stoi(argv[1]);int num=std::stoi(argv[2]),den=std::stoi(argv[3]),strict=std::stoi(argv[4]);
    if(v.depth<1||v.depth>max_depth||num<1||den<1||(strict!=0&&strict!=1))return 2;
    for(int i=1;i<=v.depth;++i){
        auto n=(static_cast<long long>(num)*i*i*i-strict)/den;
        if(n>max_value)return 2;
        v.cap[i-1]=static_cast<int>(n);
    }
    if(argc==10) {
        if(v.depth<5)return 2;
        v.fixed_prefix=true;
        for(int i=0;i<5;++i)v.prefix[i]=std::stoi(argv[i+5]);
        if(v.prefix[0]!=0)return 2;
    }
    v.extend(0);
    for(int i=0;i<=v.depth;++i)std::cout<<(i?" ":"")<<v.visits[i];
    std::cout<<'\n';
    if(v.visits[v.depth]){for(int i=0;i<v.depth;++i)std::cout<<(i?" ":"")<<v.example[i];std::cout<<'\n';}
}

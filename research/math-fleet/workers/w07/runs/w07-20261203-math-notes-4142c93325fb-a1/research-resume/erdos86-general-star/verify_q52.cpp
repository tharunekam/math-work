// Exact verifier for the finite Q_52 graph, evaluating each of the 8192 parity states.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

constexpr int groups=13, labels=4, n=groups*labels, states=1<<groups;
using Bits=std::uint64_t;
void require(bool value){if(!value)throw std::runtime_error("witness verification failed");}
int main(){
    const std::array<int,4> offsets{0,1,3,9};
    std::array<std::array<int,groups>,groups> coefficient{};
    for(auto& row:coefficient)row.fill(-1);
    for(int i=0;i<groups;++i)coefficient[i][i]=0;
    for(int line=0;line<groups;++line)for(int a=0;a<labels;++a)for(int b=0;b<labels;++b){
        if(a==b)continue;
        int i=(line+offsets[a])%groups, j=(line+offsets[b])%groups;
        require(coefficient[i][j]==-1);
        coefficient[i][j]=a;
    }
    for(auto row:coefficient)for(int a:row)require(a>=0);
    std::vector<Bits> retained(states);
    for(int s=0;s<states;++s)for(int i=0;i<groups;++i){
        int a=0;
        for(int j=0;j<groups;++j)if(s>>j&1)a^=coefficient[i][j];
        retained[s]|=Bits{1}<<(labels*i+a);
    }
    // Six square classes in the order empty, singleton, adjacent, opposite, triple, full.
    constexpr std::array<int,6> expected{429,546,156,117,78,0};
    for(int s=0;s<states;++s){
        const Bits own=retained[s];
        require(std::popcount(own)==13);
        std::array<Bits,n> conflict{};
        std::array<int,6> faces{};
        for(int a=0;a<n;++a){
            int after_a=s^(1<<(a/labels));
            require(((own^retained[after_a])&(Bits{1}<<a))==0); // Both endpoints agree.
            for(int b=a+1;b<n;++b){
                int after_b=s^(1<<(b/labels));
                int inner_a=own>>a&1,inner_b=own>>b&1;
                int outer_a=retained[after_b]>>a&1,outer_b=retained[after_a]>>b&1;
                int count=inner_a+inner_b+outer_a+outer_b;
                int type=count<=1?count:count==2?2+((inner_a&&outer_a)||(inner_b&&outer_b)):count+1;
                ++faces[type];
                if(outer_a&&outer_b){
                    conflict[a]|=Bits{1}<<b;
                    conflict[b]|=Bits{1}<<a;
                }
            }
        }
        require(faces==expected);
        // Each component is a K4 and the retained directions meet each in one vertex.
        std::set<Bits> components;
        for(int a=0;a<n;++a){
            Bits block=conflict[a]|(Bits{1}<<a);
            require(std::popcount(block)==4 && std::popcount(own&block)==1);
            for(Bits members=block;members;members&=members-1){
                int b=std::countr_zero(members);
                require((conflict[b]|(Bits{1}<<b))==block);
            }
            components.insert(block);
        }
        require(components.size()==13);
    }
    std::cout<<"parity states checked "<<states<<", full vertices per state 2^39\n"
             <<"degree 13 at every vertex; conflict components 13 disjoint K4s at every vertex\n"
             <<"incident faces empty/singleton/adjacent/opposite/triple/full: 429 546 156 117 78 0\n"
             <<"S0 - Sopp = (429 - 117) * 2^52 / 4 = "<<(Bits{78}<<52)<<"\n";
}

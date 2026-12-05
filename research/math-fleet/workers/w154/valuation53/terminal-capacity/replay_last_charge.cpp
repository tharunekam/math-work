// Check each claimed negative top-charge allocation by a breadth-first search.
// The common 7-prime core leaves 13 as the only available odd simple sibling
// below 106. This verifier uses independent GMP strong probable-prime tests.
#include <gmpxx.h>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

struct State {
    mpz_class prime;
    int charge;
    unsigned budget;
};

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    const int bits=std::stoi(argv[1]);
    if (bits<100 || bits>4096) return 2;
    const mpz_class M=mpz_class(1)<<bits;
    std::vector<mpz_class> pow53{1};
    while(pow53.back()*53<=M)pow53.push_back(pow53.back()*53);
    std::ifstream input(argv[2]);
    if(!input)return 2;
    int u,v,d,verified=0;
    std::uint64_t states=0,tests=0;
    while(input>>u>>v>>d) {
        if(u<1 || u>bits || v<0 || v>=int(pow53.size()) || d<=0 || d>=int(pow53.size()))return 3;
        const mpz_class t=(pow53[v]<<u)-1;
        const mpz_class slack=(M-2)/((t-1)*pow53[d]);
        if(t<=3 || t>=M || slack<2 || slack>=106)return 3;
        std::vector<State> frontier{{t,0,static_cast<unsigned>(slack.get_ui())}};
        while(!frontier.empty()) {
            std::vector<State> next;
            for (const auto &s:frontier) {
                ++states;
                for(unsigned co=2;co<=s.budget;co+=2) {
                    unsigned odd=co;
                    while(odd%2==0)odd/=2;
                    if(odd!=1 && odd!=13)continue;
                    // Near a leaf, spending fewer than the needed 53 factors
                    // cannot be completed unless another even multiplier fits.
                    const int first=(s.budget/co<2) ? d-s.charge : 0;
                    mpz_class candidate=co*s.prime*pow53[first]-1;
                    for(int w=first; s.charge+w<=d && candidate<M; ++w) {
                        if(mpz_fdiv_ui(candidate.get_mpz_t(),3)==1) {
                            ++tests;
                            if(mpz_probab_prime_p(candidate.get_mpz_t(),6)>0) {
                                if(s.charge+w==d){std::cerr<<u<<" "<<v<<" admits allocation\n";return 1;}
                                next.push_back({candidate,s.charge+w,s.budget/co});
                            }
                        }
                        candidate=(candidate+1)*53-1;
                    }
                }
            }
            frontier=std::move(next);
        }
        ++verified;
    }
    if(!input.eof() || verified==0)return 3;
    std::cout<<"verified "<<verified<<" allocations, "<<states<<" states, "<<tests<<" necessary prime tests\n";
}

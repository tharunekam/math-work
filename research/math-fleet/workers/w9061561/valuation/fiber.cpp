// Integer min-over-lifts certificate for the 5-adic fibers of adjacent differences.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>
using I = std::int64_t;
struct Basis { int digit, residue; };
static int cycle(int x, int m) { x %= m; return x < 0 ? x + m : x; }
static auto transfer(const std::vector<I>& weights, int M) {
    std::vector<I> values(weights.size());
    for (int a = 0; a < 10; ++a) for (int c = 0; c < M; ++c) {
        I best = std::numeric_limits<I>::max();
        for (int h = 0; h < 5; ++h) {
            int C = c + h * M; I total = 0;
            for (int b = 0; b < 10; ++b) {
                int e = std::abs(a-b); if ((C-e)%5 != 0) continue;
                int next = cycle(((C-e)/5)*((M+1)/2),M);
                if (cycle(10*next + e - C, 5*M) != 0) throw std::runtime_error("invalid successor");
                total += weights[b*M + next];
            }
            best = std::min(best,total);
        }
        values[a*M+c] = best;
    }
    return values;
}
static void verify(int M, int rounds, I cut, I numerator, I denominator) {
    std::vector<I> v(10*M,1);
    for (int i=0;i<rounds;++i) v=transfer(v,M);
    for (I& x:v) x=std::max<I>(0,x-cut);
    const auto w=transfer(v,M); int ix=-1,positive=0;
    for (int i=0;i<10*M;++i) if(v[i]) {
        if(denominator*w[i] < numerator*v[i]) throw std::runtime_error("false inequality");
        if(ix<0 || w[i]*v[ix]<w[ix]*v[i]) ix=i;
        ++positive;
    }
    auto min0=*std::min_element(v.begin(),v.begin()+M); auto largest=*std::max_element(v.begin(),v.end());
    if(min0<=0||ix<0)throw std::runtime_error("vanishing start");
    int seed=0;while(cycle(32*seed+1,M))++seed;
    auto gcd=std::gcd(w[ix],v[ix]);std::cout << "{\"lookahead_modulus\":"<<M<<",\"iterations\":"<<rounds<<",\"clipping\":"<<cut<<",\"states\":"<<10*M<<",\"inequalities\":"<<50*M<<",\"positive_states\":"<<positive<<",\"claimed_numerator\":"<<numerator<<",\"claimed_denominator\":"<<denominator<<",\"minimum_ratio\":["<<w[ix]/gcd<<","<<v[ix]/gcd<<"],\"minimizing_state\":["<<ix/M<<","<<ix%M<<"],\"least_start_weight_at_digit_zero\":"<<min0<<",\"specific_seed_residue\":"<<seed<<",\"specific_seed_weight\":"<<v[seed]<<",\"maximum_weight\":"<<largest<<"}";
}
int main(){std::cout<<"[\n";verify(25,10,2,13,10);std::cout<<",\n";verify(125,20,3,5,3);std::cout<<",\n";verify(3125,18,50,37,20);std::cout<<"\n]\n";}

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using U = std::uint64_t;
using Edges = std::array<std::array<unsigned,10>,32>;

constexpr U power10(unsigned n) { return n == 0 ? 1 : 10 * power10(n-1); }

// Read a fixed-width decimal word from left to right, retaining leading zeros.
unsigned read(const Edges &edge, unsigned state, U word, unsigned width) {
    for (U place=power10(width)/10; place; place/=10)
        state=edge[state][word/place%10];
    return state;
}

template<unsigned width>
void count(const Edges &edge) {
    constexpr unsigned tail_width=width/2;
    constexpr U tail=power10(tail_width);
    constexpr U modulus=power10(width);
    std::vector<unsigned> head_states(modulus/tail);
    std::vector<std::uint32_t> allowed(tail);
    for (U i=0; i<head_states.size(); ++i)
        head_states[i]=read(edge,31,i,width-tail_width);
    for (unsigned s=1; s<32; ++s)
        for (U i=0; i<tail; ++i)
            if (read(edge,s,i,tail_width)&27) allowed[i] |= std::uint32_t(1)<<s;
    U total=0, y=0, increment=3;
    for (U b=0; b<modulus; ++b) {
        if ((allowed[y%tail] >> head_states[y/tail])&1) ++total;
        // f(b+1)-f(b)=4b+3. Keep the value and increment reduced at each step.
        y+=increment;
        if (y>=modulus) y-=modulus;
        increment+=4;
        if (increment>=modulus) increment-=modulus;
    }
    if (y!=0 || increment!=3) std::abort();
    std::cout << width << ' ' << total << std::endl;
}

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    const int last=std::atoi(argv[1]);
    if (last<1 || last>10) return 2;
    Edges e{};
    for (unsigned s=0;s<32;++s)
        for (unsigned d=0;d<10;++d)
            for (int i=0;i<10;++i) if ((s >> std::min(i,9-i))&1)
                for (int j=0;j<10;++j) if (static_cast<unsigned>(std::abs(i-j))==d)
                    e[s][d] |= 1u << std::min(j,9-j);
    void (*const funcs[])(const Edges &)={count<1>,count<2>,count<3>,count<4>,count<5>,
                                        count<6>,count<7>,count<8>,count<9>,count<10>};
    for (int k=0;k<last;++k) funcs[k](e);
}

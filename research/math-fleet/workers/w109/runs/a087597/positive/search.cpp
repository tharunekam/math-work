#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string_view>

using U = std::uint64_t;
constexpr unsigned base = 10000;
struct Chunk {
    unsigned prefix, suffix, lower, ordinary;
};
std::array<Chunk, base> table;
std::array<bool, 625> triangularMod;

unsigned diff(unsigned a, unsigned b) { return a > b ? a-b : b-a; }

void prepare() {
    for (unsigned v=0; v<base; ++v) {
        unsigned a=v/1000, b=v/100%10, c=v/10%10, d=v%10;
        unsigned lower=diff(a,b)*100 + diff(b,c)*10 + diff(c,d);
        unsigned ordinary=v>=1000 ? lower : v>=100 ? lower%100 : v>=10 ? lower%10 : 0;
        table[v]={a,d,lower,ordinary};
    }
    for (unsigned i=0; i<625; ++i) triangularMod[(U(i)*(i+1)/2)%625]=true;
}

U decimalDifference(U value) {
    if (value < base) return table[value].ordinary;
    // Consume low chunks. The rightmost digit of the next chunk supplies the boundary.
    U answer=0, place=1;
    while (value>=base) {
        const Chunk& low=table[value%base];
        value/=base;
        unsigned block=diff(value%10,low.prefix)*1000 + low.lower;
        answer+=place*block;
        place*=base;
    }
    return answer+place*table[value].ordinary;
}

bool parse(std::string_view s, U& n) {
    auto [p,err]=std::from_chars(s.data(),s.data()+s.size(),n);
    return err==std::errc{} && p==s.data()+s.size();
}

int main(int argc,char** argv) {
    U lo,hi;
    if(argc!=3 || !parse(argv[1],lo) || !parse(argv[2],hi) || lo>hi || hi>4000000000ULL)
        return 2;
    prepare();
    U m=lo*(lo+1)/2;
    for(U n=lo;n<=hi;++n,m+=n) {
        const Chunk& low=table[m%base];
        unsigned last=m<base ? low.ordinary : diff((m/base)%10,low.prefix)*1000 + low.lower;
        if(!triangularMod[last%625]) continue;
        U d=decimalDifference(m);
        U s=8*d+1;
        U r=static_cast<U>(std::sqrt(static_cast<double>(s)));
        // Restore the exact floor in both rounding directions.
        while ((r+1)*(r+1)<=s) ++r;
        while (r*r>s) --r;
        if (r*r==s) std::cout<<n<<' '<<m<<' '<<(r-1)/2<<' '<<d<<'\n';
    }
}

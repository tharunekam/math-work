#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <string_view>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U B = 100000000;
constexpr U C = 10000;
struct Chunk { unsigned first, internal, natural; };
std::array<Chunk,C> chunks;
std::array<bool,625> lastFourOK;
std::array<bool,91> triangular91;

unsigned difference(unsigned a,unsigned b) { return a>b?a-b:b-a; }
void prepare() {
    for (unsigned x=0;x<C;++x) {
        unsigned a=x/1000,b=x/100%10,c=x/10%10,d=x%10;
        unsigned z=100*difference(a,b)+10*difference(b,c)+difference(c,d);
        chunks[x]={a,z,x>=1000?z:x>=100?z%100:x>=10?z%10:0};
    }
    for (U i=0;i<625;++i) lastFourOK[(i*(i+1)/2)%625]=true;
    for (unsigned i=0;i<91;++i) triangular91[(i*(i+1)/2)%91]=true;
}
unsigned suffix(unsigned previous,const Chunk& c) {
    return 1000*difference(previous,c.first)+c.internal;
}
U highDifference(U h) {
    if(h<C) return chunks[h].natural;
    auto c=chunks[h%C]; h/=C;
    return highDifference(h)*C+suffix(h%10,c);
}
std::string decimal(Wide x) {
    std::string s;
    do { s+=char('0'+x%10);x/=10; } while(x);
    std::reverse(s.begin(),s.end());return s;
}
bool readArg(std::string_view s,U& x) {
    auto [p,e]=std::from_chars(s.data(),s.data()+s.size(),x);
    return e==std::errc{} && p==s.data()+s.size();
}
int main(int argc,char**argv) {
    U start,stop;
    if(argc!=3 || !readArg(argv[1],start) || !readArg(argv[2],stop)
       ||start<20000 ||start>stop ||stop>10000000000000ULL) return 2;
    prepare();
    Wide first=Wide(start)*(start+1)/2;
    U high=first/B,low=first%B;
    for(U n=start;n<=stop;++n) {
        unsigned middle=low/C;
        unsigned bottom=suffix(middle%10,chunks[low%C]);
        if(lastFourOK[bottom%625]) {
            U digits8=U(suffix(high%10,chunks[middle]))*C+bottom;
            U digitsHigh=highDifference(high);
            if(triangular91[((digitsHigh%91)*(B%91)+digits8)%91]) {
                Wide value=Wide(digitsHigh)*B+digits8;
                Wide discriminant=8*value+1;
                U root=static_cast<U>(std::sqrt(static_cast<double>(discriminant)));
                while(Wide(root+1)*(root+1)<=discriminant) ++root;
                while(Wide(root)*root>discriminant) --root;
                if(Wide(root)*root==discriminant)
                    std::cout<<n<<' '<<decimal(Wide(high)*B+low)<<' '<<(root-1)/2
                             <<' '<<decimal(value)<<std::endl;
            }
        }
        U next=low+n+1;
        high+=next/B; low=next%B;
    }
}

#include <algorithm>
#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Num = std::uint64_t;
using Wide = __uint128_t;
constexpr Num block = 200000;
constexpr Num chunk = 10000;
constexpr Num split = chunk * chunk;
constexpr Num modulus = 7 * 11 * 13 * 17;
struct Part { unsigned first, inside; };
struct Suffix { unsigned offset, last; Num offset_triangle; };
std::array<Part, chunk> digits;
std::array<bool, modulus> residues;
std::vector<Suffix> suffixes;

unsigned diff(unsigned a, unsigned b) { return a > b ? a-b : b-a; }
Num tri(Num n) { return n * (n + 1) / 2; }
unsigned next_part(unsigned last, const Part &p) { return diff(last,p.first)*1000+p.inside; }
Num natural(Num n) {
    Num place=1,result=0;
    while(n >= 10) {
        result += place*diff(n%10,(n/10)%10);
        place *=10;
        n/=10;
    }
    return result;
}
void prepare() {
    for(unsigned i=0;i<chunk;i++) {
        unsigned a=i/1000,b=i/100%10,c=i/10%10,d=i%10;
        digits[i]={a,diff(a,b)*100+diff(b,c)*10+diff(c,d)};
    }
    std::array<bool,625> admissible{};
    for(unsigned i=0;i<625;i++) admissible[tri(i)%625]=true;
    for(unsigned i=0;i<modulus;i++) residues[tri(i)%modulus]=true;
    for(unsigned r=0;r<block;r++) {
        Num t=tri(r);
        unsigned bottom=next_part(t/chunk%10,digits[t%chunk]);
        if(admissible[bottom%625]) suffixes.push_back({r,bottom,t});
    }
}
std::string decimal(Wide x) {
    std::string s;
    do { s += char('0'+x%10); x/=10; }while(x);
    std::reverse(s.begin(),s.end());
    return s;
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    Num lo,hi;
    try {lo=std::stoull(argv[1]); hi=std::stoull(argv[2]);} catch(...) {return 2;}
    if(lo<200000000 || hi>1500000000000 || hi<lo || hi-lo>30000000000) return 2;
    prepare();
    Wide tl=Wide(lo)*(lo+1)/2,th=Wide(hi)*(hi+1)/2;
    Num first_top=Num(tl/(Wide(split)*split)), last_top=Num(th/(Wide(split)*split));
    std::vector<Num> top_diff(last_top-first_top+1);
    for(Num i=first_top;i<=last_top;i++) top_diff[i-first_top]=natural(i);
    for(Num base=lo/block*block;base<=hi;base+=block) {
        Wide tbase=Wide(base)*(base+1)/2;
        Num high_base=tbase/split, low_base=tbase%split;
        for(const auto &leaf:suffixes) {
            Num n=base+leaf.offset;
            if(n<lo || n>hi) continue;
            Num adjustment=low_base+base*leaf.offset+leaf.offset_triangle;
            Num high=high_base+adjustment/split, lower=(adjustment%split)/chunk;
            Num top=high/split;
            unsigned third=high%chunk, second=high/chunk%chunk;
            Num upper_diff=top_diff[top-first_top]*split+
                           next_part(top%10,digits[second])*chunk+
                           next_part(second%10,digits[third]);
            Num lower_diff=next_part(third%10,digits[lower])*chunk+leaf.last;
            if(!residues[((upper_diff%modulus)*(split%modulus)+lower_diff)%modulus]) continue;
            Wide value=Wide(upper_diff)*split+lower_diff;
            Wide delta=8*value+1;
            Num root=static_cast<Num>(std::sqrt(static_cast<double>(delta)));
            while(Wide(root+1)*(root+1)<=delta) ++root;
            while(Wide(root)*root>delta) --root;
            if(Wide(root)*root==delta)
                std::cout<<n<<" "<<decimal(Wide(n)*(n+1)/2)<<" "<<(root-1)/2<<" "<<decimal(value)<<std::endl;
        }
    }
}

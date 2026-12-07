#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = unsigned __int128;
using I = std::uint64_t;

// Each group encodes five source digits including any leading zeros.
constexpr unsigned B = 100000;
constexpr I BLOCK = I(B)*B*B;
constexpr unsigned PERIOD = 200000;
std::array<unsigned, B> inside, first_digit, last_digit;
std::array<bool, PERIOD> passes;

void prepare() {
    for (unsigned g=0; g<B; ++g) {
        first_digit[g] = g/10000;
        last_digit[g] = g%10;
        unsigned t=g, value=0, place=1;
        for (int j=0; j<4; ++j) {
            int d=t%10; t/=10;
            value += place*std::abs(d-int(t%10));
            place *= 10;
        }
        inside[g]=value;
    }
    std::array<bool,625> squares{};
    for (I r=0; r<625; ++r) squares[(r*r)%625]=true;
    for (I i=0; i<PERIOD; ++i) {
        const unsigned group=static_cast<unsigned>((i*(i+1)/2)%B);
        passes[i]=squares[(8*inside[group]+1)%625];
    }
}

unsigned group(unsigned left_digit, unsigned g) {
    return std::abs(int(left_digit)-int(first_digit[g]))*10000 + inside[g];
}

U difference_of_high(U value) {
    U result=0,place=1;
    unsigned last=value%10;
    while ((value/=10)>0) {
        unsigned d=value%10;
        result+=place*std::abs(int(last)-int(d));
        last=d; place*=10;
    }
    return result;
}

std::vector<I> scan(I lo, I hi) {
    std::vector<I> hits;
    U z=U(lo)*(lo+1)/2, high=z/BLOCK;
    I low=z%BLOCK, delta_low=lo%BLOCK,delta_high=lo/BLOCK;
    U previous_high=~U(0),high_contribution=0;
    unsigned boundary=0,phase=lo%PERIOD;
    for (I i=lo; i<hi; ++i) {
        if (passes[phase]) {
            if (high!=previous_high) {
                high_contribution=difference_of_high(high)*BLOCK;
                boundary=high%10;
                previous_high=high;
            }
            unsigned a=low/(I(B)*B),b=(low/B)%B,c=low%B;
            U d = high_contribution + I(group(boundary,a))*B*B
                  + I(group(last_digit[a],b))*B + group(last_digit[b],c);
            U discr=8*d+1;
            I root=static_cast<I>(std::sqrt(static_cast<long double>(discr)));
            while (U(root+1)*(root+1)<=discr) ++root;
            while (U(root)*root>discr) --root;
            if (U(root)*root==discr) hits.push_back(i);
        }
        if (++phase==PERIOD) phase=0;
        if (++delta_low==BLOCK) {delta_low=0; ++delta_high;}
        low+=delta_low; high+=delta_high;
        if (low>=BLOCK) {low-=BLOCK; ++high;}
    }
    return hits;
}

int main() {
    prepare();
    I lo, hi;
    while(std::cin >> lo >> hi) {
        if (lo>hi || hi>(I(1)<<62)) return 2;
        for (I index:scan(lo,hi)) std::cout<<index<<'\n';
    }
}

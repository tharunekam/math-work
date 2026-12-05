// Audit every possible cap deletion by exact physical minors and their gcds.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using Row = std::array<int,14>;
using Counts = std::array<unsigned long long,4>;

Counts audit(const std::vector<int>& tops, int limit) {
    const int h=tops.size();
    std::vector<Row> rows;
    int exposed=0;
    for (int r=0; r<256; ++r) if (__builtin_popcount(static_cast<unsigned>(r))==3) {
        int degree=0;
        Row entries{};
        for (int j=0; j<h; ++j) if ((r & tops[j])==r) {
            int missing=tops[j]^r;
            entries[j]=(__builtin_popcount(static_cast<unsigned>(tops[j]&(missing-1)))%2) ? -1 : 1;
            ++degree;
        }
        if(degree==1)++exposed;
        if(degree>=2)rows.push_back(entries);
    }
    const int m=rows.size(), bound=1<<m;
    std::vector<int> minors(bound,0);
    std::vector<bool> has_unit(bound,false);
    minors[0]=1;
    Counts total{}; // unit, determinant gcd >1, rank deficient, primitive without a unit
    for (int mask=1; mask<bound; ++mask) {
        const int n=__builtin_popcount(static_cast<unsigned>(mask));
        if(n<=h) {
            int value=0, sign=(n%2) ? 1 : -1;
            for(unsigned bits=mask; bits; bits&=bits-1) {
                int r=__builtin_ctz(bits);
                value += sign * rows[r][n-1] * minors[mask^(1<<r)];
                sign=-sign;
            }
            minors[mask]=value;
            if(n==h)has_unit[mask]=std::abs(value)==1;
        } else {
            int divisor=0;
            bool unit=false;
            for(unsigned bits=mask; bits; bits&=bits-1) {
                int r=__builtin_ctz(bits), sub=mask^(1<<r);
                if(has_unit[sub]) {unit=true;divisor=1;break;}
                divisor=std::gcd(divisor,minors[sub]);
            }
            minors[mask]=divisor;
            has_unit[mask]=unit;
        }
        if (exposed+m-n<=limit) {
            int divisor=n<h ? 0 : std::abs(minors[mask]);
            if(has_unit[mask])++total[0];
            else if(divisor>1)++total[1];
            else if(divisor==0)++total[2];
            else {
                ++total[3];
                std::cout<<"primitive_without_unit "<<mask;
                for(int t:tops)std::cout<<' '<<t;
                std::cout<<'\n';
            }
        }
    }
    return total;
}

int main(int argc,char**argv) {
    if(argc<2||argc>3)return 2;
    int h=argc==2 ? 10 : std::atoi(argv[1]);
    int limit=std::atoi(argv[argc==2 ? 1 : 2]);
    if(h<1||h>14)return 2;
    std::vector<int> cols(h);
    Counts counts{};
    int types=0;
    while(std::cin>>cols[0]) {
        for(int j=1;j<h;++j)if(!(std::cin>>cols[j]))return 2;
        Counts local=audit(cols,limit);
        for(int i=0;i<4;++i)counts[i]+=local[i];
        ++types;
    }
    std::cout<<"isotypes="<<types<<" unit="<<counts[0]<<" nonprimitive="<<counts[1]
             <<" rank_deficient="<<counts[2]<<" unresolved="<<counts[3]<<'\n';
}

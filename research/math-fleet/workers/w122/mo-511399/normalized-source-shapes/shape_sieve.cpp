#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <gmpxx.h>

struct Filter {
    unsigned modulus;
    std::vector<unsigned> phase;
    std::vector<bool> square;
    std::vector<std::uint64_t> masks;

    Filter(unsigned m, unsigned blocks) : modulus(m), phase(blocks), square(m), masks(m) {
        for (unsigned r=0; r<m; ++r) square[r*r%m]=true;
        for (unsigned i=0; i<blocks; ++i) phase[i]=64*i%m;
    }

    void prepare(const mpz_class &a, const mpz_class &b, const mpz_class &c) {
        const unsigned p=modulus;
        const unsigned ar=mpz_fdiv_ui(a.get_mpz_t(),p), br=mpz_fdiv_ui(b.get_mpz_t(),p), cr=mpz_fdiv_ui(c.get_mpz_t(),p);
        std::array<unsigned char,80> good{};
        for (unsigned r=0; r<p; ++r) good[r]=square[((1+ar*r)%p)*((1+br*r)%p)*((1+cr*r)%p)%p];
        std::uint64_t word=0;
        for (unsigned k=0; k<64; ++k) word|=std::uint64_t(good[k%p])<<k;
        masks[0]=word;
        for (unsigned off=1; off<p; ++off) {
            word=(word>>1)|(std::uint64_t(good[(off+63)%p])<<63);
            masks[off]=word;
        }
    }
};

int main(int argc,char **argv) {
    if (argc!=2) return 2;
    const unsigned height=std::stoul(argv[1]), blocks=height/64+1;
    std::vector<Filter> filters;
    for (unsigned p : {64,63,65,11,17,19,23,29,31,37,41,43,47,53}) filters.emplace_back(p,blocks);
    mpz_class a,b,c;
    std::uint64_t models=0,marked=0,highest=0;
    while (std::cin>>a>>b>>c) {
        ++models;
        for (auto &f:filters) f.prepare(a,b,c);
        std::vector<std::pair<unsigned,mpz_class>> marks;
        for (unsigned i=0; i<blocks; ++i) {
            std::uint64_t word=~std::uint64_t(0);
            for (const auto &f:filters) word&=f.masks[f.phase[i]];
            while (word) {
                const unsigned bit=std::countr_zero(word), x=64*i+bit;
                word&=word-1;
                if (!x || x>height) continue;
                mpz_class value=(1+a*x)*(1+b*x)*(1+c*x);
                if (mpz_perfect_square_p(value.get_mpz_t())) marks.emplace_back(x,sqrt(value));
            }
        }
        if (marks.empty()) continue;
        ++marked; highest=std::max(highest,std::uint64_t(marks.size()));
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],null,[";
        for (std::size_t i=0;i<marks.size();++i) {
            if (i) std::cout<<",";
            std::cout<<"["<<marks[i].first<<","<<marks[i].second<<"]";
        }
        std::cout<<"]]\n";
    }
    std::cerr<<"models "<<models<<" marked "<<marked<<" max "<<highest<<" height "<<height<<"\n";
}

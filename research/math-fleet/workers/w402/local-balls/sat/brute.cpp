#include <array>
#include <bit>
#include <cstdint>
#include <iostream>

using Rows = std::array<unsigned,10>;

static void join(Rows& rows, int a, int b) {
    rows[a] |= 1u << b;
    rows[b] |= 1u << a;
}

static bool contains_square(const Rows& rows) {
    for (int a = 0; a < 10; ++a)
        for (int b = 0; b < a; ++b)
            if (std::popcount(rows[a] & rows[b]) >= 2) return true;
    return false;
}

static bool closes_eight(const Rows& rows, int first, int at, unsigned used, int length) {
    if (length == 8) return (rows[at] & (1u << first)) != 0;
    // A cycle is considered from its least numbered vertex.
    unsigned next = rows[at] & ~used & ~((1u << (first + 1))-1);
    while (next != 0) {
        const int y = std::countr_zero(next);
        next &= next - 1;
        if (closes_eight(rows, first, y, used | (1u << y), length+1)) return true;
    }
    return false;
}

static void exercise(bool triangle) {
    Rows base{};
    join(base, 0, 1);
    join(base, 0, 2);
    if (triangle) {
        join(base, 1, 2);
        join(base, 1, 3);
        join(base, 2, 4);
    } else {
        join(base, 1, 3);
        join(base, 1, 4);
        join(base, 2, 5);
        join(base, 2, 6);
    }
    const unsigned front = triangle ? 24u : 120u;
    std::array<std::array<int,2>,21> pair{};
    int k=0;
    for(int a=3; a<10; ++a)
        for(int b=a+1; b<10; ++b) pair[k++]={a,b};
    std::uint64_t degrees=0, squareFree=0, survivors=0;
    Rows g=base;
    unsigned previous=0;
    for(unsigned tick=0; tick<(1u<<21); ++tick) {
        const unsigned gray=tick^(tick>>1);
        if(tick!=0) {
            const auto [a,b] = pair[std::countr_zero(gray^previous)];
            g[a]^=1u<<b;
            g[b]^=1u<<a;
        }
        previous=gray;
        bool full=true;
        for(int x=3; x<10; ++x) {
            if(((front & (1u<<x)) || (g[x] & front)) && std::popcount(g[x])<3) {
                full=false;
                break;
            }
        }
        if(!full) continue;
        ++degrees;
        if(contains_square(g)) continue;
        ++squareFree;
        bool eight=false;
        for(int a=0; a<=2 && !eight; ++a)
            eight=closes_eight(g,a,a,1u<<a,1);
        if(!eight) ++survivors;
    }
    std::cout<<"{\"triangle\":"<<(triangle?"true":"false")<<",\"masks\":"<<(1u<<21)
             <<",\"meets_degrees\":"<<degrees<<",\"square_free\":"<<squareFree
             <<",\"square_and_octagon_free\":"<<survivors<<"}\n";
    if(survivors!=0) std::exit(1);
}

int main() { exercise(false); exercise(true); }

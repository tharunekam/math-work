#include <NTL/ZZX.h>
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using NTL::ZZX;
using NTL::ZZ;

struct Function {
    ZZX n, d;
    Function(long c = 0) : n(c), d(1) {}
    Function(const ZZX& num, const ZZX& den) {
        assert(!NTL::IsZero(den));
        ZZX common = NTL::GCD(num, den);
        if (NTL::sign(NTL::LeadCoeff(den)) < 0) common = -common;
        n = num / common;
        d = den / common;
    }
};

Function operator+(const Function& a, const Function& b) {
    return Function(a.n * b.d + b.n * a.d, a.d * b.d);
}
Function operator-(const Function& a, const Function& b) {
    return Function(a.n * b.d - b.n * a.d, a.d * b.d);
}
Function operator*(const Function& a, const Function& b) {
    return Function(a.n * b.n, a.d * b.d);
}
Function operator/(const Function& a, const Function& b) {
    return Function(a.n * b.d, a.d * b.n);
}

template<class R>
struct FermatPair {
    int index;
    R lo, hi;
};

// Successive chord addition with the seed. Coordinates live in Q(r) or in Q.
template<class R>
std::vector<FermatPair<R>> pairs(const R& r) {
    R d = r * r * r - R(1);
    R X = R(12) * (r*r + r + R(1)), Y = R(3) * (r + R(1)) * X;
    R x = X, y = Y;
    std::vector<FermatPair<R>> ans;
    for (int n = 1; n <= 12; ++n) {
        R lo = (y - R(36) * d) / (R(6) * x);
        R hi = (y + R(36) * d) / (R(6) * x);
        ans.push_back({n, lo, hi});
        ans.push_back({-n, R(0)-hi, R(0)-lo});
        if (n == 12) break;
        R slope;
        if (n == 1) slope = R(3) * x * x / (R(2) * y);
        else slope = (y - Y) / (x - X);
        R newx = slope*slope - x - X;
        y = slope * (x - newx) - y;
        x = newx;
    }
    return ans;
}

struct Product {
    int a,b;
    Function f;
};

std::set<std::pair<long,long>> endpoints() {
    ZZX x;
    NTL::SetX(x);
    auto entries = pairs(Function(x, ZZX(1)));
    std::vector<Product> products;
    for (int i=0; i<24; ++i) for (int j=i; j<24; ++j) {
        products.push_back({i,j,entries[i].lo*entries[j].lo});
    }
    std::set<std::pair<long,long>> result;
    int equations = 0;
    for (size_t i=0; i<products.size(); ++i) {
        auto& a=products[i];
        for (size_t j=i+1; j<products.size(); ++j) {
            auto& b=products[j];
            if (a.a==b.a || a.a==b.b || a.b==b.a || a.b==b.b) continue;
            ZZX poly = a.f.n*b.f.d - a.f.d*b.f.n;
            assert(!NTL::IsZero(poly));
            ZZ content;
            NTL::content(content,poly);
            long k=0;
            while (NTL::IsZero(NTL::coeff(poly,k))) ++k;
            ZZ trailing=abs(NTL::coeff(poly,k)/content);
            ZZ leading=abs(NTL::LeadCoeff(poly)/content);
            assert(trailing<=2048 && leading<=2048);
            result.emplace(NTL::to_long(trailing), NTL::to_long(leading));
            ++equations;
        }
    }
    std::cout<<"disjoint equations "<<equations<<" endpoint pairs "<<result.size()<<std::endl;
    return result;
}

std::vector<int> divisors(long n) {
    std::vector<int> out;
    for (int d=1; d<=n; ++d) if (n%d==0) out.push_back(d);
    return out;
}

int main() {
    auto ends = endpoints();
    std::set<mpq_class> ratios;
    for (auto [c0,c1]:ends) for (int a:divisors(c0)) for (int b:divisors(c1)) {
        if (std::gcd(a,b)!=1) continue;
        ratios.emplace(a,b);
        ratios.emplace(-a,b);
    }
    ratios.erase(1); ratios.erase(-1);
    std::cout<<"signed base ratios excluding unit magnitudes "<<ratios.size()<<std::endl;
    long rows=0, matched=0;
    for (auto& r:ratios) {
        using Row=std::array<mpq_class,3>;
        auto entries=pairs(r);
        std::map<std::pair<mpq_class,int>,std::vector<Row>> groups;
        for (auto& P:entries) for (auto& Q:entries) {
            if (abs(P.index)==abs(Q.index) || sgn(P.lo)!=sgn(P.hi) || sgn(Q.lo)!=sgn(Q.hi)) continue;
            mpq_class scale=P.lo/Q.lo;
            Row row{P.lo,P.hi,scale*Q.hi};
            if (row[0]==row[1] || row[0]==row[2] || row[1]==row[2]) continue;
            ++rows;
            auto& previous=groups[{scale,sgn(P.lo)}];
            for (auto& prev:previous) {
                bool disjoint=true;
                for (auto& a:row) for (auto& b:prev) if(a==b) disjoint=false;
                if(disjoint) ++matched;
            }
            previous.push_back(row);
        }
    }
    std::cout<<"admissible signed nonopposite rows "<<rows<<" two-row matches "<<matched<<std::endl;
    assert(ratios.size()==3200 && rows==696608 && matched==0);
}

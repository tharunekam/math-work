// Enumerate every divisor of a factored integer in each supplied closed interval.
// Inputs and bounds are exact. Cap every intermediate factor at the largest queried upper endpoint.
#include <algorithm>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using UInt = unsigned __int128;
using Factor = std::pair<unsigned, unsigned>;

UInt parse_uint(const std::string &s) {
    UInt v=0;
    if (s.empty()) throw std::runtime_error("empty integer");
    for (char c : s) {
        if (c<'0' || c>'9') throw std::runtime_error("invalid unsigned input");
        const unsigned digit=c-'0';
        if (v>(~UInt(0)-digit)/10) throw std::runtime_error("integer exceeds 128 bits");
        v=v*10+digit;
    }
    return v;
}

void print_uint(UInt x) {
    if (x>=10) print_uint(x/10);
    std::cout << char('0'+x%10);
}

std::vector<UInt> products(const std::vector<Factor> &factors, UInt cap) {
    std::vector<UInt> values{1};
    for (auto [p,e] : factors) {
        const size_t previous=values.size();
        for (size_t i=0; i<previous; ++i) {
            UInt a=values[i];
            for (unsigned j=0; j<e && a<=cap/p; ++j) {
                a*=p;
                values.push_back(a);
            }
        }
    }
    std::sort(values.begin(),values.end());
    return values;
}

int main() {
    size_t nf,nw;
    if (!(std::cin>>nf>>nw)) return 1;
    std::vector<Factor> f(nf),left,right;
    for (auto &[p,e] : f) std::cin>>p>>e;
    std::vector<std::pair<UInt,UInt>> windows;
    UInt cap=1;
    for (size_t j=0;j<nw;j++) {
        std::string a,b;
        std::cin>>a>>b;
        UInt lo=parse_uint(a), hi=parse_uint(b);
        if (lo==0 || lo>hi) return 2;
        cap=std::max(cap,hi);
        windows.emplace_back(lo,hi);
    }
    std::sort(f.begin(),f.end(),[](auto a,auto b){ return a.second>b.second; });
    UInt ls=1,rs=1;
    for (auto [p,e]:f) {
        if (ls<=rs) {left.emplace_back(p,e); ls*=e+1;}
        else {right.emplace_back(p,e); rs*=e+1;}
    }
    auto A=products(left,cap), B=products(right,cap);
    if (A.size()>B.size()) A.swap(B);
    std::cout<<"groups "<<A.size()<<" "<<B.size()<<"\n";
    for (size_t j=0;j<nw;j++) {
        auto [lo,hi]=windows[j];
        size_t begin=B.size(),end=B.size();
        for (const UInt a:A) {
            if (a>hi) break;
            const UInt min_factor=(lo-1)/a+1, max_factor=hi/a;
            // As a increases both factor thresholds only decrease.
            while (begin && B[begin-1]>=min_factor) --begin;
            while (end && B[end-1]>max_factor) --end;
            for (size_t i=begin;i<end;i++) {
                std::cout<<j<<' ';
                print_uint(a*B[i]);  // The bound a*B[i]<=hi was checked by division.
                std::cout<<'\n';
            }
        }
    }
}

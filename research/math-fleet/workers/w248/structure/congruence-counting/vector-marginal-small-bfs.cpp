// Enumerate the signed marked group, preserving the individual upper-tail matrices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Matrix = std::array<int,4>;
static int residue(int x,int n) { x%=n;return x<0?x+n:x; }
static int key(Matrix x,int n) {
    int out=0;
    for(int v:x) out=out*n+residue(v,n);
    return out;
}
static Matrix decode(int k,int n) {
    Matrix x{};
    for(int i=3;i>=0;--i) { x[i]=k%n;k/=n; }
    return x;
}
static std::int64_t order(int n) {
    std::int64_t size=std::int64_t(n)*n*n;
    int rest=n;
    for(int p=2;p<=rest;p++) if(rest%p==0) {
        size=size/(p*p)*(p*p-1);
        while(rest%p==0)rest/=p;
    }
    return size;
}
static void enumerate(int n) {
    int id=key({1,0,0,1},n);
    std::vector<int> queue{id},starts{0},counts;
    std::unordered_set<int> visited{id};
    visited.reserve(order(n));
    for(int head=0;head<int(queue.size());) {
        int end=queue.size();
        counts.push_back(end-head);
        for(;head<end;head++) {
            auto [a,b,c,d]=decode(queue[head],n);
            std::array<Matrix,4> next={Matrix{b,-a,d,-c},Matrix{-b,a,-d,c},
                                       Matrix{a,b+a,c,d+c},Matrix{a,b-a,c,d-c}};
            for(const auto &y:next) {
                const int k=key(y,n);
                if(visited.insert(k).second)queue.push_back(k);
            }
        }
        starts.push_back(head);
    }
    if(queue.size()!=std::size_t(order(n))) throw std::logic_error("group order");
    int j=6;
    while(j<int(counts.size())&&queue.size()-starts[j]>1600)j++;
    if(j>=int(counts.size()))return;
    std::cout<<"{\"n\":"<<n<<",\"j\":"<<j<<",\"rank\":[";
    for(int i=0;i<int(counts.size());i++){if(i)std::cout<<',';std::cout<<counts[i];}
    std::cout<<"],\"selected\":[";
    bool first=true;
    for(int k=j;k<int(counts.size());k++) for(int i=starts[k];i<starts[k+1];i++) {
        if(!first)std::cout<<',';
        first=false;
        auto [a,b,c,d]=decode(queue[i],n);
        std::cout<<'['<<k<<','<<a<<','<<b<<','<<c<<','<<d<<']';
    }
    std::cout<<"]}"<<std::endl;
}
int main() { for(int n=4;n<=99;n++)enumerate(n); }

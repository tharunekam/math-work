// Reconstruct the finite diagonal-seed graph specified in the public agent note.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using i128 = __int128_t;
using u128 = __uint128_t;
using u64 = std::uint64_t;

struct Label { i128 top; int q; };

std::string decimal(i128 x) {
    bool neg = x < 0;
    if (neg) x = -x;
    std::string out;
    do { out.push_back(char('0' + x%10)); x/=10; } while (x);
    if (neg) out.push_back('-');
    std::reverse(out.begin(), out.end());
    return out;
}

bool square(i128 n) {
    if (n < 0) return false;
    u128 m = n;
    u64 x = static_cast<u64>(std::sqrt(static_cast<long double>(m)));
    while (u128(x)*x > m) --x;
    while (u128(x+1)*(x+1) <= m) ++x;
    return u128(x)*x == m;
}

std::map<u64,int> factor(u64 v) {
    std::map<u64,int> f;
    for (u64 p=2; p*p<=v; p+=p==2?1:2) {
        while (!(v%p)) { ++f[p]; v/=p; }
    }
    if (v>1) ++f[v];
    return f;
}

std::vector<Label> labels(int x, int y, int bound) {
    const u64 A=2ULL*x*x, B=2ULL*y*y, d=B-A;
    const auto df=factor(d);
    std::vector<Label> result;
    for (int q=1; q<=bound; ++q) {
        const u64 qq=u64(q)*q, diff=d*qq;
        auto ff=df;
        for (auto [p,e]:factor(q)) ff[p]+=2*e;
        std::vector<u64> divisors={1};
        for (auto [p,e]:ff) {
            const std::size_t old=divisors.size();
            u64 pe=1;
            for (int k=1;k<=e;++k) {
                pe*=p;
                for (std::size_t j=0;j<old;++j) divisors.push_back(divisors[j]*pe);
            }
        }
        for (u64 l:divisors) {
            u64 h=diff/l;
            if(l>h || (l^h)&1) continue;
            u64 a=(h-l)/2;
            if (std::gcd(a,(u64)q)!=1) continue;
            i128 t=i128(a)*a-i128(A)*qq;
            if (q==1 && (t==A||t==B)) continue;
            result.push_back({t,q});
        }
    }
    return result;
}

struct PrimeFilter {
    int p, words;
    std::vector<int> residues;
    std::vector<u64> bits;
    std::vector<char> isqr;
    PrimeFilter(int p_, const std::vector<Label>& labels)
        : p(p_), words((labels.size()+63)/64),
          bits((p+1)*words,0), isqr(p,0) {
        std::vector<int> inv(p,0); inv[1]=1;
        for (int j=2;j<p;++j) inv[j]=p-(p/j)*inv[p%j]%p;
        for (int j=0;j<p;++j) isqr[j*j%p]=1;
        for (auto a:labels) {
            int t=int(a.top%p); if(t<0)t+=p;
            const int qm = a.q % p;
            residues.push_back(qm == 0 ? p : (t*inv[qm]%p)*inv[qm]%p);
        }
        std::vector<std::vector<int>> compatible(p+1);
        for(int a=0;a<p;++a)for(int b=0;b<p;++b)if(isqr[(a+b)%p])compatible[b].push_back(a);
        for(int a=0;a<p;++a)compatible[p].push_back(a);
        for (std::size_t i=0;i<labels.size();++i) {
            const u64 bit=1ULL<<(i%64);
            bits[p*words+i/64]|=bit;
            for (int b:compatible[residues[i]]) bits[b*words+i/64]|=bit;
        }
    }
};

bool one(int x, int y, int qmax) {
    auto v=labels(x,y,qmax);
    const int n=v.size(), words=(n+63)/64;
    std::array<int,10> primes={241,251,257,263,269,271,277,281,283,293};
    std::vector<PrimeFilter> filters;
    for(int p:primes)filters.emplace_back(p,v);
    std::vector<std::vector<int>> adj(n);
    u64 compatible=0,edges=0;
    for(int i=0;i<n;++i){
        std::array<const u64*,10> allow;
        for(std::size_t k=0;k<filters.size();++k){
            const auto& f=filters[k];allow[k]=f.bits.data()+f.residues[i]*words;
        }
        for(int j=i/64;j<words;++j){
            u64 candidates=allow[0][j]&allow[1][j]&allow[2][j]&allow[3][j]&allow[4][j];
            candidates &= allow[5][j]&allow[6][j]&allow[7][j]&allow[8][j]&allow[9][j];
            if (j==i/64) candidates &= ~0ULL<<(i%64);
            while(candidates){
                int k=64*j+__builtin_ctzll(candidates);
                candidates &= candidates-1;
                ++compatible;
                if (!square(v[i].top*v[k].q*v[k].q+v[k].top*v[i].q*v[i].q)) continue;
                adj[i].push_back(k);
                if(i!=k)adj[k].push_back(i);
                ++edges;
            }
        }
    }
    std::map<std::pair<int,int>,std::vector<int>> common;
    for (int r=0;r<n;++r){
        std::sort(adj[r].begin(),adj[r].end());
        for(std::size_t i=0;i<adj[r].size();++i)for(std::size_t j=i+1;j<adj[r].size();++j)
            common[{adj[r][i],adj[r][j]}].push_back(r);
    }
    auto emit=[&](int i){std::cout << " " << decimal(v[i].top) << "/" << v[i].q*v[i].q;};
    int witnesses=0;
    for(auto& [cols,rows]:common){
        for(std::size_t a=0;a<rows.size();++a)for(std::size_t b=a+1;b<rows.size();++b)
            for(std::size_t c=b+1;c<rows.size();++c){
                for (int t:adj[rows[a]]) {
                    if (t == cols.first || t == cols.second) continue;
                    if (!std::binary_search(adj[rows[b]].begin(),adj[rows[b]].end(),t)
                        || !std::binary_search(adj[rows[c]].begin(),adj[rows[c]].end(),t)) continue;
                    std::cout << "witness " << x << " " << y;
                    emit(rows[a]); emit(rows[b]); emit(rows[c]); emit(cols.first); emit(cols.second); emit(t);
                    std::cout << std::endl;
                    return true;
                }
                ++witnesses;
                std::cout << "rectangle " << x << " " << y;
                emit(rows[a]);emit(rows[b]);emit(rows[c]);emit(cols.first);emit(cols.second);
                std::cout << "\n";
            }
    }
    std::cout << "seed " << x << " " << y << " " << n << " " << compatible << " " << edges << " " << witnesses << std::endl;
    return false;
}

int main(int argc,char**argv){
    // Unflagged invocation retains the published 1,000 / 240 reproduction.
    int lower=0, upper=1000, bound=240, after_x=0, after_y=0;
    int only_x=0, only_y=0;
    if(argc==3){
        only_x=std::stoi(argv[1]); only_y=std::stoi(argv[2]);
    }else if(argc==7 && std::string(argv[1])=="--band"){
        lower=std::stoi(argv[2]); upper=std::stoi(argv[3]); bound=std::stoi(argv[4]);
        after_x=std::stoi(argv[5]); after_y=std::stoi(argv[6]);
    }else if(argc!=1)return 2;
    // These limits keep the largest square-test numerator below 2^127 and q^2 in int.
    if(lower<0 || lower>=upper || upper>20000 || bound<1 || bound>5000)return 3;
    const u128 max_diff=2ULL*upper*upper*u64(bound)*bound;
    const u128 max_root=max_diff/2;
    const u128 ceiling=(u128(1)<<125)-1;
    if(max_root > ceiling / max_root / bound / bound) return 3;
    for(int x=1;x<=upper;++x)for(int y=std::max(x+1,lower+1);y<=upper;++y){
        if (x<after_x || (x==after_x && y<=after_y)) continue;
        if (only_x && (x!=only_x || y!=only_y)) continue;
        if(std::gcd(x,y)!=1 || (x*x+y*y)%2 || !square((x*x+y*y)/2)) continue;
        if(one(x,y,bound)) return 0;
    }
    return 0;
}

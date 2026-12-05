#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Matrix = std::array<int, 4>;

uint64_t key(const Matrix& m, int n) {
    uint64_t k = 0;
    for (int v : m) k = k * n + v;
    return k;
}

uint64_t signed_or_projective(const Matrix& m, int n, bool projection) {
    auto k = key(m,n);
    if (!projection) return k;
    Matrix neg = m;
    for (int& v : neg) v = v ? n-v : 0;
    return std::min(k,key(neg,n));
}

int odd_girth(int n, bool projection) {
    std::vector<Matrix> layer{{1,0,0,1}};
    std::unordered_map<uint64_t,int> distances{{key(layer.front(),n),0}};
    for (int d=0; !layer.empty(); ++d) {
        std::vector<Matrix> next;
        for (auto m : layer) {
            auto [a,b,c,e] = m;
            std::array<Matrix,4> moves{{
                {b,(n-a)%n,e,(n-c)%n},
                {(n-b)%n,a,(n-e)%n,c},
                {a,(a+b)%n,c,(c+e)%n},
                {a,(b+n-a)%n,c,(e+n-c)%n}
            }};
            for (auto w : moves) {
                auto id=signed_or_projective(w,n,projection);
                auto [pos,fresh]=distances.emplace(id,d+1);
                if (fresh) next.push_back(w);
                else if (pos->second==d) return 2*d+1;
            }
        }
        layer=std::move(next);
    }
    return 0;
}

int main(int argc,char** argv) {
    for (int i=1;i<argc;i++) {
        int n=std::stoi(argv[i]);
        if(n<2||n>65535) throw std::invalid_argument("2 <= n <= 65535 required");
        int signed_girth=odd_girth(n,false), projected_girth=odd_girth(n,true);
        if(signed_girth!=projected_girth) throw std::runtime_error("sign-cover mismatch");
        std::cout<<n<<" "<<signed_girth<<" "<<projected_girth<<std::endl;
    }
}

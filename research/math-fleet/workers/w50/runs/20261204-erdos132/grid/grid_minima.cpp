// Compile with g++ -O3 -std=c++17. Input consists of Gram triples from gram_forms.py.
// A Gray-code traversal visits each point subset once. Incremental edge counts
// are checked by requiring the spectrum to contain exactly choose(n,2) pairs
// whenever a new minimum is found.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

struct Example {
    int rare = 1000000;
    int a = 0, b = 0, c = 0;
    std::uint32_t mask = 0;
    std::map<int,int> spectrum;
};

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int side = std::atoi(argv[1]), points = side*side;
    if (side < 2 || side > 5) return 2;
    std::vector<Example> minimum(points+1);
    int a,b,c, forms = 0;
    while (std::cin >> a >> b >> c) {
        if (a<=0 || b*b>=4*a*c) return 2;
        ++forms;
        std::array<std::array<int,25>,25> colour{};
        std::map<int,int> indices;
        for (int i=0; i<points; ++i) for (int j=0; j<i; ++j) {
            int x=i%side-j%side, y=i/side-j/side;
            int q=a*x*x+b*x*y+c*y*y;
            int next=indices.size();
            auto it=indices.emplace(q,next).first;
            colour[i][j]=colour[j][i]=it->second;
        }
        std::vector<int> count(indices.size(),0);
        std::uint32_t mask=0, end=1U<<points;
        int n=0;
        for (std::uint32_t step=1; step<end; ++step) {
            int p=__builtin_ctz(step);
            std::uint32_t bit=1U<<p;
            int sign=(mask&bit)? -1:1;
            mask ^= bit;
            n += sign;
            for (auto remaining=mask&~bit; remaining; remaining &= remaining-1)
                count[colour[p][__builtin_ctz(remaining)]] += sign;
            if (n < 4) continue;
            int rare=0;
            for (auto t: count) {
                rare += (t>0 && t<=n);
                if (rare >= minimum[n].rare) break;
            }
            if (rare < minimum[n].rare) {
                Example witness{rare,a,b,c,mask,{}};
                int sum=0;
                for (auto [q,i]: indices) if (count[i]) {
                    witness.spectrum.emplace(q,count[i]);
                    sum+=count[i];
                }
                if (sum != n*(n-1)/2) return 3;
                minimum[n]=witness;
            }
        }
    }
    std::cout<<"side "<<side<<" forms "<<forms<<" subsets_per_form "<<(1U<<points)<<"\n";
    for (int n=4;n<=points;++n) {
        const Example& v=minimum[n];
        std::cout<<"n "<<n<<" minimum "<<v.rare<<" gram "<<v.a<<" "<<v.b<<" "<<v.c
                 <<" mask "<<v.mask<<" q:multiplicity";
        for (auto [q,m]: v.spectrum) std::cout<<" "<<q<<":"<<m;
        std::cout<<"\n";
    }
}

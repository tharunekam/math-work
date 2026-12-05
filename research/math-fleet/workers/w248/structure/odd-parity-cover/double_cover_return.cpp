#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <limits>
#include <stdexcept>

using Count = std::uint64_t;
using Key = std::uint64_t;

struct Node {
    Key key;
    int distance;
    Count ways;
};

struct Result {
    int length;
    Count words;
};

Result cover_return(int n, bool projective) {
    auto pack = [n](int a, int b, int c, int d) -> Key {
        return ((Key(a) * n + b) * n + c) * n + d;
    };
    auto negative = [n](int a) { return a == 0 ? 0 : n - a; };
    auto vertex = [&](int a, int b, int c, int d, int sheet) {
        Key base = pack(a,b,c,d);
        if (projective) base = std::min(base, pack(negative(a),negative(b),negative(c),negative(d)));
        return base * 2 + sheet;
    };
    const Key start = vertex(1,0,0,1,0), target = start + 1;
    std::unordered_map<Key,std::size_t> index{{start,0}};
    std::vector<Node> queue{{start,0,Count(1)}};
    int terminal = -1;
    for (std::size_t pos=0; pos<queue.size(); ++pos) {
        const int depth=queue[pos].distance;
        if (depth==terminal) break;
        const Count count=queue[pos].ways;
        Key q=queue[pos].key;
        const int sheet=1-int(q%2);
        q/=2;
        const int d=q%n; q/=n;
        const int c=q%n; q/=n;
        const int b=q%n, a=q/n;
        std::array<Key,4> moves{
            vertex(b,negative(a),d,negative(c),sheet),
            vertex(a,(a+b)%n,c,(c+d)%n,sheet),
            vertex(a,(b+n-a)%n,c,(d+n-c)%n,sheet),
            vertex(negative(b),a,negative(d),c,sheet)
        };
        for (int i=0; i<(projective?3:4); ++i) {
            const Key x=moves[i];
            const auto [it,inserted]=index.emplace(x,queue.size());
            if (inserted) queue.push_back({x,depth+1,count});
            else if (queue[it->second].distance==depth+1) {
                auto& ways=queue[it->second].ways;
                if (count>std::numeric_limits<Count>::max()-ways) throw std::overflow_error("shortest-word multiplicity");
                ways+=count;
            }
            if (x==target) terminal=depth+1;
        }
    }
    const Node& found=queue.at(index.at(target));
    return {found.distance,found.ways};
}

int main(int argc, char** argv) {
    const int greatest=argc==2?std::atoi(argv[1]):65;
    std::cout<<"n,odd_systole,signed_words,projective_words\n";
    for(int n=3;n<=greatest;n+=2) {
        const auto sig=cover_return(n,false), proj=cover_return(n,true);
        if (sig.length!=proj.length || sig.length%2!=1) return 1;
        std::cout<<n<<','<<sig.length<<','<<sig.words<<','<<proj.words<<'\n';
    }
}

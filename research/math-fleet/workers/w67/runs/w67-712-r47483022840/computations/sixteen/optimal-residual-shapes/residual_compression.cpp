#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

// At a blank pair i,j the cubic score is convex along x_i+x_j fixed if
// every active ordinary witness ijk also has directions i->k and j->k.
// Then one of the two endpoint supports attains at least the old score.
int main(int argc,char** argv) {
    if (argc!=4) return 2;
    int n=std::stoi(argv[1]);
    if (n<3 || n>18) return 2;
    const unsigned full=(1u<<n)-1;
    std::ifstream ordinary(argv[2]), assignments(argv[3]);
    if (!ordinary || !assignments) return 3;
    std::vector<std::string> roster;
    std::string word;
    while (std::getline(ordinary,word)) roster.push_back(word);
    int position=0;
    std::cout<<"assignment\tclass\tbest_terminal_order\tmaximum_irreducible_order\n";
    while (std::getline(assignments,word)) {
        std::istringstream in(word);
        int c;
        std::array<unsigned,18> rows{};
        if (!(in>>c)) return 4;
        for (int i=0;i<n;++i) if (!(in>>rows[i])) return 4;
        const std::string &bits=roster.at(c);
        unsigned edge[18][18]={};
        int at=0;
        for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) for (int k=j+1;k<n;++k)
            if (bits.at(at++)=='1') {
                edge[i][j]|=1u<<k;
                edge[i][k]|=1u<<j;
                edge[j][k]|=1u<<i;
            }
        struct Pair { unsigned a,b,witness; };
        std::vector<Pair> pairs;
        for (int i=0;i<n;++i) for (int j=i+1;j<n;++j)
            if (!(rows[i]>>j&1) && !(rows[j]>>i&1))
                pairs.push_back({1u<<i,1u<<j,edge[i][j]&~(rows[i]&rows[j])});
        std::vector<unsigned char> best(full+1);
        int irreducible=0;
        for (unsigned S=1;S<=full;++S) {
            int width=std::popcount(S);
            bool reduced=false;
            for (auto p:pairs) {
                if (!(S&p.a) || !(S&p.b) || (S&p.witness)) continue;
                reduced=true;
                width=std::min(width, static_cast<int>(std::max(best[S^p.a],best[S^p.b])));
            }
            best[S]=width;
            if (!reduced) irreducible=std::max(irreducible,width);
        }
        std::cout<<position++<<'\t'<<c<<'\t'<<int(best[full])<<'\t'<<irreducible<<'\n';
    }
}

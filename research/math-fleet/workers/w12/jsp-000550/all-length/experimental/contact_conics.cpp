#include <array>
#include <cassert>
#include <iostream>

constexpr int prime = 1009;
using Row = std::array<int,6>;
std::array<std::array<Row,10>,25> jets;
std::array<int,25> mult{};
std::array<int,prime> inverses{};
int tested = 0;

int constraint_rank() {
    std::array<Row,6> pivots{};
    int rank=0;
    for (int t=0;t<25;++t) {
        int needed=mult[t];
        for (int degree=0;degree<needed;++degree) {
            Row row=jets[t][degree];
            for (int j=0;j<6;++j) {
                int z=row[j];
                if (!z) continue;
                if (!pivots[j][j]) {
                    int inv=inverses[z];
                    for (int h=j;h<6;++h) pivots[j][h]=row[h]*inv%prime;
                    if (++rank==6) return rank;
                    break;
                }
                for (int h=j+1;h<6;++h)
                    row[h]=(row[h]+(prime-z)*pivots[j][h])%prime;
            }
        }
    }
    return rank;
}

void visit(int remaining,int low) {
    if (!remaining) {
        ++tested;
        int rank=constraint_rank();
        if (rank<6) {
            std::cout << rank;
            for(int e=0;e<25;++e) for(int m=0;m<mult[e];++m)
                std::cout << ' ' << e;
            std::cout << '\n';
        }
        return;
    }
    for (int e=low;e<25;++e) {
        mult[e]+=2;
        visit(remaining-1,e);
        mult[e]-=2;
    }
}

int main() {
    for (int i=1;i<prime;++i)
        for (int j=1;j<prime;++j)
            if (i*j%prime==1) { inverses[i]=j; break; }
    for (auto &node:jets) for (auto &row:node) for (auto &z:row) {
        if (!(std::cin>>z) || z<0 || z>=prime) return 1;
    }
    int mask;
    while(std::cin >> mask) {
        int degree=10;
        for(int e=0;e<25;++e) {
            mult[e]=(mask>>e)&1;
            degree-=mult[e];
        }
        assert(degree>=0 && degree%2==0);
        visit(degree/2,0);
    }
    std::cout << "tested " << tested << '\n';
}

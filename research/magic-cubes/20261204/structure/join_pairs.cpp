#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using U = std::uint64_t;
constexpr U p = (U(1)<<61)-1;
struct Signature { U value, inverse; };
struct Record { U key, pair; };
U multiply(U a, U b) {
    __uint128_t product = __uint128_t(a)*b;
    U reduced = U(product & p) + U(product >> 61);
    return reduced >= p ? reduced - p : reduced;
}
int main(int argc,char** argv) {
    if (argc!=2) return 2;
    std::ifstream input(argv[1]);
    std::vector<Signature> roots;
    std::vector<U> starts{0};
    U size, pairs=0;
    while (input>>size) {
        for (U i=0;i<size;i++) {
            Signature s;
            if (!(input>>s.value>>s.inverse) || multiply(s.value,s.inverse)!=1) return 3;
            roots.push_back(s);
        }
        pairs += size*(size-1)/2;
        starts.push_back(roots.size());
    }
    if (!input.eof() || roots.size() >= (U(1)<<32)) return 4;
    unsigned bits=0;
    while ((pairs >> bits) > 18000000) ++bits;
    U writes=0,matches=0;
    for (U stripe=0;stripe<(U(1)<<bits);stripe++) {
        std::vector<Record> records;
        records.reserve((pairs>>bits)+1000);
        for (size_t h=1;h<starts.size();h++) {
            for (U i=starts[h-1];i<starts[h];i++) {
                for (U j=i+1;j<starts[h];j++) {
                    U key=multiply(roots[j].value,roots[i].inverse);
                    if (key>>(61-bits)==stripe) records.push_back({key,(i<<32)|j});
                }
            }
        }
        writes+=records.size();
        std::sort(records.begin(),records.end(),[](Record a,Record b) {
            return a.key<b.key;
        });
        for (size_t i=0;i<records.size();) {
            size_t j=i+1;
            while (j<records.size() && records[j].key==records[i].key) j++;
            for (size_t a=i;a<j;a++) for (size_t b=a+1;b<j;b++) {
                std::cout<<records[a].pair<<' '<<records[b].pair<<'\n';
                matches++;
            }
            i=j;
        }
    }
    std::cerr<<starts.size()-1<<" groups, "<<pairs<<" pair comparison records, "
             <<matches<<" matching pairs of records, "<<(U(1)<<bits)<<" stripes\n";
    return writes==pairs?0:5;
}

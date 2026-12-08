#include <vector>
#include <string>
#include <unordered_map>

static bool clean45(U64 board) {
    for (unsigned d = 1; d <= 14; ++d)
        if (board & (board >> d) & (board >> (2*d)) & (board >> (3*d))) return false;
    return true;
}
int main(int argc, char **argv) {
    if (argc != 1 || !std::ifstream("short-cap12.bin", std::ios::binary).read((char*)small,sizeof small)) return 2;
    std::puts("suffix\tbare\tpairs\ttried\tmax_front\tleftover\tfailed_singletons\tresidual_fronts\tphysical_right20");
    std::vector<unsigned> nine;
    for (unsigned f=0; f<(1U<<22); ++f)
        if (std::popcount(f)==9 && clean45(f)) nine.push_back(f);
    for (unsigned s=0; s<(1U<<23); ++s) {
        if (std::popcount(s)!=12 || !clean(s)) continue;
        U64 base=U64(s)<<22;
        unsigned trials=0, pair_count=0, max_front=0, leftover=0, unresolved=0, bad=0;
        U64 specimen=0;
        auto check=[&](unsigned front) {
            ++trials; nodes=0;failed=0;
            auto w=Word(base|front);
            return search(w,permitted(w));
        };
        bool bare=check(0);
        if (!bare) {
            if (std::popcount(failed)>=20 && clean45(failed)) {
                Word board=base|(Word(failed)<<45);
                bool good=true;
                for(int d=1;d<30;++d)
                    if(board&(board>>d)&(board>>(2*d))&(board>>(3*d))) good=false;
                if(good) specimen=failed;
            }
            for (unsigned i=0;i<22;++i)
                if(clean45(base|(1U<<i)) && !check(1U<<i)) bad |= 1U<<i;
            max_front=1;
            if(std::popcount(bad)>=9) {
                std::unordered_map<unsigned,bool> memo;
                for(unsigned front:nine) {
                    if((front&bad)!=front || !clean45(base|front)) continue;
                    ++unresolved;
                    bool solved=false;
                    for(unsigned k=2;k<=9 && !solved;++k) {
                        for(unsigned t=front;t;t=(t-1)&front) {
                            if(std::popcount(t)!=int(k)) continue;
                            auto [it,fresh]=memo.emplace(t,false);
                            if(fresh) { it->second=check(t); if(k==2 && it->second) ++pair_count; }
                            if(it->second){max_front=std::max(max_front,k);solved=true;break;}
                        }
                    }
                    if(!solved) ++leftover;
                }
            }
        }
        std::printf("%u\t%d\t%u\t%u\t%u\t%u\t%u\t%u\t%llu\n",s,int(bare),pair_count,trials,max_front,leftover,bad,unresolved,specimen);
    }
}

#include "census.hpp"

struct Layer {
    std::vector<unsigned char> exact;
    std::vector<unsigned char> hasSubset;
    Layer() : exact(full+1), hasSubset(full+1) {}
    void close() {
        hasSubset=exact;
        for(unsigned step=1;step<=full;step*=2)
            for(unsigned start=0;start<=full;start+=2*step)
                for(unsigned i=0;i<step;++i)
                    hasSubset[start+step+i] |= hasSubset[start+i];
    }
    void summary(const char* label) const {
        std::array<unsigned,23> sizes{};
        size_t total=0,unique=0;
        for(unsigned m=0;m<=full;++m) {
            if(!exact[m])continue;
            ++total;
            bool minimal=true;
            for(unsigned s=m;s;s&=s-1)
                if(hasSubset[m^(s&-s)]){minimal=false;break;}
            if(minimal){++unique;++sizes[std::popcount(m)];}
        }
        std::cout<<label<<" distinct "<<total<<" minimal "<<unique<<" sizes";
        for(auto count:sizes)std::cout<<' '<<count;
        std::cout<<'\n';
    }
};
int main(int argc,char** argv) {
    Layer fronts,bans,feasibleFront,feasibleBan;
    scan(argc,argv,[&](Word w){fronts.exact[front(w)]=1;bans.exact[banned(w)]=1;});
    fronts.close();bans.close();fronts.summary("all_fronts");bans.summary("all_bans");
    scan(argc,argv,[&](Word w){
        unsigned m=front(w),s=banned(w);
        if(fronts.hasSubset[full^s] && bans.hasSubset[full^m]){
            feasibleFront.exact[m]=1;feasibleBan.exact[s]=1;
        }
    });
    feasibleFront.close();feasibleBan.close();
    feasibleFront.summary("two_separate_tests_fronts");
    feasibleBan.summary("two_separate_tests_bans");
}

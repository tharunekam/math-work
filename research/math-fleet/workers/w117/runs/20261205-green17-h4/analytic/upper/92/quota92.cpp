#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <array>
#include <vector>
#include <algorithm>

using U=__uint128_t;
using B=std::uint32_t;
using Counts=std::array<int,4>;
U nodes=0;
int cap_mode=0;
std::vector<unsigned char> cap;

void sets(unsigned pos,B red,B blocked) {
    if(pos==23){cap[red]=std::popcount(red);return;}
    sets(pos+1,red,blocked);
    if(blocked&(B(1)<<pos))return;
    B next=blocked;
    for(B v=red;v;v&=v-1){unsigned j=2*pos-std::countr_zero(v);if(j<23)next|=B(1)<<j;}
    sets(pos+1,red|(B(1)<<pos),next);
}

int capacity(B mask) {return cap_mode?cap[mask]:std::popcount(mask);}

bool dfs(const Counts &counts,int band,int n,int need,U left,U blocked) {
    ++nodes;
    if(!need){
        if(band==3)return true;
        return dfs(counts,band+1,23,counts[band+1],left<<n,blocked>>n);
    }
    B open=B(~blocked)&((B(1)<<n)-1);
    if(capacity(open)<need)return false;
    if(cap_mode==2){
        for(unsigned j=band+1;j<4;++j){
            B usable=B(~(blocked>>(n+23*(j-band-1))))&((B(1)<<23)-1);
            if(capacity(usable)<counts[j])return false;
        }
    }
    int skipped=std::countr_zero(open);
    n-=skipped;left<<=skipped;blocked>>=skipped;
    return dfs(counts,band,n-1,need,left<<1,blocked>>1)
        || dfs(counts,band,n-1,need-1,(left<<1)|2,(blocked|left)>>1);
}

int main(int argc,char**argv){
    if(argc<4)return 1;
    int a=std::atoi(argv[1]),b=std::atoi(argv[2]);cap_mode=std::atoi(argv[3]);
    if(cap_mode){
        cap.assign(1<<23,0);sets(0,0,0);
        for(int i=0;i<23;++i)
            for(B base=0;base<(1<<23);base+=B(2)<<i)
                for(B j=base;j<base+(B(1)<<i);++j)
                    cap[j+(B(1)<<i)]=std::max(cap[j+(B(1)<<i)],cap[j]);
    }
    std::uint64_t total=0;
    for(int p=a-9;p<=9;++p)for(int q=b-9;q<=9;++q){Counts qs={p,a-p,q,b-q};nodes=0;
        bool yes=dfs(qs,0,23,p,0,0);
        std::printf("%d,%d,%d,%d: %d %llu\n",p,a-p,q,b-q,int(yes),(unsigned long long)nodes);
        if(yes)return 2;total+=nodes;std::fflush(stdout);
    }
    std::printf("total %llu\n",(unsigned long long)total);
}

#include <bit>
#include <initializer_list>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
using U=__uint128_t;
using B=std::uint64_t;
std::uint64_t visits=0;
bool search(int n,int k,U left,U blocked,int next,int final){
    ++visits;
    if(!k){
        if(next>=0)return search(23,next,left<<n,blocked>>n,-1,final);
        if(final>=0)return search(46,final,left<<n,blocked>>n,-1,-1);
        return true;
    }
    B open=(B(~blocked))&((B(1)<<n)-1);
    if(std::popcount(open)<k)return false;
    unsigned z=std::countr_zero(open);
    n-=z;left<<=z;blocked>>=z;
    return search(n-1,k,left<<1,blocked>>1,next,final)
      || search(n-1,k-1,(left<<1)|2,(blocked|left)>>1,next,final);
}
int main(){
    for(int a:{16,15}){
        int b=29-a;
        for(int p=a-9;p<=9;++p){
            visits=0;
            bool ok=search(23,p,0,0,a-p,b);
            std::printf("%d,%d,%d: %d %llu\n",p,a-p,b,(int)ok,(unsigned long long)visits);
            std::fflush(stdout);
            if(ok)return 1;
        }
    }
}

#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <algorithm>
using Word = unsigned __int128;
using U64 = unsigned long long;
// Coordinates 0 through 44 are the known left half. The right board starts at 45.
constexpr Word one=1;
constexpr U64 right=(1ULL<<45)-1;
static unsigned char small[4096], cache[1U<<23];
// The nine layouts and initial ceiling are ShortCapacity.value from the pinned H1 source.
int cap23(unsigned mask){
    auto &slot=cache[mask];
    if(slot) return slot-1;
    int best=(mask < (1U<<22)) ? 13 : 14;
    static const int layouts[9][4]={{11,12},{12,11},{5,12,6},{6,12,5},{8,8,7},{11,11,1},{12,10,1},{10,12,1},{5,12,5,1}};
    for(const auto &parts:layouts){
        unsigned value=mask; int sum=0;
        for(auto k:parts){ if(!k)break; sum+=small[value & ((1U<<k)-1)]; value>>=k; }
        best=std::min(best,sum);
    }
    slot=best+1;return best;
}
unsigned compact(U64 x){
    x&=0x5555555555555555ULL; x=(x|(x>>1))&0x3333333333333333ULL;
    x=(x|(x>>2))&0x0f0f0f0f0f0f0f0fULL; x=(x|(x>>4))&0x00ff00ff00ff00ffULL;
    x=(x|(x>>8))&0x0000ffff0000ffffULL; return unsigned((x|(x>>16))&0xffffffff);
}
// Test the two contiguous cuts and the single even/odd cut.
bool packs(U64 board){
    constexpr unsigned m=(1U<<22)-1;
    return cap23(board&m)+cap23(board>>22)<=19 || cap23(board&(m*2+1))+cap23(board>>23)<=19 || cap23(compact(board))+cap23(compact(board>>1))<=19;
}
// Remove all sites that would complete a four-term progression in the initial word.
U64 permitted(Word w){
    Word ban=0;
    for(int d=1;d<=29;d++){
        ban|=((w>>d)&(w>>(2*d))&(w>>(3*d))) | ((w<<d)&(w>>d)&(w>>(2*d))) |
          ((w<<(2*d))&(w<<d)&(w>>d)) | ((w<<(3*d))&(w<<(2*d))&(w<<d));
    }return right & ~(U64)(ban>>45);
}
U64 nodes, failed;
bool search(Word known,U64 board){
    ++nodes;
    if(packs(board))return true;
    U64 unknown=board&~(U64)(known>>45); if(!unknown){failed=(U64)(known>>45); return false;}
    int bit=std::countr_zero(unknown), j=bit+45;
    U64 pivot=1ULL<<bit;
    if(!search(known,board^pivot))return false;
    U64 blocked=0;
    // The pivot order is increasing, so each newly forbidden site lies ahead of the pivot.
    for(int d=1;j+d<90 && 2*d<=j;d++)
        if((known&(one<<(j-d))) && (known&(one<<(j-2*d))))blocked|=1ULL<<(bit+d);
    return search(known|(one<<j),board&~blocked);
}
bool clean(unsigned w){for(int d=1;d<=7;d++) if(w&(w>>d)&(w>>(2*d))&(w>>(3*d)))return false;return true;}
int main(int argc,char **argv){
    if(argc!=2 || !std::ifstream("short-cap12.bin",std::ios::binary).read((char*)small,sizeof small))return 2;
    int rank=std::atoi(argv[1]);
    if(rank==-1){
        for(int i=-1;i<22;i++){Word w=(Word)(2999143)<<22;if(i>=0)w|=one<<i;
            nodes=0;failed=0;bool ok=search(w,permitted(w));
            std::printf("%d %d %llu %llu\n",i,int(ok),nodes,failed);}
        return 0;
    }
    for(unsigned w=0;w<(1U<<23);w++)if(std::popcount(w)==rank && clean(w)){
        Word known=(Word)w<<22;nodes=0;
        bool ok=search(known,permitted(known));
        std::printf("%u %d %llu\n",w,int(ok),nodes);
    }
}

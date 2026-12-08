#include <bit>
#include <unordered_map>

constexpr Nat allAnchors=(Nat(1)<<47)-1;
struct Orbit { int length=0; std::array<int,46> power{}; };
std::array<Orbit,32> orbits;
std::unordered_map<Nat,Nat> exponentMasks;
struct Totals {
    Nat nodes=0, expansions=0, rankTests=0, cofactorTests=0, orbitTerms=0;
    Nat zeroWithRankSurvivor=0, propagated=0, complete=0, pivotCalls=0;
    std::array<Nat,12> depths{}, popBefore{}, popAfter{};
};
static Totals total;

static Nat exponentMask(int p,int period,int rank) {
    const Nat key=(Nat(p)<<40)|(Nat(period)<<20)|Nat(rank);
    if(auto it=exponentMasks.find(key);it!=exponentMasks.end())return it->second;
    const int g=std::gcd(orbits[p].length,period);
    Nat result=0;
    for(int e=rank%g;e<orbits[p].length;e+=g)result|=Nat(1)<<e;
    exponentMasks.emplace(key,result);
    return result;
}

static Nat pivotMask(const Position&s,int len,int j,int low,int high,Nat allowed,bool &survivedRanks) {
    const Point pivot=s[j]; const Orbit &orbit=orbits[pivot.prime];
    const int cap=35-std::min(pivot.position-low,high-pivot.position);
    Nat known=1,found=0;
    std::array<const Test*,10> ts{};int nt=0;
    for(int k=len-1;k>=0;k--)if(k!=j) {
        const Test &t=tests[pivot.prime][s[k].prime][pivot.position-s[k].position+35];
        known*=t.factor;
        if(t.period)ts[nt++]=&t;
    }
    ++total.pivotCalls;
    for(Nat u:choices[len][cap]) {
        ++total.cofactorTests;
        const Nat c=known*u;
        std::array<int,10> ranks{};
        bool pass=true;
        Nat es=(Nat(1)<<orbit.length)-1;
        for(int k=0;k<nt&&pass;k++) {
            ++total.rankTests;
            const Test &t=*ts[k];const int r=t.rank_for_unit[c/t.factor%t.modulus];
            ranks[k]=r;pass=r<t.period;
            for(int h=0;h<k&&pass;h++) {
                const int g=std::gcd(t.period,ts[h]->period);
                pass=(r%g==ranks[h]%g);
            }
            if(pass)es&=exponentMask(pivot.prime,t.period,r);
        }
        if(!pass)continue;
        survivedRanks=true;
        const int unit=c%47;
        while(es) {
            int e=std::countr_zero(es);es&=es-1;
            int r=(orbit.power[e]*unit+47-pivot.position)%47;
            found|=Nat(1)<<r;
            ++total.orbitTerms;
        }
        if((found&allowed)==allowed)return allowed;
    }
    return found&allowed;
}

static void descendAnchors(Position &s,int len,Nat allowed) {
    ++total.nodes;++total.depths[len];
    int low=s[0].position,high=low;
    for(int j=1;j<len;j++){low=std::min(low,s[j].position);high=std::max(high,s[j].position);}
    Nat mask=allowed;
    total.popBefore[len]+=std::popcount(mask);
    for(int j=len-1;j>=0&&mask;j--){
        bool alive=false;mask=pivotMask(s,len,j,low,high,mask,alive);
        if(!mask&&alive)++total.zeroWithRankSurvivor;
    }
    total.popAfter[len]+=std::popcount(mask);
    if(!mask)return;
    if(len==11){++total.complete;return;}
    ++total.expansions;
    if(mask!=allowed)++total.propagated;
    for(int x=high-35;x<=low+35;x++)if(allowable(s,len,x)) {
        s[len]={owners[len],x};descendAnchors(s,len+1,mask);
    }
}

int main(int argc,char**argv) {
    if(argc!=4)return 2;
    std::ifstream in(argv[1]);prepare(in);
    int first=std::stoi(argv[2]),last=std::stoi(argv[3]);
    if(first<25||last>34||first>last)return 2;
    for(int p:owners) {
        Orbit &o=orbits[p];int a=1;
        do{o.power[o.length++]=a;a=a*p%47;}while(a!=1);
    }
    for(int i=first;i<=last;i++){
        total={};
        Position s{};s[0]={2,0};s[1]={3,i-35};
        for(int x=-35;x<=35;x++)if(allowable(s,2,x)){s[2]={23,x};descendAnchors(s,3,allAnchors);}
        std::cout<<"{\"seed\":"<<i<<",\"nodes\":"<<total.nodes<<",\"expanded\":"<<total.expansions
          <<",\"rank_tests\":"<<total.rankTests<<",\"cofactors\":"<<total.cofactorTests
          <<",\"orbit_terms\":"<<total.orbitTerms<<",\"pivot_calls\":"<<total.pivotCalls
          <<",\"killed_after_rank_survivor\":"<<total.zeroWithRankSurvivor
          <<",\"successful_mask_shrinks\":"<<total.propagated<<",\"complete_survivors\":"<<total.complete
          <<",\"depths\":[";
        for(int k=3;k<=11;k++)std::cout<<(k==3?"":",")<<total.depths[k];
        std::cout<<"]}"<<std::endl;
        if(total.complete)return 3;
    }
}

// Solve prescribed ridge-excess and vertex-degree conditions for a closed four-dimensional carrier.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#define main sym_original_main
#include "four_cycle_units.cpp"
#undef main
using W=unsigned __int128;
int first(W x){auto l=std::uint64_t(x);return l?std::countr_zero(l):64+std::countr_zero(std::uint64_t(x>>64));}
int size(W x){return std::popcount(std::uint64_t(x))+std::popcount(std::uint64_t(x>>64));}
struct Profile {
    int f,T;std::array<int,135> maxdeg{},deg{};std::array<int,9> minvertex{};
    std::array<W,135> co{};std::array<std::array<int,10>,126>sides{};
    std::array<int,512> idx{};std::vector<int> tets,facets,active;
    std::uint64_t nodes=0,completed=0,units=0,deficient=0,unresolved=0;
    void init(std::array<int,512> const& excess){
        int excess_sum=0,cap_sum=0;
        for(unsigned r=0;r<512;++r)if(std::popcount(r)==4){
            int i=tets.size();idx[r]=i;tets.push_back(r);maxdeg[i]=2+excess[r];excess_sum+=excess[r];}
        T=(5*f-excess_sum)/2;int bound=T-f-10;
        for(int v=0;v<9;++v){int e=0;for(int r:tets)if(r>>v&1)e+=excess[r];
            maxdeg[126+v]=(2*bound+e)/4;
            cap_sum+=maxdeg[126+v];}
        for(int v=0;v<9;++v)minvertex[v]=maxdeg[126+v]-(cap_sum-5*f);
        for(unsigned t=0;t<512;++t)if(std::popcount(t)==5){
            int j=facets.size(),k=0;facets.push_back(t);
            for(unsigned b=t;b;b&=b-1){unsigned bit=b&-b;int r=idx[t^bit],v=126+std::countr_zero(bit);
                sides[j][k++]=r;sides[j][k++]=v;co[r]|=W(1)<<j;co[v]|=W(1)<<j;}}
    }
    void emit(){++completed;std::vector<int> F;for(int i:active)F.push_back(facets[i]);
        for(int v=0;v<9;++v)if(apex(F,v)){++units;return;}
        for(int p:{2,3,5,7,11,13})if(rank_top(F,p)<f){++deficient;return;}
        ++unresolved;for(int t:F)std::cout<<t<<" ";std::cout<<"\n";
    }
    void search(W available){
        ++nodes;int left=f-active.size(),required=0,best=100;W opts=0;
        if(size(available)<left)return;
        for(int r=0;r<135;++r){int need;
            if(r>=126)need=std::max(0,minvertex[r-126]-deg[r]);
            else need=(maxdeg[r]>2||deg[r])?maxdeg[r]-deg[r]:0;
            if(!need)continue;
            W c=co[r]&available;int amount=size(c);
            if(amount<need||left<need)return;if(r<126)required+=need;
            if(amount-need<best){best=amount-need;opts=c;}
        }
        if(required>5*left)return;
        if(!left){if(best==100)emit();return;}
        if(best==100)opts=available;
        while(opts){int j=first(opts);W b=W(1)<<j;opts^=b;available^=b;W next=available;
            bool ok=true;for(int r:sides[j]){if(++deg[r]>maxdeg[r])ok=false;else if(deg[r]==maxdeg[r])next&=~co[r];}
            active.push_back(j);if(ok)search(next);active.pop_back();for(int r:sides[j])--deg[r];}
    }
};
int main(int argc,char**argv){
    if(argc<4)return 2;int f=std::atoi(argv[1]),profile=std::atoi(argv[2]),extra=std::atoi(argv[3]);
    std::array<int,512> excess{};int U=(1<<6)-1;
    if(profile==0){
        for(int i=3;i<argc;++i){int r=std::atoi(argv[i]);if(r<0||r>=512||std::popcount(unsigned(r))!=4)return 2;++excess[r];}
    }else if(profile==8){int A=3,B=60;
        for(int r=0;r<=U;++r)if(std::popcount(unsigned(r))==4&&std::popcount(unsigned((U^r)&A))==1&&std::popcount(unsigned((U^r)&B))==1)excess[r]=1;
    }else if(profile>=11&&profile<=13){int k=profile-10;
        int P=31,Q=(1<<k)-1;for(int i=0;i<5-k;++i)Q|=1<<(5+i);
        for(int t:{P,Q})for(unsigned b=t;b;b&=b-1)++excess[t^(b&-b)];
    }else return 2;
    if(profile!=0 && extra){if(extra>=512||extra<=0||std::popcount(unsigned(extra))!=4)return 2;excess[extra]+=2;}
    Profile s;s.f=f;s.init(excess);s.search((W(1)<<126)-1);
    std::cerr<<f<<" "<<profile<<" "<<extra<<" "<<s.T<<" "<<s.nodes<<" "<<s.completed<<" "<<s.units<<" "<<s.deficient<<" "<<s.unresolved<<"\n";
}

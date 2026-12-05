// Lift every 19-tetra vertex link under the full nine-point closed-carrier valence constraints.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
#define main symmetry_verifier_entry
#include "four_cycle_units.cpp"
#undef main
using U=std::uint64_t;
struct Lift{
    std::array<int,78> target{},degree{};
    std::array<U,78> containing{};
    std::array<std::array<int,10>,56> incidences{};
    std::array<int,256> id{};std::vector<int> faces,chosen,caps;
    std::uint64_t visits=0,complete=0,certified=0,impossible=0,unresolved=0;
    void init(){
        int i=0;for(unsigned r=0;r<256;++r)if(std::popcount(r)==4){
            id[r]=i;target[i++]=(std::popcount(r&3u)==2&&std::popcount(r&28u)==2)?3:2;}
        for(int v=0;v<8;++v)target[70+v]=(v<5?19:17);
        for(int r:caps){++degree[id[r]];for(int v=0;v<8;++v)if(r>>v&1)++degree[70+v];}
        for(unsigned t=0;t<256;++t)if(std::popcount(t)==5){
            int j=faces.size(),l=0;faces.push_back(t);for(unsigned b=t;b;b&=b-1){
                auto bit=b&-b;int r=id[t^bit],v=70+std::countr_zero(bit);
                incidences[j][l++]=r;incidences[j][l++]=v;containing[r]|=U(1)<<j;containing[v]|=U(1)<<j;}
        }
    }
    void check(){
        ++complete;std::vector<int> full;for(int r:caps)full.push_back(256+r);for(int i:chosen)full.push_back(faces[i]);
        for(int v=0;v<9;++v)if(apex(full,v)){++certified;return;}
        for(int p:{2,3,5,7,11,13})if(rank_top(full,p)<33){++impossible;return;}
        ++unresolved;for(int t:full)std::cout<<t<<" ";std::cout<<"\n";
    }
    void search(U available){
        ++visits;int left=14-chosen.size(),need_rows=0,best=100;U opts=0;
        if(std::popcount(available)<left)return;
        for(int r=0;r<78;++r){
            int need=(r>=70||target[r]==3||degree[r])?target[r]-degree[r]:0;
            if(need<0)return;if(!need)continue;
            U choices=available&containing[r];int n=std::popcount(choices);if(n<need||left<need)return;
            if(r<70)need_rows+=need;
            if(n-need<best){best=n-need;opts=choices;}
        }
        if(need_rows>5*left)return;
        if(!left){if(best==100)check();return;}
        if(best==100)opts=available;
        while(opts){int i=std::countr_zero(opts);U bit=U(1)<<i;opts^=bit;available^=bit;
            U next=available;bool ok=true;for(int r:incidences[i]){
                ++degree[r];if(degree[r]>target[r])ok=false;if(degree[r]==target[r])next&=~containing[r];}
            chosen.push_back(i);if(ok)search(next);chosen.pop_back();for(int r:incidences[i])--degree[r];}
    }
};
int main(){
    std::array<U,6> totals{};int t;
    while(std::cin>>t){Lift s;s.caps.push_back(t);for(int j=1;j<19;++j){if(!(std::cin>>t))return 2;s.caps.push_back(t);}
        s.init();s.search((U(1)<<56)-1);++totals[0];totals[1]+=s.visits;totals[2]+=s.complete;totals[3]+=s.certified;totals[4]+=s.impossible;totals[5]+=s.unresolved;}
    std::cerr<<"links visits completions units rank_defects unresolved\n";for(U x:totals)std::cerr<<x<<" ";std::cerr<<"\n";
}

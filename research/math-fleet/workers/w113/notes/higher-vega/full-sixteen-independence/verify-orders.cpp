#include <algorithm>
#include <string>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

using Weight = std::array<int,16>;
using Count = std::int64_t;
using Wide = __int128_t;
bool largerFraction(Wide a,Wide b,Wide c,Wide d){
    const Wide small=(Wide(1)<<63)-1;
    if(a<=small && b<=small && c<=small && d<=small)return a*d>c*b;
    bool reverse=false;
    for(;;){
        Wide left=a/b,right=c/d;
        if(left!=right)return reverse?left<right:left>right;
        Wide r=a%b,s=c%d;
        if(!r||!s)return reverse?(!r && s):(!s && r);
        a=b;b=r;c=d;d=s;reverse=!reverse;
    }
}
std::string decimal(Wide a){
    if(!a)return "0";std::string out;
    while(a){out.push_back(char('0'+a%10));a/=10;}
    std::reverse(out.begin(),out.end());return out;
}
Wide divisor(Wide a,Wide b) {while(b){Wide r=a%b;a=b;b=r;}return a;}
const Weight sites{0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};
bool adjacent(int u,int v) {
    if(u>v)std::swap(u,v);
    if(u==v)return false;
    if(v<8)return v-u>=3 && v-u<=5;
    if(u<8)return v<14 && (v-8)%3==u/3;
    if(v<14)return v-u==1 || v-u==5;
    return u<14 ? (u-8)%2==v-14 : u==14 && v==15;
}
int sum(const Weight& a){
    Count total=std::accumulate(a.begin(),a.end(),Count(0));assert(total<=1000000000);return int(total);
}
struct Rule {int tickets;Weight order;};
struct Selection {Weight half{},neighbors{};};
int main(int argc,char** argv){
    assert(argc==3);
    std::ifstream input(argv[1]),rules(argv[2]);assert(input&&rules);
    int n,dim,k;input>>n>>dim;rules>>k;
    assert(n>0&&dim==16&&k>0&&k<1000);
    int edges=0;
    for(int i=0;i<16;i++){
        int mask;input>>mask;
        for(int j=0;j<16;j++){
            assert(bool(mask>>j&1)==adjacent(sites[i],sites[j]));
            if(i<j && adjacent(sites[i],sites[j]))edges++;
        }
    }
    assert(edges==41);
    std::vector<Rule> policy(k);Count total=0;
    for(auto &r:policy){
        rules>>r.tickets;assert(r.tickets>0);total+=r.tickets;
        int mask=0;for(int& site:r.order){rules>>site;assert(0<=site&&site<16);mask|=1<<site;}
        assert(rules&&mask==65535);
    }
    assert(total<=1100000);
    std::vector<int> mass(n);std::vector<std::vector<Selection>> choices(n,std::vector<Selection>(k));
    for(int i=0;i<n;i++){
        Weight v;for(int &x:v){input>>x;assert(input&&x>=0&&x<=1000000000);}
        mass[i]=sum(v);assert(0<mass[i]&&mass[i]<=1000000000);
        for(int r=0;r<k;r++){
            auto &entry=choices[i][r];int remaining=mass[i];
            for(int site:policy[r].order){entry.half[site]=std::min(remaining,2*v[site]);remaining-=entry.half[site];}
            assert(!remaining && sum(entry.half)==mass[i]);
            for(int j=0;j<16;j++){
                assert(0<=entry.half[j]&&entry.half[j]<=2*v[j]);
                for(int l=0;l<16;l++)if(adjacent(sites[j],sites[l]))entry.neighbors[j]+=entry.half[l];
            }
        }
    }
    Wide worstN=0,worstD=1;Count pairs=0;
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
        Wide cost=0,den=4*Wide(total)*mass[i]*mass[j];
        for(int r=0;r<k;r++){
            Count e=0;for(int h=0;h<16;h++)e+=Count(choices[i][r].half[h])*choices[j][r].neighbors[h];
            cost+=25*Wide(policy[r].tickets)*e;
        }
        assert(Wide(100000)*cost<=Wide(99999)*den);
        if(largerFraction(cost,den,worstN,worstD)){auto g=divisor(cost,den);worstN=cost/g;worstD=den/g;}
        pairs++;
    }
    std::cout<<"{\"rays\":"<<n<<",\"rules\":"<<k<<",\"tickets\":"<<total<<",\"pairs\":"<<pairs
        <<",\"worst_relative_cost\":["<<decimal(worstN)<<","<<decimal(worstD)<<"]}\n";
}

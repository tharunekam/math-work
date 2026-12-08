// Native producer of the pivot digits accepted by adammcarter's generic
// width-22 checker (PR 225442). Arithmetic mirrors parton69's A325480Modular.
// Only the externally selected seeds 25..34 are admitted.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Nat = std::uint64_t;
constexpr int width=36;
constexpr std::array<int,11> owners={2,3,23,11,13,5,7,17,19,29,31};
struct Table {int period; std::vector<int> ranks;};
struct Test {
    int factor=1, modulus=1, period=0;
    std::vector<int> rank_for_unit;
};
struct Point {int prime, position;};
using Position = std::array<Point,11>;
static Test tests[32][32][71];
static std::vector<Nat> choices[12][36];
static Nat visits=0, checks=0, expansions=0;
static int full_nodes=0;
static int max_digit=0;

static int inverse(int a,int m) {
    for(int j=0;j<m;j++) if(a*j%m==1)return j;
    throw std::runtime_error("nonunit prepared test");
}
static void prepare(std::istream &in) {
    std::map<std::pair<int,int>,Table> tables;
    int p,m,t;
    while(in>>p>>m>>t){
        std::vector<int> ranks(m);
        for(int& rank:ranks)if(!(in>>rank))throw std::runtime_error("truncated rank row");
        tables[{p,m}]={t,std::move(ranks)};
    }
    if(tables.empty())throw std::runtime_error("no packed ranks found");
    for(int p:owners)for(int q:owners)if(p!=q)for(int d=-35;d<=35;d++)if(d){
        Test &test=tests[p][q][d+35];
        int a=std::abs(d);
        while(a%q==0){test.factor*=q;a/=q;}
        int qpower=1;while(qpower<=35)qpower*=q;
        test.modulus=qpower/test.factor;
        auto it=tables.find({p,test.modulus});
        if(it==tables.end())continue;
        test.period=it->second.period;
        const int m=test.modulus;
        int r=(d/test.factor)%m; if(r<0)r+=m;
        const int inv=inverse(r,m);
        for(int u=0;u<m;u++){
            int raw=it->second.ranks[(inv*u)%m];
            test.rank_for_unit.push_back(raw<test.period?(test.period-raw)%test.period:test.period);
        }
    }
    for(int len=2;len<=11;len++)for(int cap=0;cap<=35;cap++){
        std::vector<Nat> divs={1};
        for(int j=len;j<11;j++){
            int q=owners[j];std::vector<Nat> next=divs;
            for(int power=q;power<=cap;power*=q)for(Nat v:divs)next.push_back(v*power);
            divs=std::move(next);
        }
        choices[len][cap]=std::move(divs);
    }
}
static bool dead(const Position &s,int len,int j,int low,int high){
    const Point pivot=s[j];
    const int cap=35-std::min(pivot.position-low,high-pivot.position);
    Nat known=1;
    std::array<const Test*,10> keep{};int count=0;
    for(int k=len-1;k>=0;k--)if(k!=j){
        const Test &tt=tests[pivot.prime][s[k].prime][pivot.position-s[k].position+35];
        known*=tt.factor;
        if(tt.period)keep[count++]=&tt;
    }
    for(Nat u:choices[len][cap]){
        const Nat c=known*u; bool possible=true;
        std::array<int,10> ranks{};
        for(int k=0;k<count&&possible;k++){
            ++checks;
            const Test &tt=*keep[k];
            const int rank=tt.rank_for_unit[(c/tt.factor)%tt.modulus];
            ranks[k]=rank;
            possible=(rank<tt.period);
            for(int h=0;h<k&&possible;h++){
                const int g=std::gcd(tt.period,keep[h]->period);
                possible=rank%g==ranks[h]%g;
            }
        }
        if(possible)return false;
    }
    return true;
}
static bool allowable(const Position&s,int len,int x){
    for(int j=0;j<len;j++)if(s[j].position==x||std::abs(s[j].position-x)>=width)return false;
    return true;
}
static const char digits[]="0123456789abcdef";
static void descend(Position&s,int len,std::string &data){
    ++visits;
    int low=s[0].position,high=low;
    for(int j=1;j<len;j++){low=std::min(low,s[j].position);high=std::max(high,s[j].position);}
    for(int j=len-1;j>=0;j--)if(dead(s,len,j,low,high)){
        const int digit=len-j;max_digit=std::max(max_digit,digit);
        data.push_back(digits[digit]);return;
    }
    if(len==11){++full_nodes;throw std::runtime_error("complete state has no mask-independent killing pivot");}
    ++expansions;data.push_back('0');
    for(int x=high-35;x<=low+35;x++)if(allowable(s,len,x)){
        s[len]={owners[len],x};descend(s,len+1,data);
    }
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    std::ifstream in(argv[1]);prepare(in);
    const int first=std::stoi(argv[2]),last=std::stoi(argv[3]);
    if(first<25||last>34||first>last)return 2;
    for(int i=first;i<=last;i++){
        Position state{};state[0]={2,0};state[1]={3,i-35};
        for(int j=0;j<71;j++){
            const int x=j-35;std::string data;
            if(allowable(state,2,x)){state[2]={23,x};descend(state,3,data);}
            const auto length=data.size();std::reverse(data.begin(),data.end());
            std::cout<<i<<' '<<j<<' '<<length<<' '<<(data.empty()?"0":data)<<'\n';
        }
        std::cerr<<i<<" visited="<<visits<<" expanded="<<expansions<<" rankChecks="<<checks
                 <<" maxDigit="<<max_digit<<" fullSurvivors="<<full_nodes<<'\n';
    }
}

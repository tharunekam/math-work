// Exact integer bad count at a fixed width, pruning certified terminal subtrees.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using Word=std::uint64_t;
using Count=unsigned __int128;
using Id=std::uint32_t;
constexpr Id absent=std::numeric_limits<Id>::max();

std::string decimal(Count n){std::string s;do{s.push_back('0'+n%10);n/=10;}while(n);std::reverse(s.begin(),s.end());return s;}
Word mix(Word x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct State{Word a,b;Count count;};

class Layer{
public:
    explicit Layer(Id cap):cap(cap){
        std::size_t size=2;while(size<cap+cap/3)size*=2;
        slots.assign(size,absent);items.reserve(cap);
    }
    bool add(Word a,Word b,Count n){
        const std::size_t mask=slots.size()-1;
        std::size_t idx=(mix(a)^mix(b+0x9e3779b97f4a7c15ULL))&mask;
        for(;;idx=(idx+1)&mask){
            auto id=slots[idx];
            if(id==absent){
                if(items.size()==cap)return false;
                slots[idx]=static_cast<Id>(items.size());items.push_back({a,b,n});return true;
            }
            if(items[id].a==a&&items[id].b==b){items[id].count+=n;return true;}
        }
    }
    void clear(){items.clear();std::fill(slots.begin(),slots.end(),absent);}
    std::vector<State>items;
private:
    Id cap;std::vector<Id>slots;
};

Word combine(Word a,Word b,int m){
    std::array<int,32> mins;std::fill(mins.begin(),mins.begin()+m+1,m+1);
    for(int sign:{1,-1}){
        const Word f=sign==1?a:b;
        std::uint32_t pos=f>>32,neg=static_cast<Id>(f);
        while(pos){
            const int p=__builtin_ctz(pos),n=31-__builtin_clz(neg);
            pos&=pos-1;neg^=Id(1)<<n;
            const int pp=p+(sign==1),nn=n+(sign==-1);
            if(std::max(pp,nn)<=m)mins[pp]=std::min(mins[pp],nn);
        }
    }
    Word x=0,y=0;int last=m+1;
    for(int p=0;p<=m;++p)if(mins[p]<last){last=mins[p];x|=Word(1)<<p;y|=Word(1)<<last;}
    return (x<<32)|y;
}

bool fits(Word f,int k){
    if(k<0)return false;
    const auto p=static_cast<Id>(f>>32),n=static_cast<Id>(f);
    const Id mask=k>=31?~Id(0):(Id(1)<<(k+1))-1;
    return __builtin_popcount(p&mask)+__builtin_popcount(n&mask)>__builtin_popcount(p);
}

int main(int argc,char**argv){
    if(argc!=8){std::cerr<<"usage: terminal_bad_words budget width state_cap seconds radius_file receipt hash\n";return 2;}
    const int m=std::stoi(argv[1]),width=std::stoi(argv[2]),seconds=std::stoi(argv[4]);
    const Id cap=std::stoul(argv[3]);
    if(m<1||m>31||width<1||width>127||cap<1||cap>30000000||seconds<1)return 2;
    std::ifstream in(argv[5]);std::vector<int>radius;int j;
    while(in>>j)radius.push_back(j);
    if(radius.size()<=static_cast<std::size_t>(width))return 2;
    Layer now(cap),next(cap);
    now.add((Word(1)<<32)|1,(Word(2)<<32)|1,1);
    Count good=0,bad=0;
    std::vector<std::pair<std::size_t,std::string>>profile;
    std::string status="complete";int depth=0;
    const auto start=std::chrono::steady_clock::now();
    for(int t=width-1;t>=0;--t){
        if(std::chrono::steady_clock::now()-start>std::chrono::seconds(seconds)){status="time_cap";break;}
        next.clear();Count trial_good=good,trial_bad=bad;
        bool overflow=false;
        for(const auto& node:now.items){
            Word middle=combine(node.a,node.b,m);
            for(int bit=0;bit<2;++bit){
                Word a=bit?middle:node.a,b=bit?node.b:middle;
                if(t==0){(a?trial_good:trial_bad)+=node.count;continue;}
                if(!a&&!b){trial_bad+=node.count<<t;continue;}
                if(fits(a,m-radius[t])||fits(b,m-std::max(1,radius[t]))){
                    trial_good+=node.count<<t;continue;
                }
                if(!next.add(a,b,node.count)){overflow=true;break;}
            }
            if(overflow)break;
        }
        if(overflow){status="state_cap";break;}
        good=trial_good;bad=trial_bad;std::swap(now,next);++depth;
        Count pending=0;for(const auto& v:now.items)pending+=v.count<<t;
        if(good+bad+pending!=(Count(1)<<width))throw std::runtime_error("partition mass mismatch");
        profile.emplace_back(now.items.size(),decimal((Count(1)<<width)-good));
        if(now.items.empty())break;
    }
    std::ofstream out(argv[6]);
    out<<"{\n  \"scope\":\"exact signed integer count if complete, else certified bounds only\",\n"
       <<"  \"source_sha256\":\""<<argv[7]<<"\",\n  \"status\":\""<<status<<"\",\n  \"budget\":"<<m
       <<",\n  \"width\":"<<width<<",\n  \"state_cap\":"<<cap<<",\n  \"depth_completed\":"<<depth
       <<",\n  \"bad_lower\":\""<<decimal(bad)<<"\",\n  \"bad_upper\":\""<<decimal((Count(1)<<width)-good)<<"\",\n  \"layers\":[";
    for(std::size_t i=0;i<profile.size();++i){if(i)out<<',';out<<"["<<profile[i].first<<",\""<<profile[i].second<<"\"]";}
    out<<"]\n}\n";out.close();if(!out)return 2;
    std::cout<<m<<' '<<width<<' '<<status<<" depth "<<depth<<" states "<<now.items.size()
        <<" bad "<<decimal(bad)<<".."<<decimal((Count(1)<<width)-good)
        <<" seconds "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<'\n';
}

// Read one pair of allowable positive/negative prefix counts per digit, MSB first.
// Return number of l-bit words with no allowed signed representation <= m each side.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U = std::uint64_t;

struct State { U a, b; bool operator==(const State& v) const{return a==v.a && b==v.b;} };
struct Hash {
    size_t operator()(State v) const {
        auto mix=[](U x){x^=x>>30;x*=UINT64_C(0xbf58476d1ce4e5b9);x^=x>>27;x*=UINT64_C(0x94d049bb133111eb);return x^(x>>31);};
        return mix(v.a) ^ mix(v.b+UINT64_C(0x9e3779b97f4a7c15));
    }
};

U child(U a,U b,int m,int cp,int cn){
    const unsigned inf=m+1;
    unsigned last=inf,previous=inf;
    U out=0;
    for(int i=0;i<=m;i++){
        if(i<=cp){
            last=std::min(previous,(unsigned)(b&15)+1);
            if(last>(unsigned)cn) last=inf;
        }
        out |= U(last)<<(4*i);
        previous=a&15;a>>=4;b>>=4;
    }
    return out;
}
static int active_m=0;
static std::vector<std::unordered_map<State,U,Hash>> memo(63);
U tail(State st,int left){
    const int m=active_m;
    if(!left) return (st.a>>(4*m))>U(m);
    if((st.a>>(4*m))>U(m)&&(st.b>>(4*m))>U(m)) return U(1)<<left;
    if(m>=left/4+2){
        int slack=m-left/4-2;
        if(((st.a>>(4*slack))&15)<=U(slack) && ((st.b>>(4*slack))&15)<=U(slack))return 0;
    }
    auto &lookup=memo[left];
    const auto it=lookup.find(st); if(it!=lookup.end())return it->second;
    U c=child(st.a,st.b,m,m,m);
    U val=tail({st.a,c},left-1)+tail({c,st.b},left-1);
    if(lookup.size()<400000)lookup.emplace(st,val);
    return val;
}
int main(){
    int m,l;
    while(std::cin>>m>>l){
        if(m<1||m>14||l<1||l>61) return 2;
        if(active_m!=m){active_m=m;for(auto &tab:memo)tab.clear();}
        std::vector<std::pair<int,int>> caps(l);
        for(auto &v:caps)std::cin>>v.first>>v.second;
        int head=l;
        while(head>0 && caps[head-1].first==m && caps[head-1].second==m)--head;
        std::unordered_map<State,U,Hash> states,next;
        states[{0,U(m+1)}]=1;
        for(int j=0;j<head;j++){
            auto [p,n]=caps[j];
            next.clear();
            for(auto [st,count]:states){
                U c=child(st.a,st.b,m,p,n);
                next[{st.a,c}]+=count;
                next[{c,st.b}]+=count;
            }
            states.swap(next);
        }
        U total=0,bad=0;
        for(auto [v,c]:states){
            total+=c;
            bad+=c*tail(v,l-head);
        }
        if(total!=(U(1)<<head))return 3;
        std::cout<<bad<<std::endl;
    }
}

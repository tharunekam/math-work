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
int main(){
    int m,l;
    while(std::cin>>m>>l){
        if(m<1||m>14||l<1||l>61) return 2;
        std::unordered_map<State,U,Hash> states,next;
        states[{0,U(m+1)}]=1;
        for(int j=0;j<l;j++){
            int p,n;std::cin>>p>>n;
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
            if((v.a>>(4*m))>U(m)) bad+=c;
        }
        if(total!=(U(1)<<l))return 3;
        std::cout<<bad<<std::endl;
    }
}

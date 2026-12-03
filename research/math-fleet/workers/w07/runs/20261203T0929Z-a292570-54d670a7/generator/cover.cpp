#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>

using namespace std;
using Half = array<int,5>;
using Digits = array<int,10>;
using Mask = unsigned __int128;
constexpr int Full = 1023;
constexpr int Factory[] = {1,1,2,6,24,120,720,5040,40320,362880,3628800};
constexpr Mask allOrders = (Mask(1)<<120)-1;

struct Random {
    uint64_t state=29257099831ULL;
    uint64_t operator()(){
        uint64_t z=(state+=0x9e3779b97f4a7c15ULL);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
    template<class T> void shuffle(T& v) {
        for(int i=int(v.size())-1;i>0;--i)swap(v[i],v[(*this)()%(i+1)]);
    }
} rng;

int bits(unsigned x){return popcount(x);}
int bits(Mask x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
int first(Mask m){uint64_t low=m;return low?countr_zero(low):64+countr_zero(uint64_t(m>>64));}
int digitbit(int n,int a){return (n>>a)&1;}

struct Witness { uint32_t code;int ci=0,co=0,lead=0,final=0; };
Witness decode(uint32_t code) {
    Witness w{code,int(code%1024)};unsigned rank=code/1024,outputs=0,available=Full;
    assert(rank<Factory[10]);
    Digits b{},z{};
    for(int a=0;a<10;++a){
        int fi=Factory[9-a],at=rank/fi;rank%=fi;
        unsigned rest=available;while(at--)rest&=rest-1;b[a]=countr_zero(rest);
        available^=1U<<b[a];
        int v=a+b[a]+digitbit(w.ci,a);w.co|=(v/10)<<a;z[a]=v%10;outputs|=1U<<z[a];
    }
    w.final=bits(unsigned(w.co))-bits(unsigned(w.ci));
    assert(w.final==0 || w.final==1);assert((outputs|(w.final?2U:0U))==Full);
    for(int a=1;a<10;++a)if(b[a] && (w.final || z[a]))w.lead|=1<<a;
    return w;
}

array<Mask,1024> paths{};
array<Mask,32> last{};
vector<Half> orders;
struct Split {
    int digits=0;
    Half lo{},hi{};
    array<uint8_t,1024> projectLo{},projectHi{};
    array<Mask,120> remaining{};
    Mask domain=0;
};
vector<Split> splits;
vector<int> rows;
int uncovered=0;

void init() {
    Half h{0,1,2,3,4};
    do {orders.push_back(h);}while(next_permutation(h.begin(),h.end()));
    for(int r=0;r<120;++r){
        for(int ending=0;ending<32;++ending)
            if(digitbit(ending,orders[r][4])) last[ending]|=Mask(1)<<r;
        for(int carries=0;carries<32;++carries) {
            int c=0,u=0,v=0;
            for(int j=0;j<5;++j){
                int k=orders[r][j];u|=c<<k;c=digitbit(carries,j);v|=c<<k;
            }
            paths[u+32*v]|=Mask(1)<<r;
        }
    }
    for(unsigned a=0;a<=Full;++a)if(bits(a)==5){
        Split s;int u=0,v=0;s.digits=a;
        for(int d=0;d<10;++d)if(digitbit(a,d))s.lo[u++]=d;else s.hi[v++]=d;
        for(int m=0;m<=Full;++m)for(int i=0;i<5;++i){
            s.projectLo[m]|=digitbit(m,s.lo[i])<<i;s.projectHi[m]|=digitbit(m,s.hi[i])<<i;
        }
        s.domain=last[s.projectHi[Full-1]];
        for(int i=0;i<120;++i){
            s.remaining[i]=s.domain;uncovered+=bits(s.domain);rows.push_back(int(splits.size())*120+i);
        }
        splits.push_back(s);
    }
    assert(uncovered==3265920 && splits.size()==252);
}

template<bool apply> int gain(const Witness& w) {
    int improved=0;
    for(auto& s:splits) {
        auto li=s.projectLo[w.ci],lo=s.projectLo[w.co];Mask rs=paths[li+32*lo];if(!rs)continue;
        int delta=bits(unsigned(lo))-bits(unsigned(li));assert(delta==0||delta==1);
        int inv=delta?31:0;
        Mask q=paths[(s.projectHi[w.ci]^inv)+32*(s.projectHi[w.co]^inv)] & last[s.projectHi[w.lead]];
        if(!q)continue;
        while(rs){
            int i=first(rs);rs&=rs-1;
            Mask add=q&s.remaining[i];if(!add)continue;
            improved+=bits(add);if constexpr(apply)s.remaining[i]^=add;
        }
    }
    if constexpr(apply) uncovered-=improved;
    return improved;
}

Digits randomUncovered() {
    while(!rows.empty()){
        int j=rng()%rows.size(),r=rows[j],lo=r%120;auto& s=splits[r/120];Mask options=s.remaining[lo];
        if(!options){rows[j]=rows.back();rows.pop_back();continue;}
        int k=rng()%bits(options);while(k--)options&=options-1;
        int hi=first(options);Digits n{};
        for(int i=0;i<5;++i){n[i]=s.lo[orders[lo][i]];n[i+5]=s.hi[orders[hi][i]];}
        assert(n[9]);return n;
    }
    abort();
}

uint64_t nodes=0;
struct Solver {
    Digits a{},b{};
    array<array<unsigned,10>,10> outputBit{};
    array<unsigned,10> choices{},capacity{};
    int ci=0;
    bool dfs(unsigned ps,unsigned used){
        ++nodes;
        if (!ps)return true;
        int best=-1,nBest=12;unsigned bestB=0;
        for(unsigned p=ps;p;p&=p-1){
            int i=countr_zero(p);unsigned usable=0;
            for(unsigned bs=choices[i]&~used;bs;bs&=bs-1){
                int d=countr_zero(bs);if(capacity[outputBit[i][d]])usable|=1U<<d;
            }
            int cnt=bits(usable);if(!cnt)return false;
            if(cnt<nBest){nBest=cnt;best=i;bestB=usable;}
        }
        for(unsigned bs=bestB;bs;bs&=bs-1){
            int d=countr_zero(bs),z=outputBit[best][d];b[best]=d;--capacity[z];
            if(dfs(ps^(1U<<best),used|(1U<<d)))return true;
            ++capacity[z];
        }
        return false;
    }
    bool solve(unsigned out,uint32_t& code){
        unsigned f=out>>9;capacity.fill(1);choices.fill(0);ci=0;
        if(f){
            int repeated=45-9*bits(out);assert(repeated==0||repeated==9);
            --capacity[1];++capacity[repeated];
        }
        for(int i=0;i<10;++i){
            int c=i?digitbit(out,i-1):0,k=digitbit(out,i);ci|=c<<a[i];
            for(int d=0;d<10;++d){
                int v=a[i]+d+c,z=v%10;
                if(v/10==k && capacity[z] && (i!=9 || (d && (f||z)))){
                    choices[i]|=1U<<d;outputBit[i][d]=z;
                }
            }
            if(!choices[i])return false;
        }
        if(!dfs(Full,0))return false;
        Digits partner{};for(int i=0;i<10;++i)partner[a[i]]=b[i];
        unsigned left=Full,rank=0;
        for(int a=0;a<10;++a){
            unsigned d=partner[a];assert(digitbit(left,d));rank+=bits(left&((1U<<d)-1))*Factory[9-a];left^=1U<<d;
        }
        code=rank*1024+ci;return true;
    }
};
uint64_t value(const Digits& d){uint64_t v=0;for(int i=9;i>=0;--i)v=10*v+d[i];return v;}
int main(int argc,char**argv) {
    assert(argc==2);string dir=argv[1];init();
    ofstream codes(dir+"/templates.txt"),prog(dir+"/progress.tsv");
    prog<<"templates\tremaining\tlast_gain\tdfs_nodes\n";
    vector<unsigned> rest,simple={31,62,124,248,496,992,960};
    for(unsigned m=0;m<1024;++m)
        if((bits(m)==5 || ((m>>9) && bits(m)==4)) && find(simple.begin(),simple.end(),m)==simple.end())rest.push_back(m);
    int count=0;
    while(uncovered){
        Solver solver;solver.a=randomUncovered();rng.shuffle(simple);rng.shuffle(rest);
        vector<unsigned> masks=simple;masks.insert(masks.end(),rest.begin(),rest.end());
        int bestGain=0,viable=0;Witness best{};
        for(unsigned m:masks){
            uint32_t c=0;if(!solver.solve(m,c))continue;
            auto w=decode(c);int g=gain<false>(w);assert(g>0);
            if(g>bestGain){bestGain=g;best=w;}
            if(++viable>=(uncovered>5000?10:40)) break;
        }
        if(!bestGain){cerr<<"unresolved input "<<value(solver.a)<<" after complete carry enumeration\n";return 1;}
        int actual=gain<true>(best);assert(actual==bestGain);
        codes<<best.code<<'\n';++count;
        if(count%100==0 || uncovered==0){
            codes.flush();prog<<count<<'\t'<<uncovered<<'\t'<<actual<<'\t'<<nodes<<'\n';prog.flush();
            cerr<<count<<' '<<uncovered<<' '<<actual<<' '<<nodes<<'\n';
        }
    }
}

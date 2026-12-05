#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int limit = 14;
constexpr int max_term = 2200;
constexpr int words = 3*max_term/64 + 3;
constexpr int max_pairs = limit*(limit+1)/2;
struct State {
    std::array<Word,words> triples{};
    std::array<int,max_pairs> pairs{};
    int num_pairs = 0;
};
struct Rational {int p, q;};
bool less(Rational a, Rational b) {
    return static_cast<std::int64_t>(a.p)*b.q < static_cast<std::int64_t>(b.p)*a.q;
}
Rational max_of(Rational a, Rational b) {return less(a,b) ? b : a;}
bool is_marked(const State &s, int n) {return (s.triples[n/64]>>(n%64))&1;}
void mark(State &s, int n) {s.triples[n/64]|=Word(1)<<(n%64);}
struct Search {
    std::array<State,limit+1> states;
    std::array<int,limit> row{}, best_row{}, caps{};
    std::array<std::uint64_t,limit+1> visits{};
    Rational bound;
    bool optimize;
    bool found = false;
    void reset_caps(bool strict) {
        for(int i=1;i<=limit;++i) {
            caps[i-1]=(bound.p*i*i*i-static_cast<int>(strict))/bound.q;
            if(caps[i-1]>max_term) throw std::out_of_range("term exceeds allocated maximum");
        }
    }
    void visit(int k, Rational attained) {
        ++visits[k];
        if(k==limit) {
            if(!found || less(attained,bound)) {
                found=true;best_row=row;
                if(optimize) {
                    int g=std::gcd(attained.p,attained.q);
                    bound={attained.p/g,attained.q/g};reset_caps(true);
                    std::cerr<<"upper "<<bound.p<<'/'<<bound.q<<" row";for(int x:row)std::cerr<<' '<<x;std::cerr<<std::endl;
                }
            }
            return;
        }
        const State &s=states[k];
        int low=k?row[k-1]+1:0, high=k?caps[k]:0;
        if(low>high)return;
        int first=low/64, last=high/64, maxt=k?3*row[k-1]:0;
        std::array<Word,words> blocked{};
        for(int i=0;i<s.num_pairs;++i) {
            int p=s.pairs[i], u=p/64, v=p%64;
            int stop=std::min(last,(maxt-p)/64);
            for(int w=first;w<=stop;++w){
                Word shifted=s.triples[w+u]>>v;
                if(v)shifted|=s.triples[w+u+1]<<(64-v);
                blocked[w]|=shifted;
            }
        }
        int idx=k+1, cube=idx*idx*idx;
        for (int w=first;w<=last;++w) {
            Word allow=~blocked[w];
            if(w==first)allow&=~Word(0)<<(low%64);
            if(w==last&&high%64<63)allow&=(Word(1)<<(high%64+1))-1;
            while(allow) {
                int x=64*w+__builtin_ctzll(allow);allow&=allow-1;
                Rational value=max_of(attained,{x,cube});
                if(optimize&&found&&!less(value,bound))continue;
                bool good=true;
                for(int i=0;i<k;++i)if(is_marked(s,2*x+row[i])){good=false;break;}
                if(!good)continue;
                row[k]=x;
                State &next=states[k+1];next=s;
                for(int i=0;i<s.num_pairs;++i)mark(next,x+s.pairs[i]);
                for(int i=0;i<k;++i)mark(next,2*x+row[i]);
                mark(next,3*x);
                for(int i=0;i<=k;++i)next.pairs[next.num_pairs++]=x+row[i];
                visit(k+1,value);
            }
        }
    }
};
int main(int argc,char**argv) {
    if(argc!=4)return 2;
    Search s{};s.bound={std::atoi(argv[1]),std::atoi(argv[2])};s.optimize=std::atoi(argv[3])==1;
    s.reset_caps(!s.optimize);s.visit(0,{0,1});
    std::cout<<"found "<<s.found<<" threshold "<<s.bound.p<<'/'<<s.bound.q<<"\n";
    if(s.found){for(int x:s.best_row)std::cout<<x<<' ';std::cout<<'\n';}
    for(auto v:s.visits)std::cout<<v<<' ';std::cout<<'\n';
}

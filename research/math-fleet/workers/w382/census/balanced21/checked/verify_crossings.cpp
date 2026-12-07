#include "census.hpp"
#include <map>
#include <set>
#include <utility>

// Recompute forward constraints from possible *starting* positions of three selected sites.
unsigned blocked(Word w) {
    Word out=0;
    for(unsigned d=1;d<=22;++d){
        Word first=w&(w>>d)&(w>>(2*d));
        if(3*d<45)out|=first>>(45-3*d);
        else out|=first<<(3*d-45);
    }
    return unsigned(out);
}
struct Profile {Word word; unsigned near,negative; int next;};
using Pair=std::pair<Word,Word>;
using Row=std::pair<unsigned,unsigned>;
int main(int argc,char**argv){
    if(argc!=18)throw std::runtime_error("expected census arguments and witness list");
    std::map<Pair,Row> witnesses;
    std::ifstream file(argv[17]);
    Word left,right;unsigned a,d;
    while(file>>left>>right>>a>>d){
        if(left>right || d==0 || d>29 || a+d>=45 || a+2*d<45 || a+3*d>=90)
            throw std::runtime_error("invalid crossing");
        for(unsigned i=0;i<4;++i){
            unsigned x=a+i*d;
            if(!(x<45 ? (left>>x)&1 : (right>>(89-x))&1))throw std::runtime_error("unoccupied witness site");
        }
        if(!witnesses.emplace(Pair{left,right},Row{a,d}).second)throw std::runtime_error("duplicate pair");
    }
    if(!file.eof())throw std::runtime_error("malformed witness record");
    constexpr unsigned half=1u<<11, bits=half-1, nwords=half/64;
    std::vector<unsigned> any(full+1);
    scan(argc-1,argv,[&](Word w){++any[front(w)];});
    down(any);
    std::vector<int> head(full+1,-1);
    std::vector<Profile> rows;
    rows.reserve(1224447);
    using GridRow=std::array<Word,nwords>;
    std::vector<GridRow> existing(half), submasks(half);
    for(unsigned m=0;m<half;++m)
        for(unsigned t=m;;t=(t-1)&m){
            submasks[m][t/64]|=Word(1)<<(t%64);
            if(!t)break;
        }
    scan(argc-1,argv,[&](Word w){
        unsigned banned=blocked(w), near=front(w);
        if(!any[full^banned])return;
        unsigned lo=near&bits,hi=near>>11;
        existing[lo][hi/64]|=Word(1)<<(hi%64);
        rows.push_back({w,near,banned,head[near]});head[near]=rows.size()-1;
    });
    if(rows.size()!=1224447)throw std::runtime_error("wrong one-sided population");
    Word forward=0,both=0,unique=0,self=0;
    std::set<Pair> matched;
    for(auto u:rows){
        unsigned hiOk=(full^u.negative)>>11,loOk=bits&~u.negative;
        for(unsigned lo=loOk;;lo=(lo-1)&loOk){
            for(unsigned k=0;k<nwords;++k){
                auto bin=existing[lo][k]&submasks[hiOk][k];
                while(bin){
                    unsigned hi=64*k+std::countr_zero(bin);
                    bin&=bin-1;
                    for(int j=head[(hi<<11)|lo];j!=-1;j=rows[j].next){
                        auto const& v=rows[j];++forward;
                        if(v.negative&u.near)continue;
                        ++both;
                        if(u.word>v.word)continue;
                        Pair key{u.word,v.word};
                        if(!witnesses.contains(key)||!matched.insert(key).second)
                            throw std::runtime_error("missing or repeated compatible pair");
                        ++unique;self+=u.word==v.word;
                    }
                }
            }
            if(!lo)break;
        }
    }
    if(forward!=85029263 || matched.size()!=witnesses.size() || both!=2*unique-self)
        throw std::runtime_error("incomplete domain");
    std::cout<<"forward "<<forward<<" both "<<both<<" unordered "<<unique<<" self "<<self
             <<" witnessed "<<matched.size()<<" free 0\n";
}

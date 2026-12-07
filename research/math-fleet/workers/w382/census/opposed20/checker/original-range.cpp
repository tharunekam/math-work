// Enumerate facing 20-point halves only when some 21-point half permits the frontier.
#include "../balanced/checked/census.hpp"
Word reverse45(Word x) {
    Word y=0;
    for(unsigned i=0;i<45;++i){y=(y<<1)|(x&1);x>>=1;}
    return y;
}
bool free_word(Word w,unsigned n) {
    for(unsigned step=1;3*step<n;++step)
        if(w&(w>>step)&(w>>(2*step))&(w>>(3*step)))return false;
    return true;
}
struct Row {unsigned prefix, prior, end;};
struct Run {
    static constexpr unsigned shortMask=(1u<<20)-1, suffixMask=(1u<<23)-1;
    std::vector<unsigned char> capacity;
    std::vector<unsigned> prefixBans, prefixFaces;
    std::array<std::vector<Row>,23> byThird;
    std::vector<Row> early;
    std::array<std::vector<std::pair<unsigned,unsigned>>,23> rules;
    Word visited=0, admissibleFronts=0, positiveFronts=0, words=0, reciprocalWords=0;
    Word forwardPairs=0, reciprocalUpper=0, fingerprint=0;
    unsigned prefix=0, possibleLeft=0;
    Run():capacity(shortMask+1),prefixBans(full+1),prefixFaces(full+1) {
        for(unsigned w=0;w<=shortMask;++w)
            if(free_word(w,20))capacity[w]=std::popcount(w);
        for(unsigned bit=1;bit<=shortMask;bit*=2)
            for(unsigned base=0;base<=shortMask;base+=2*bit)
                for(unsigned i=0;i<bit;++i)
                    capacity[base+bit+i]=std::max(capacity[base+bit+i],capacity[base+i]);
        for(unsigned d=1;3*d<45;++d)for(unsigned a=0;a+3*d<45;++a){
            if(a+3*d<22)continue;
            unsigned p=0,t=0;
            for(unsigned k=0;k<3;++k){unsigned j=a+k*d;if(j<22)p|=1u<<j;else t|=1u<<(j-22);}
            Row line{p,t,1u<<(a+3*d-22)};
            if(a+2*d<22)early.push_back(line);else byThird[a+2*d-22].push_back(line);
        }
    }
    void visit(unsigned live,unsigned fixed,unsigned need){
        ++visited;
        if(!need){
            ++words;forwardPairs+=possibleLeft;
            Word w=reverse45(prefix|(Word(fixed)<<22));
            if(std::popcount(w)!=20 || !free_word(w,45) || front(w)!=prefix)
                throw std::runtime_error("invalid physical 20-point word");
            auto mates=prefixFaces[full^banned(w)];
            if(mates){++reciprocalWords;reciprocalUpper+=std::min(mates,possibleLeft);}
            fingerprint+=w;
            return;
        }
        if(unsigned(std::popcount(live))<need ||
           capacity[live&shortMask]+unsigned(std::popcount(live>>20))<need ||
           capacity[live>>3]+unsigned(std::popcount(live&7))<need)return;
        unsigned i=std::countr_zero(live),bit=1u<<i,other=live^bit,next=fixed|bit,yes=other;
        for(auto [occupied,forbidden]:rules[i])if((next&occupied)==occupied)yes&=~forbidden;
        visit(other,fixed,need);
        visit(yes,next,need-1);
    }
    void calculate(unsigned p){
        possibleLeft=prefixBans[full^p];
        if(!possibleLeft || !free_word(p,22))return;
        ++admissibleFronts;prefix=p;
        unsigned used=std::popcount(p),unavailable=0;
        if(used>20)return;
        for(auto row:early)if((p&row.prefix)==row.prefix)unavailable|=row.end;
        for(unsigned i=0;i<23;++i){
            rules[i].clear();
            for(auto row:byThird[i])if((p&row.prefix)==row.prefix)rules[i].emplace_back(row.prior,row.end);
        }
        Word before=words;
        visit(suffixMask&~unavailable,0,20-used);
        positiveFronts+=words!=before;
    }
};
int main(int argc,char** argv){
    if(argc!=19)throw std::runtime_error("expected eight census files with priors, then first and last 22-bit frontier");
    unsigned lo=std::stoul(argv[17]),hi=std::stoul(argv[18]);
    if(lo>=hi||hi>full+1)throw std::runtime_error("invalid range");
    Run r;
    scan(argc-2,argv,[&](Word w){++r.prefixBans[banned(w)];++r.prefixFaces[front(w)];});
    down(r.prefixBans);down(r.prefixFaces);
    for(unsigned p=lo;p<hi;++p)r.calculate(p);
    std::cout<<lo<<' '<<hi<<' '<<r.admissibleFronts<<' '<<r.positiveFronts<<' '<<r.visited<<' '<<r.words<<' '
        <<r.reciprocalWords<<' '<<r.forwardPairs<<' '<<r.reciprocalUpper<<' '<<r.fingerprint<<'\n';
}

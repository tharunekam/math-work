// Replay compressed integer crop witnesses with explicit trace-line coordinates.
// The independent field implementation is archived beside the prime-power certificates.
#define main independent_phase_replay_main
#include "independent_fifth_replay.cpp"
#undef main
#include <algorithm>
#include <numeric>
#include <sstream>

struct CropRow { Word m, q, dilation, start; Wide width; };

static std::vector<Word> trace_line(const Field& f, Word t, Word n, const std::vector<Word>& primes) {
    const Word q=f.q, ord=q-1;
    const Word neg_n=f.negative(n);
    check_order(f,t,neg_n,primes);
    Matrix x{0,neg_n,1,t};
    require(power(f,x,q+1)==Matrix{n,0,0,n},"wrong norm matrix");
    std::vector<Word> logs(q,q), powers(ord);
    Word z=1;
    for(Word i=0;i<ord;++i) {
        require(z && logs[z]==q,"norm fails cyclicity");
        logs[z]=i; powers[i]=z; z=f.multiply(z,n);
    }
    const auto div=[&](Word a,Word b) {
        require(b!=0,"division by zero in direction coordinate");
        return a?powers[(logs[a]+ord-logs[b])%ord]:Word(0);
    };
    std::vector<Word> direction(q+1,q+1), scale(q+1);
    Word a=1,b=0;
    for(Word j=0;j<=q;++j) {
        const Word key=b?div(a,b):q;
        require(direction[key]==q+1,"projective direction repeats");
        direction[key]=j; scale[key]=b?b:a;
        Word next_a=f.multiply(neg_n,b);
        b=f.add(a,f.multiply(t,b)); a=next_a;
    }
    const Word two=f.add(1,1);
    std::vector<Word> result;
    for(Word s=0;s<q;++s) {
        Word c,d;
        if(two) {d=s; c=div(f.add(1,f.negative(f.multiply(t,d))),two);}
        else {c=s;d=div(1,t);}
        require(f.add(f.multiply(two,c),f.multiply(t,d))==1,"line parametrization error");
        const Word key=d?div(c,d):q;
        const Word factor=div(d?d:c,scale[key]);
        require(factor && logs[factor]<ord,"invalid trace-line scalar");
        result.push_back(Word(direction[key]+Wide(q+1)*logs[factor]));
    }
    std::sort(result.begin(),result.end());
    require(std::adjacent_find(result.begin(),result.end())==result.end(),"trace logarithms repeat");
    return result;
}

int main(int argc,char**argv) {
    try {
        require(argc==3,"usage: replay phase-rows crop-csv");
        std::ifstream csv(argv[2]); std::string header;
        require(bool(std::getline(csv,header)) && header=="m,q,dilation,start,width","bad crop header");
        std::map<Word,std::map<Word,std::vector<CropRow>>> groups;
        Word previous=6, contiguous=6, count=0;
        for(std::string line;std::getline(csv,line);) {
            std::replace(line.begin(),line.end(),',',' ');
            std::istringstream row(line);
            CropRow x{};std::string extra;
            require(bool(row>>x.m>>x.q>>x.dilation>>x.start>>x.width) && !(row>>extra), "invalid crop row");
            require(x.m>previous && x.m<=x.q && x.q<=65536 && x.width>0 && x.width<=Wide(x.m-1)*(x.m-1)-5,"crop length or index invalid");
            groups[x.q][x.dilation].push_back(x); ++count; previous=x.m;
            if(contiguous+1==x.m) ++contiguous;
        }
        require(!groups.empty(),"empty certificate");
        const auto primes=primes_through_limit();
        std::map<Word,std::pair<Word,Word>> prime_powers;
        for(Word p:primes)for(Wide v=p,k=1;v<=65536;v*=p,++k)
            if(v>=7)prime_powers[Word(v)]={p,Word(k)};
        std::ifstream input(argv[1]);require(bool(input),"field file unavailable");
        Word checked_groups=0, dilations=0;
        for(const auto& [q,pk]:prime_powers) {
            Word ord,p,k,h,t,n,u,v;
            require(bool(input>>ord>>p>>k>>h>>t>>n>>u>>v) && ord==q && pk==std::make_pair(p,k),"invalid phase row");
            if(!groups.count(q)) continue;
            require(t<q && n<q,"field coordinates out of range");
            Field f(q,p,k,h);
            const auto raw=trace_line(f,t,n,primes);
            const Wide period=Wide(q)*q-1;
            ++checked_groups;
            for(const auto& [d,rows]:groups.at(q)) {
                require(std::gcd(Wide(d),period)==1,"noninvertible dilation");
                std::vector<Word> marks;
                for(Word a:raw) marks.push_back(Word(Wide(a)*d%period));
                std::sort(marks.begin(),marks.end()); ++dilations;
                for(const CropRow& row:rows) {
                    const Wide end=Wide(row.start)+row.width;
                    auto it=std::lower_bound(marks.begin(),marks.end(),row.start);
                    require(it!=marks.end() && *it==row.start && row.width<=period,"unoccupied start or invalid width");
                    Wide in_arc=0;
                    if(end<=period) in_arc=std::lower_bound(marks.begin(),marks.end(),Word(end))-it;
                    else in_arc=(marks.end()-it)+(std::lower_bound(marks.begin(),marks.end(),Word(end-period))-marks.begin());
                    require(in_arc==row.m,"wrong number of actual trace-line marks in crop");
                }
            }
        }
        require(checked_groups==groups.size(),"missing field");
        std::vector<Word> six{1,2,5,11,13,18}, sums;
        for(size_t i=0;i<six.size();++i) for(size_t j=i;j<six.size();++j) sums.push_back(six[i]+six[j]);
        std::sort(sums.begin(),sums.end());require(std::adjacent_find(sums.begin(),sums.end())==sums.end(),"six-mark seed is not Sidon");
        const Wide upper=Wide(contiguous)*contiguous-6;
        std::cout<<"{\"positive_rows\":"<<count<<",\"fields\":"<<checked_groups<<",\"dilations\":"<<dilations<<",\"last_contiguous_m\":"<<contiguous<<",\"last_verified_m\":"<<previous<<",\"first_N\":20,\"last_contiguous_N\":"<<upper<<",\"contiguous_N_count\":"<<upper-19<<"}\n";
    } catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 1;}
}

// Finite CRT search over the actual Fibonacci + Catalan offsets, independent of
// a particular preselected infinite wheel. Compile: g++ -std=c++20 -O3 -march=native.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = uint64_t;
using W = __uint128_t;
using Bits = std::vector<U>;
constexpr U UMAX = std::numeric_limits<U>::max();

U parse(const char* s) {
    if (!*s || std::string(s).find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected a decimal unsigned integer");
    return std::stoull(s);
}

U splitmix(U x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

U modpow(U a, U e, U n) {
    U x = 1;
    while (e) {
        if (e & 1) x = W(x) * a % n;
        a = W(a) * a % n;
        e >>= 1;
    }
    return x;
}

// Montgomery values are stored modulo odd n. The temporary sum can have
// 129 bits, so accumulate the upper halves in unsigned 128-bit arithmetic.
struct Montgomery {
    U n,neg_inv,one;
    explicit Montgomery(U value):n(value),neg_inv(1),one((-n)%n){
        for(unsigned i=0;i<6;++i)neg_inv*=2-n*neg_inv;
        neg_inv=-neg_inv;
    }
    U multiply(U a,U b)const{
        const W product=W(a)*b;
        const U k=U(product)*neg_inv;
        const W cancel=W(k)*n;
        const W result=W(U(product>>64))+U(cancel>>64)+(U(product)!=0);
        return U(result>=n?result-n:result);
    }
    U pow(U base,U exp)const {
        U a=W(base%n)*one%n;
        U x=one;
        while(exp){
            if(exp&1)x=multiply(x,a);
            a=multiply(a,a);
            exp>>=1;
        }
        return x;
    }
};
bool prime(U n) {
    if(n<2)return false;
    for(U p:{2,3,5,7,11,13,17,19,23,29,31,37})
        if(n%p==0)return n==p;
    const unsigned h=std::countr_zero(n-1);
    const U d=(n-1)>>h;
    const Montgomery m(n);
    for(U base:{2,325,9375,28178,450775,9780504,1795265022}){
        if(base%n==0)continue;
        U x=m.pow(base,d);
        if(x==m.one || x==n-m.one)continue;
        bool hit=false;
        for(unsigned j=1;j<h;++j){x=m.multiply(x,x);if(x==n-m.one){hit=true;break;}}
        if(!hit)return false;
    }
    return true;
}
std::vector<U> offsets(U top) {
    // Include each distinct positive Fibonacci value and each Catalan value
    // once: F1=F2=1, C0=C1=1. The counterexample concerns existence.
    std::vector<U> f, c, out;
    for (W a=1,b=2;a<=top;) {
        f.push_back(U(a)); W next=a+b; a=b; b=next;
    }
    W v=1;
    for (U t=1; v<=top; ++t) {
        c.push_back(U(v)); v=v*2*(2*t+1)/(t+2);
    }
    for (U a:f) for(U b:c) if (W(a)+b<=top) out.push_back(a+b);
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

struct Wheel {
    unsigned p;
    size_t words;
    Bits table;
    Wheel(unsigned p_,const std::vector<U>& sums):p(p_),words((sums.size()+63)/64),table(p*words) {
        for(size_t i=0;i<sums.size();++i) table[(sums[i]%p)*words+i/64] |= U(1)<<(i%64);
    }
    const U* killed(U n) const {return &table[(n%p)*words];}
};

struct Node {U r; unsigned score; Bits live;};
struct Entry {U n; unsigned score;};
struct Child {U n; unsigned score; unsigned parent;};
template<class T> bool better(const T& a,const T& b) {
    if(a.score!=b.score) return a.score<b.score;
    return splitmix(a.n)<splitmix(b.n);
}
template<class T> void keep(std::vector<T>& v,size_t size) {
    if(v.size()>size){
        std::nth_element(v.begin(),v.begin()+size,v.end(),better<T>);
        v.resize(size);
    }
    std::sort(v.begin(),v.end(),better<T>);
}
unsigned count(const Bits& b) {
    unsigned t=0;for(U w:b)t+=std::popcount(w);return t;
}

std::vector<U> paid_primes(U n,const std::vector<U>& sums,unsigned cutoff) {
    // Exact pair enumeration. A residual equal to its screening prime is
    // admitted here, even if it was masked out by the heuristic ranking.
    std::vector<U> out;
    for (U s:sums) {
        if (n < 3 || s > n-3) break;
        U p=n-s;
        if ((p&1) && prime(p)) {
            out.push_back(p);
            if(out.size()>=cutoff) break;
        }
    }
    return out;
}

void exact(U n) {
    const auto sums=offsets(n);
    const auto ps=paid_primes(n,sums,UINT32_MAX);
    std::cout<<"{\"n\":"<<n<<",\"prime_shifts\":"<<ps.size()<<",\"odd_primes\":[";
    for(size_t i=0;i<ps.size();i++)std::cout<<(i?",":"")<<ps[i];
    std::cout<<"]}\n";
}

// Transpose the small-prime sieve along k in n=n0+M*k. Every row of a
// group gives the shifts divisible by at least one prime in that group.
struct alignas(64) Row { std::array<U,8> w{}; };
#include <fstream>
#include <tuple>
#include <fstream>
struct Cost {
    struct Term {unsigned word;U mask;int coefficient;};
    std::vector<Term> terms;
    Cost(const std::vector<U>& full,const std::vector<U>& active,const std::string& filename){
        std::ifstream f(filename);if(!f)throw std::runtime_error("cannot open shift weights");
        std::vector<unsigned> projected;
        U x, q;size_t a=0;
        for(U expected:full){
            if(!(f>>x>>q) || x!=expected || q>255)throw std::invalid_argument("mixed or missing shift weights");
            if(a<active.size() && x==active[a]){projected.push_back(unsigned(q));++a;}
        }
        if(f>>x || a!=active.size())throw std::invalid_argument("extra shift weights");
        for(int sign:{-1,1})for(unsigned bit=0;bit<8;++bit)for(unsigned j=0;j<8;++j){
            U mask=0;
            for(unsigned k=0;k<64 && 64*j+k<projected.size();++k){
                int d=(int(projected[64*j+k])-64)*sign;
                if(d>0 && (unsigned(d)&(1U<<bit)))mask|=U(1)<<k;
            }
            if(mask)terms.push_back({j,mask,sign*int(1U<<bit)});
        }
    }
    unsigned value(const Row& b,unsigned count)const{
        int n=64*int(count);
        for(const auto& c:terms)n+=c.coefficient*std::popcount(b.w[c.word]&c.mask);
        return unsigned(n);
    }
};
struct PrimeMask {unsigned p;std::vector<Row> masks;};
struct BeamNode {U r,m; unsigned score; Row live;U phi;};
struct Proposal {U r,m,order;unsigned score,parent,which;U normalized;};
bool prefer(const Proposal& a,const Proposal& b) {
    return std::tie(a.normalized,a.score,a.order,a.m,a.r)<std::tie(b.normalized,b.score,b.order,b.m,b.r);
}
void trim(std::vector<Proposal>& v,unsigned width){
    std::sort(v.begin(),v.end(),prefer);
    v.erase(std::unique(v.begin(),v.end(),[](const Proposal&a,const Proposal&b){return a.r==b.r && a.m==b.m;}),v.end());
    if(v.size()>width)v.resize(width);
}
unsigned weight(const Row& a){unsigned n=0;for(U x:a.w)n+=std::popcount(x);return n;}
Row remove_mask(const Row& a,const Row& b){Row z;for(size_t i=0;i<a.w.size();++i)z.w[i]=a.w[i]&~b.w[i];return z;}
void variable(U lo,U hi,U base_r,U base_m,const std::string& seeds,unsigned width,unsigned depth,unsigned extension_limit,unsigned cutoff,const std::string& weight_file,const std::string& trace_file){
    if(lo<5 || lo>hi || base_m<2 || !width || width>100000 || depth<1 || depth>10 || extension_limit<19 || extension_limit>127 || cutoff<1 || cutoff>100)
        throw std::invalid_argument("invalid search bounds");
    base_r%=base_m;
    const auto full=offsets(hi-3);
    std::vector<U> sums;
    std::vector<unsigned> fixed;
    U left=base_m;
    for(unsigned p=2;p<=127;++p)if(prime(p) && left%p==0){fixed.push_back(p);while(left%p==0)left/=p;}
    if(left!=1)throw std::invalid_argument("core factor not supported");
    for(U x:full)if(std::none_of(fixed.begin(),fixed.end(),[&](U p){return x%p==base_r%p;}))sums.push_back(x);
    if(sums.size()>512)throw std::invalid_argument("too many projected offsets");
    Row active;for(size_t i=0;i<sums.size();++i)active.w[i/64]|=U(1)<<(i%64);
    Cost cost(full,sums,weight_file);
    std::vector<PrimeMask> wheels;
    for(unsigned p=2;p<=127;++p)if(prime(p) && base_m%p){
        PrimeMask w{p,std::vector<Row>(p)};
        for(size_t j=0;j<sums.size();++j)w.masks[sums[j]%p].w[j/64]|=U(1)<<(j%64);
        wheels.push_back(std::move(w));
    }
    std::ifstream input(seeds);if(!input)throw std::runtime_error("cannot open wheel seed list");
    U r,m;unsigned score;std::vector<BeamNode> beam;
    while(input>>r>>m>>score){
        if(!m || m%base_m || r>=m || r%base_m!=base_r)throw std::invalid_argument("bad seed class");
        Row live=active;U rem=m/base_m;U phi=m;for(unsigned p:fixed)phi=(phi/p)*(p-1);
        for(const auto& w:wheels)if(rem%w.p==0){live=remove_mask(live,w.masks[r%w.p]);rem/=w.p;phi=(phi/w.p)*(w.p-1);}
        if(rem!=1 || weight(live)!=score)throw std::invalid_argument("seed score mismatch");
        beam.push_back({r,m,score,live,phi});
    }
    if(!input.eof() || beam.empty())throw std::invalid_argument("missing wheel seed list");
    const U source_count=beam.size();
    for(unsigned stage=0;stage<depth;++stage){
        std::vector<Proposal> kids; kids.reserve(4ULL*width);
        U threshold=UMAX;
        U generated=0;
        for(unsigned index=0;index<beam.size();++index){
            const auto& node=beam[index];
            for(unsigned wi=0;wi<wheels.size();++wi){
                const auto& w=wheels[wi];
                if(w.p>extension_limit || node.m%w.p==0 || W(node.m)*w.p>UMAX)continue;
                U M=node.m*w.p,z=node.r;
                const U phi=node.phi*(w.p-1);
                const U density=U((W(M)*1000000)/phi);
                for(unsigned k=0;k<w.p;++k){
                    if(W(lo)+(W(z)+M-lo%M)%M<=hi){
                        Row child_live=remove_mask(node.live,w.masks[z%w.p]);
                        unsigned score=weight(child_live);
                        ++generated;
                        U normalized=cost.value(child_live,score)*density;
                        if(normalized<=threshold){
                            kids.push_back({z,M,splitmix(z)^splitmix(M),score,index,wi,normalized});
                            if(kids.size()==4ULL*width){trim(kids,width);if(kids.size()==width)threshold=kids.back().normalized;}
                        }
                    }
                    if(k+1<w.p)z+=node.m;
                }
            }
        }
        trim(kids,width);
        std::vector<BeamNode> next;next.reserve(kids.size());
        for(auto& c:kids){
            const auto& w=wheels[c.which];
            next.push_back({c.r,c.m,c.score,remove_mask(beam[c.parent].live,w.masks[c.r%w.p]),beam[c.parent].phi*(w.p-1)});
        }
        if(next.empty())throw std::runtime_error("empty stage");
        beam=std::move(next);
        auto limits=std::minmax_element(beam.begin(),beam.end(),[](const auto& a,const auto& b){return a.score<b.score;});
        std::cerr<<"stage "<<stage+1<<" generated "<<generated<<" retained "<<beam.size()<<" raw_min "<<limits.first->score<<" raw_max "<<limits.second->score<<" normalized_min_scaled "<<kids.front().normalized<<" normalized_max_scaled "<<kids.back().normalized<<" scale 64000000\n";
    }
    if(trace_file!="-"){
        std::ofstream trace(trace_file);
        if(!trace)throw std::runtime_error("cannot open trace output");
        trace<<"residue\tmodulus\tphi\traw_shifts\tweighted_shifts_scaled64\tnormalized_raw_scaled1e6\tnormalized_weighted_scaled64e6\tn_in_interval\n";
        for(const auto& row:beam){
            U den=U((W(row.m)*1000000)/row.phi);
            unsigned w=cost.value(row.live,row.score);
            W first=W(lo)+(W(row.r)+row.m-lo%row.m)%row.m;
            U size=first>hi?0:U(1+(hi-first)/row.m);
            trace<<row.r<<"\t"<<row.m<<"\t"<<row.phi<<"\t"<<row.score<<"\t"<<w<<"\t"<<row.score*den<<"\t"<<w*den<<"\t"<<size<<"\n";
        }
        trace.close();if(!trace)throw std::runtime_error("failed to write trace");
    }
    std::vector<U> ns;
    U raw=0;
    for(const auto& x:beam){
        W start=W(lo)+(W(x.r)+x.m-lo%x.m)%x.m;
        if(start>hi)continue;
        W count=1+(hi-start)/x.m;
        if(W(raw)+count>150000000)throw std::runtime_error("more than 150M candidates; increase extension depth");
        raw+=U(count);
        for(W n=start;n<=hi;n+=x.m)ns.push_back(U(n));
    }
    std::sort(ns.begin(),ns.end());
    ns.erase(std::unique(ns.begin(),ns.end()),ns.end());
    std::cerr<<"enumerated "<<raw<<" distinct "<<ns.size()<<"\n";
    std::vector<U> hist(cutoff+1);
    unsigned best=cutoff;
    for(U n:ns){
        Row left=active;
        for(const auto& w:wheels)left=remove_mask(left,w.masks[n%w.p]);
        unsigned hits=0;
        for(size_t j=0;j<left.w.size() && hits<cutoff;++j)for(U bits=left.w[j];bits && hits<cutoff;bits&=bits-1){
            U x=sums[64*j+std::countr_zero(bits)];
            if(x>n-3)break;
            U z=n-x;
            if((z&1) && prime(z))++hits;
        }
        if(hits<cutoff)hits=paid_primes(n,full,cutoff).size();
        ++hist[hits];
        if((hits<best || hits<=4) && hits<cutoff){
            best=std::min(best,hits);
            std::cout<<"{\"candidate\":"<<n<<",\"exact_distinct_prime_shifts\":"<<hits<<"}\n"<<std::flush;
        }
    }
    std::cout<<"{\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"individual_weight_scale\":64,\"rank_by_sieve_normalized_count\":true,\"core_modulus\":"<<base_m<<",\"core_residue\":"<<base_r<<",\"starting_wheels\":"<<source_count<<",\"beam_width\":"<<width<<",\"extension_depth\":"<<depth<<",\"extension_prime_limit\":"<<extension_limit<<",\"terminal_progressions\":"<<beam.size()<<",\"raw_member_occurrences\":"<<raw<<",\"distinct_integers_prime_checked\":"<<ns.size()<<",\"clamp\":"<<cutoff<<",\"prime_histogram_clamped\":[";
    for(size_t i=0;i<hist.size();++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"]}\n";
}
int main(int argc,char** argv){
    try{
        if(argc==3 && std::string(argv[1])=="count"){exact(parse(argv[2]));return 0;}
        if(argc==3 && std::string(argv[1])=="prime"){std::cout<<prime(parse(argv[2]))<<"\n";return 0;}
        if(argc!=13 || std::string(argv[1])!="search")throw std::invalid_argument("usage: search LO HI CORE_R CORE_M SEED_TSV WIDTH DEPTH EXTENSION_PRIME_LIMIT CUTOFF SHIFT_WEIGHTS TRACE_TSV");
        U w=parse(argv[7]),d=parse(argv[8]),p=parse(argv[9]),c=parse(argv[10]);
        if(w>100000 || d>10 || p>127 || c>100)throw std::invalid_argument("parameter exceeds limit");
        variable(parse(argv[2]),parse(argv[3]),parse(argv[4]),parse(argv[5]),argv[6],w,d,p,c,argv[11],argv[12]);
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}

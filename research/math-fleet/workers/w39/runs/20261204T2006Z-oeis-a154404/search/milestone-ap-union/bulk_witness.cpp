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

#include <cmath>
#include <numeric>
#include <utility>
#include <fstream>
#include <iomanip>
#include <sstream>
#include <openssl/evp.h>
struct Hasher {
    EVP_MD_CTX* ctx=EVP_MD_CTX_new();
    Hasher(){if(!ctx || EVP_DigestInit_ex(ctx,EVP_sha256(),nullptr)!=1)throw std::runtime_error("SHA-256 init failed");}
    ~Hasher(){EVP_MD_CTX_free(ctx);}
    void add(const unsigned char* data,size_t size){if(EVP_DigestUpdate(ctx,data,size)!=1)throw std::runtime_error("SHA-256 update failed");}
    std::string finish(){
        unsigned char out[32];unsigned length=0;
        if(EVP_DigestFinal_ex(ctx,out,&length)!=1 || length!=32)throw std::runtime_error("SHA-256 finish failed");
        std::ostringstream os;for(unsigned char x:out)os<<std::hex<<std::setw(2)<<std::setfill('0')<<unsigned(x);return os.str();
    }
};
struct Div {unsigned p,inv;};
U floor_sqrt(U n){
    U r=std::sqrt(static_cast<long double>(n));
    while(W(r)*r>n)--r;
    while(W(r+1)*(r+1)<=n)++r;
    return r;
}
unsigned inverse(unsigned m,unsigned p){
    int64_t old_r=m,r=p,old_v=1,v=0;
    while(r){int64_t q=old_r/r,z=old_r-q*r,y=old_v-q*v;old_r=r;r=z;old_v=v;v=y;}
    if(old_r!=1)throw std::logic_error("nonunit inverse");
    old_v%=p;if(old_v<0)old_v+=p;
    return unsigned(old_v);
}
std::vector<Div> divisors(U hi,U M){
    unsigned bound=floor_sqrt(hi);
    std::vector<bool> composite(bound+1);
    std::vector<Div> ps;
    for(unsigned p=2;p<=bound;++p)if(!composite[p]){
        if(M%p){auto inv=inverse(M%p,p);if(U(inv)*(M%p)%p!=1)throw std::logic_error("wrong inverse");ps.push_back({p,inv});}
        if(U(p)*p<=bound)for(U q=U(p)*p;q<=bound;q+=p)composite[q]=true;
    }
    return ps;
}
std::vector<U> basis(const std::vector<U>& full,U n0,U M,unsigned limit){
    std::vector<U> projected;
    for(U x:full)if(x<=n0-3 && std::gcd(n0-x,M)==1)projected.push_back(x);
    std::vector<unsigned> small,cost(projected.size());
    for(unsigned p=2;p<128;++p)if(prime(p) && M%p)small.push_back(p);
    std::vector<U> chosen;
    limit=std::min<unsigned>(limit,projected.size());
    std::vector<bool> seen(projected.size());
    for(unsigned i=0;i<limit;++i){
        unsigned best=0;bool have=false;
        for(unsigned j=0;j<projected.size();++j)if(!seen[j] && (!have || cost[j]<=cost[best])){best=j;have=true;}
        seen[best]=true;U x=projected[best];chosen.push_back(x);
        for(unsigned j=0;j<projected.size();++j)if(!seen[j])for(unsigned p:small)if(projected[j]%p==x%p)cost[j]+=100000/(p-1);
    }
    return chosen;
}
unsigned complete_witnesses(U n,const std::vector<U>& full,unsigned cutoff,uint16_t* indices){
    unsigned count=0;
    std::fill(indices,indices+cutoff,UINT16_MAX);
    for(unsigned i=0;i<full.size();++i){
        if(full[i]>n-3)break;
        U z=n-full[i];
        if((z&1) && prime(z)){indices[count++]=i;if(count==cutoff)break;}
    }
    return count;
}
void run(U lo,U hi,U r,U M,unsigned chunk,unsigned basis_count,unsigned cutoff,const std::string& dump_file){
    if(lo<5 || hi<lo || M<2 || M%2 || !chunk || !basis_count || !cutoff)throw std::invalid_argument("invalid bounds or odd step");
    U limit=floor_sqrt(hi);
    if(limit>100000000)throw std::invalid_argument("exact segmented mode is capped at square root 100M");
    W first=W(lo)+(W(r%M)+M-lo%M)%M;if(first>hi)throw std::invalid_argument("empty class");
    U n0=U(first),total=1+(hi-n0)/M;
    auto full=offsets(hi-3);
    auto xs=basis(full,n0,M,basis_count);
    if(full.size()>=UINT16_MAX)throw std::invalid_argument("witness index too large");
    if(W(chunk)*cutoff>250000000)throw std::invalid_argument("witness buffer too large");
    std::vector<uint16_t> basis_indices;
    for(U x:xs)basis_indices.push_back(std::lower_bound(full.begin(),full.end(),x)-full.begin());
    Hasher entire;
    std::ofstream dump;
    if(dump_file!="-"){dump.open(dump_file,std::ios::binary);if(!dump)throw std::runtime_error("cannot create witness stream");}
    size_t record_size=1+2*cutoff;

    const auto primes=divisors(hi,M);
    std::vector<U> hist(cutoff+1),basis_hist(cutoff+1);
    U fallback=0,sieved_cells=0;unsigned chunk_id=0;
    for(U begin=0;begin<total;){
        const unsigned size=unsigned(std::min<U>(chunk,total-begin));
        U first_n=n0+begin*M;
        std::vector<unsigned char> hits(size),comp(size);
        U remaining=size;unsigned rows=0;
        std::vector<uint16_t> witness(size_t(size)*cutoff,UINT16_MAX);
        for(U x:xs){
            std::fill(comp.begin(),comp.end(),0);
            U z0=first_n-x,last=z0+U(size-1)*M;
            unsigned maxq=floor_sqrt(last);
            for(const auto& d:primes){
                U p=d.p;if(p>maxq)break;
                U k=(p-(z0%p))*d.inv%p;
                U sq=p*p;
                if(sq>z0){
                    U floor=U((W(sq)-z0+M-1)/M);
                    if(k<floor)k+=((floor-k+p-1)/p)*p;
                }
                for(;k<size;k+=p)comp[k]=1;
            }
            for(unsigned k=0;k<size;++k)if(!comp[k] && hits[k]<cutoff){
                // The basis is coprime to even M, so every residual is odd.
                witness[size_t(k)*cutoff+hits[k]]=basis_indices[rows];
                if(++hits[k]==cutoff)--remaining;
            }
            ++rows;
            if(remaining*1000<=U(size)*12)break;
        }
        sieved_cells+=U(rows)*size;fallback+=remaining;
        std::vector<U> local_hist(cutoff+1);
        std::vector<unsigned char> bytes;bytes.reserve(16384*record_size);
        Hasher segment;
        auto flush=[&](){
            if(bytes.empty())return;
            segment.add(bytes.data(),bytes.size());entire.add(bytes.data(),bytes.size());
            if(dump.is_open())dump.write(reinterpret_cast<const char*>(bytes.data()),bytes.size());
            bytes.clear();
        };
        for(unsigned k=0;k<size;++k){
            ++basis_hist[hits[k]];
            U n=first_n+U(k)*M;uint16_t* row=&witness[size_t(k)*cutoff];
            unsigned c=hits[k];
            if(c<cutoff){
                c=complete_witnesses(n,full,cutoff,row);
                if(c<hits[k])throw std::logic_error("prime sieve gave impossible lower bound");
            }
            ++local_hist[c];++hist[c];
            if(c<cutoff && c<=4)std::cout<<"{\"candidate\":"<<n<<",\"exact_distinct_prime_shifts\":"<<c<<"}\n"<<std::flush;
            bytes.push_back(static_cast<unsigned char>(c));
            for(unsigned j=0;j<cutoff;++j){bytes.push_back(row[j]&255);bytes.push_back(row[j]>>8);}
            if(bytes.size()==16384*record_size)flush();
        }
        flush();
        std::cout<<"{\"chunk\":"<<chunk_id+1<<",\"first_n\":"<<first_n<<",\"last_n\":"<<first_n+U(size-1)*M
                 <<",\"records\":"<<size<<",\"basis_rows\":"<<rows<<",\"fallback\":"<<remaining
                 <<",\"witness_bytes\":"<<U(size)*record_size<<",\"witness_sha256\":\""<<segment.finish()<<"\",\"histogram\":[";
        for(unsigned i=0;i<local_hist.size();++i)std::cout<<(i?",":"")<<local_hist[i];
        std::cout<<"]}\n"<<std::flush;
        std::cerr<<"chunk "<<++chunk_id<<" n "<<size<<" exact_prime_sieve_rows "<<rows<<" fallback "<<remaining<<"\n";
        begin+=size;
    }
    if(dump.is_open()){dump.close();if(!dump)throw std::runtime_error("failed to dump witness stream");}
    std::cout<<"{\"witness_record_bytes\":"<<record_size<<",\"witness_stream_sha256\":\""<<entire.finish()<<"\",\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"residue\":"<<r%M<<",\"modulus\":"<<M<<",\"first_n\":"<<n0<<",\"last_n\":"<<n0+(total-1)*M<<",\"whole_progression_checked\":"<<total<<",\"max_prime_sieve_rows\":"<<xs.size()<<",\"sieved_cells\":"<<sieved_cells<<",\"exact_full_fallback_count\":"<<fallback<<",\"clamp\":"<<cutoff<<",\"histogram_clamped\":[";
    for(unsigned i=0;i<hist.size();++i)std::cout<<(i?",":"")<<hist[i];
    std::cout<<"],\"basis_witness_histogram_clamped\":[";for(unsigned i=0;i<basis_hist.size();++i)std::cout<<(i?",":"")<<basis_hist[i];
    std::cout<<"],\"basis_shifts\":[";for(unsigned i=0;i<xs.size();++i)std::cout<<(i?",":"")<<xs[i];
    std::cout<<"]}\n";
}
int main(int argc,char**argv){
    try{
        if(argc!=9)throw std::invalid_argument("LO HI RESIDUE MODULUS CHUNK_LENGTH MAX_SIEVE_ROWS CUTOFF WITNESS_DUMP_OR_DASH");
        U k=parse(argv[5]),b=parse(argv[6]),c=parse(argv[7]);
        if(k>100000000 || b>1000 || c>100)throw std::invalid_argument("run limits exceeded");
        run(parse(argv[1]),parse(argv[2]),parse(argv[3]),parse(argv[4]),k,b,c,argv[8]);
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}

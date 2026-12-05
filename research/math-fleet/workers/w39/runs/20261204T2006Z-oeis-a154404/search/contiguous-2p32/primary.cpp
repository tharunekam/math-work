// Check every integer in an inclusive shard by all-integer prime sieving and shifted coverage.
#define main previous_bulk_main
#include "../milestone-ap-union/bulk_witness.cpp"
#undef main
#include <filesystem>

namespace cm {
constexpr U start=50000000000001ULL, total=U(1)<<32, chunk=U(1)<<22, halo=U(1)<<20;
void need(bool value,const char* message){if(!value)throw std::runtime_error(message);}
std::vector<unsigned> primes(unsigned bound){
    std::vector<bool> crossed(bound+1);std::vector<unsigned> table;
    for(unsigned p=2;p<=bound;++p)if(!crossed[p]){
        table.push_back(p);
        if(U(p)*p<=bound)for(unsigned k=p*p;k<=bound;k+=p)crossed[k]=true;
    }
    return table;
}
std::string digest(const std::vector<U>& words,size_t length){
    static_assert(std::endian::native==std::endian::little);
    Hasher h;h.add(reinterpret_cast<const unsigned char*>(words.data()),length*sizeof(U));return h.finish();
}
void add_u64(Hasher& h,U n){
    unsigned char data[8];for(int i=0;i<8;++i)data[i]=(n>>(8*i))&255;h.add(data,8);
}
std::vector<U> prime_mask(U lo,U hi,const std::vector<unsigned>& table,U& count){
    const size_t n=hi-lo+1;std::vector<unsigned char> isprime(n,1);
    for(U p:table){
        const U sq=p*p;if(sq>hi)break;
        const U first=std::max(sq, lo+(p-lo%p)%p);
        for(U j=first-lo;j<n;j+=p)isprime[j]=0;
    }
    std::vector<U> bits((n+63)/64+1);count=0;
    for(size_t i=0;i<n;++i)if(isprime[i]){bits[i>>6]|=U(1)<<(i&63);++count;}
    return bits;
}
void zero_certificate(U n,const std::vector<U>& full,const std::vector<unsigned>& table,
                      const std::filesystem::path& directory){
    std::ofstream o(directory/("zero-"+std::to_string(n)+".json"));
    need(o.good(),"cannot write candidate certificate");
    o<<"{\"n\":"<<n<<",\"columns\":[\"shift\",\"residual\",\"proper_divisor\"],\"rows\":[";
    bool comma=false;
    for(U x:full){
        if(x>n-3)break;const U z=n-x;U factor=0;
        for(U p:table){if(p*p>z)break;if(z%p==0){factor=p;break;}}
        need(1<factor&&factor<z&&z%factor==0,"low candidate has a prime residual under trial division");
        if(comma)o<<',';comma=true;o<<'['<<x<<','<<z<<','<<factor<<']';
    }
    o<<"]}\n";o.close();need(o.good(),"candidate certificate write failed");
}
void list(std::ostream& o,const std::vector<U>& v){
    o<<'[';for(size_t i=0;i<v.size();++i)o<<(i?",":"")<<v[i];o<<']';
}
void run(U lo,U hi,const std::filesystem::path& output){
    need(lo>=start&&hi<start+total&&lo<=hi,"outside the fixed search interval");
    const auto full=offsets(hi-3);const auto small=offsets(halo);
    need(!small.empty()&&small.front()==2&&small.back()<=halo,"small offsets");
    const auto table=primes(unsigned(floor_sqrt(hi)));
    std::ofstream out(output);need(out.good(),"receipt output");
    U allsmall=0,allfallback=0;std::vector<U> allzero;unsigned ci=0;
    for(U L=lo;L<=hi;){
        const U H=std::min(hi,L+chunk-1),N=H-L+1,base=L-halo;
        const size_t words=(N+63)/64;U prime_count;
        const auto mask=prime_mask(base,H,table,prime_count);
        const std::string prime_sha=digest(mask,mask.size()-1);
        std::vector<U> left(words,~U(0)),hits(small.size());
        if(N%64)left.back()=(U(1)<<(N%64))-1;
        std::vector<unsigned> active(words);std::iota(active.begin(),active.end(),0);
        U fast=0;
        for(size_t i=0;i<small.size()&&!active.empty();++i){
            const U offset=halo-small[i],wordoff=offset>>6;const unsigned bit=offset&63;
            size_t written=0;U cleared=0;
            for(const unsigned w:active){
                const size_t pos=w+wordoff;
                U primebits=mask[pos]>>bit;
                if(bit)primebits|=mask[pos+1]<<(64-bit);
                U hit=left[w]&primebits;cleared+=std::popcount(hit);
                left[w]^=hit;if(left[w])active[written++]=w;
            }
            active.resize(written);hits[i]=cleared;fast+=cleared;
        }
        const std::string remaining_sha=digest(left,words),hist_sha=digest(hits,hits.size());
        U found=0,uncovered=0;Hasher fall;std::vector<U> zero;
        for(auto w:active){
            U bits=left[w];
            while(bits){
                const unsigned b=std::countr_zero(bits);bits&=bits-1;
                const U n=L+64*U(w)+b;need(n<=H,"invalid final partial word");
                U witness=0;
                // Full registered index range at this n, independently of the small-mask choice.
                for(auto it=full.rbegin();it!=full.rend();++it){
                    const U x=*it;
                    if(x<=n-3&&((n-x)&1)&&prime(n-x)){witness=x;break;}
                }
                add_u64(fall,n);add_u64(fall,witness);
                if(witness)++found;
                else {zero_certificate(n,full,table,output.parent_path());zero.push_back(n);++uncovered;}
            }
        }
        need(fast+found+uncovered==N,"coverage cardinality invariant");
        allsmall+=fast;allfallback+=found;allzero.insert(allzero.end(),zero.begin(),zero.end());
        out<<"{\"chunk\":"<<ci<<",\"lo\":"<<L<<",\"hi\":"<<H<<",\"total\":"<<N
           <<",\"prime_sieve_lo\":"<<base<<",\"prime_sieve_hi\":"<<H<<",\"prime_count\":"<<prime_count
           <<",\"sieved_prime_mask_sha256\":\""<<prime_sha<<"\",\"small_witnessed\":"<<fast
           <<",\"small_offset_histogram_sha256\":\""<<hist_sha<<"\",\"after_small_mask_sha256\":\""<<remaining_sha
           <<"\",\"fallback_tested\":"<<found+uncovered<<",\"fallback_witnessed\":"<<found
           <<",\"fallback_pairs_sha256\":\""<<fall.finish()<<"\",\"zeros\":";list(out,zero);
        out<<"}\n"<<std::flush;need(out.good(),"could not persist chunk");
        if((++ci)%16==0)std::cout<<"primary completed "<<ci<<" chunks, through "<<H<<"\n"<<std::flush;
        L=H+1;
    }
    need(allsmall+allfallback+allzero.size()==hi-lo+1,"shard total");
    out<<"{\"summary\":true,\"lo\":"<<lo<<",\"hi\":"<<hi<<",\"total\":"<<hi-lo+1
       <<",\"represented\":"<<allsmall+allfallback<<",\"small_witnessed\":"<<allsmall
       <<",\"fallback_witnessed\":"<<allfallback<<",\"small_offset_count\":"<<small.size()
       <<",\"chunks\":"<<ci<<",\"zeros\":";list(out,allzero);out<<"}\n";out.close();
    need(out.good(),"could not persist summary");
}
}
int main(int argc,char** argv){
    try{
        if(argc!=7||std::string(argv[1])!="--lo"||std::string(argv[3])!="--hi"||std::string(argv[5])!="--output")
            throw std::invalid_argument("--lo L --hi H --output FILE");
        cm::run(parse(argv[2]),parse(argv[4]),argv[6]);return 0;
    }catch(const std::exception& e){std::cerr<<e.what()<<'\n';return 1;}
}

// A154258 representation search with bounded memory. Uses exact division throughout.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U = std::uint64_t;
using std::vector;

vector<U> trial_divisors(U high) {
    vector<U> ps;
    for (U p=3; p<=high/p; p+=2) {
        bool ok=true;
        for (U q:ps) {
            if (q>p/q) break;
            if (p%q==0) {ok=false;break;}
        }
        if (ok) ps.push_back(p);
    }
    return ps;
}

bool odd_prime(U v,const vector<U>& ps) {
    if (v<3 || !(v&1)) return false;
    for (U q:ps) {
        if (q>v/q) break;
        if (v%q==0) return false;
    }
    return true;
}

vector<U> shifts(U high, bool even_inputs) {
    vector<U> fib, out;
    for (U a=1,b=2;a<=high;) {
        fib.push_back(a);
        U c=a+b; a=b; b=c;
    }
    for (U t:fib) {
        if (t>(high-3)/t) break;
        for (U s:fib) {
            if (s>high-3-t*t) break;
            const bool valid = even_inputs ? (s%2 != t%2) : (s%2 && t%2);
            if (valid) out.push_back((s+t*t+U(even_inputs))/2);
        }
    }
    std::sort(out.begin(),out.end()); out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

// Word bit j represents the odd integer 2*(start+j)+1, with padding cleared.
vector<U> sieve(U start,U end,const vector<U>& ps) {
    U n=end-start;
    vector<U> bits((n+63)/64+1,~U(0));
    for(U p:ps) {
        U i=(p*p-1)/2;
        if(i>=end) break;
        if(i<start) i+=((start-i+p-1)/p)*p;
        for (;i<end;i+=p) bits[(i-start)/64]&=~(U(1)<<((i-start)%64));
    }
    if (!start) bits[0]&=~U(1);
    bits.back()=0;
    if (n%64) bits[n/64]&=(U(1)<<(n%64))-1;
    return bits;
}

U slice(const vector<U>& b,U at,U offset) {
    if(offset>at) return offset-at<64 ? b[0]<<(offset-at) : 0;
    U i=at-offset, a=i/64, k=i%64;
    return k ? (b[a]>>k)|(b[a+1]<<(64-k)) : b[a];
}

int main(int argc, char** argv) {
    if(argc<3 || argc>4) return 2;
    std::string parity=argc==4 ? argv[3] : "odd";
    if (parity!="odd" && parity!="even") return 2;
    bool even_inputs=parity=="even";
    U lo=std::stoull(argv[1]), hi=std::stoull(argv[2]);
    if(lo<5 || hi<lo || hi>1000000000000ULL) return 2;
    U start=even_inputs ? (lo+1)/2 : lo/2;
    U stop=even_inputs ? hi/2+1 : (hi+1)/2;
    auto ps=trial_divisors(hi), ds=shifts(hi,even_inputs);
    constexpr U per_segment=1ULL<<21, small=1ULL<<18;
    auto fallback=std::upper_bound(ds.begin(),ds.end(),small);
    U passed_small=0, passed_large=0, missing=0, segments=0;
    for(U first=start;first<stop;first+=per_segment) {
        U last=std::min(stop,first+per_segment), pad=first>small ? first-small : 0;
        auto bits=sieve(pad,last,ps);
        for(U i=first;i<last;i+=64) {
            U w=std::min<U>(64,last-i);
            U alive=w==64 ? ~U(0) : (U(1)<<w)-1;
            for(auto d=ds.begin();d!=fallback && alive;++d)
                alive &= ~slice(bits,i-pad,*d);
            passed_small+=w-std::popcount(alive);
            while(alive) {
                U n=2*(i+std::countr_zero(alive))+U(!even_inputs);
                alive&=alive-1;
                bool found=false;
                for(auto d=fallback;d!=ds.end() && 2*(*d)<=n-3+U(even_inputs);++d) {
                    if(odd_prime(n+U(even_inputs)-2*(*d),ps)) {found=true; break;}
                }
                if(found) ++passed_large;
                else {++missing; std::cout<<"UNCOVERED "<<n<<std::endl;}
            }
        }
        ++segments;
    }
    std::cout<<"low="<<lo<<" high="<<hi<<" parity="<<parity<<" "<<parity<<"_count="<<stop-start
             <<" small_shift_hits="<<passed_small<<" large_shift_hits="<<passed_large
             <<" uncovered="<<missing<<" segments="<<segments
             <<" small_shifts="<<fallback-ds.begin()<<" all_shifts="<<ds.size()<<'\n';
    return (missing || passed_small+passed_large!=stop-start) ? 1 : 0;
}

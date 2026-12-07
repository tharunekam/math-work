#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = __uint128_t;
std::ostream& operator<<(std::ostream& stream, U n) {
    char buf[40];
    char *end=buf+sizeof(buf), *p=end;
    do { *--p=char('0'+unsigned(n%10)); n/=10; } while(n!=0);
    return stream.write(p,end-p);
}

using Wide = __uint128_t;

struct Search {
    unsigned digits;
    bool draw_integers;
    U limit;
    U ten[22]{1};
    unsigned first_min, first_max;
    bool suffix_residue[100][81]{};
    std::vector<unsigned> primes;
    U prefixes = 0, length_cells = 0, brackets = 0, integer_roots = 0, fixed = 0;
    U stopped_prime_loops=0, impossible_simple_tails=0;

    explicit Search(unsigned d,bool trace,unsigned low,unsigned high) : digits(d), draw_integers(trace), first_min(low), first_max(high) {
        for (unsigned i = 1; i <= 21; ++i) ten[i] = 10 * ten[i-1];
        for (unsigned f=0; f<100; ++f) {
            for (unsigned t=1; t<100; ++t) {
                if (t%2==0 || t%5==0) continue;
                unsigned power=1;
                for (unsigned e=1; e<=80; ++e) {
                    power=power*t%100;
                    unsigned modulus=(e<10 ? 10 : 100);
                    if ((f*power)%modulus == e%modulus) suffix_residue[f][e]=true;
                }
            }
        }
        limit = ten[d] - 1;
        // Once the first factor is present, its encoding occupies at least two digits.
        // At the root the existing cubic stopping rule is unconditional.
        unsigned lo=0, hi=22'000'000;
        while(lo+1<hi){
            unsigned mid=lo+(hi-lo)/2;
            if(U(mid)*mid*mid<=limit) lo=mid; else hi=mid;
        }
        const unsigned biggest=std::max(lo,d<4?0u:unsigned(ten[(d-4)/2]-1));
        std::vector<bool> composite(biggest+1);
        for (U p = 2; p <= biggest; ++p) {
            if (composite[p]) continue;
            primes.push_back(p);
            if (p*p <= biggest) {
                for (U j = p*p; j <= biggest; j += p) composite[j] = true;
            }
        }
    }

    unsigned width(U value) const {
        return std::upper_bound(ten, ten+22, value) - ten;
    }

    static bool prime(U q) {
        if (q < 2 || (q % 2 == 0 && q != 2)) return false;
        for (U k = 3; k <= q/k; k += 2) if (q%k == 0) return false;
        return true;
    }

    static int compare(U prefix, U q, unsigned e, U target) {
        Wide partial = prefix;
        for (unsigned i = 0; i < e; ++i) {
            if(__builtin_mul_overflow(partial, Wide(q), &partial)) return 1;
            if (partial > target) return 1;
        }
        return partial < target ? -1 : 0;
    }

    void record(U f, U code, U q, unsigned e, U n) {
        ++integer_roots;
        if (draw_integers) std::cout << "INTEGER F=" << f << " C=" << code << " q=" << q << " e=" << e << " n=" << n << "\n";
        if (!prime(q)) return;
        ++fixed;
        std::cout << "FIXED n=" << n << " F=" << f << " C=" << code
                  << " q=" << q << " e=" << e << "\n" << std::flush;
    }

    void terminal(U f, U c, unsigned w, U qmin) {
        if (f > 10 && f % 2 && f % 5 && Wide(10)*c < f-10 && f-10 <= Wide(100)*c) {
            for (unsigned l = width(qmin); w+l+1 <= digits; ++l) {
                ++length_cells;
                U num = 10*c*ten[l]+1;
                U den = f-10;
                if (w+l+1!=digits || num%den) continue;
                U q=num/den;
                if (q < qmin || !(ten[l-1]<=q && q<ten[l])) continue;
                U n = f*q;
                if (n<=limit) record(f,c,q,1,n);
            }
        }
        Wide least = Wide(f)*qmin;
        for (unsigned e = 2; ; ++e) {
            least *= qmin;
            if (least>limit) break;
            if ((f%2==0 && e%2) || (f%5==0 && e%5)) continue;
            if (qmin>5 && !suffix_residue[f%100][e]) continue;
            unsigned ew = width(e);
            U b = ten[ew];
            for (unsigned l=width(qmin); w+l+ew<=digits; ++l) {
                if(w+l+ew!=digits) continue;
                U lo=std::max(qmin,ten[l-1]), hi=ten[l]-1;
                if (lo>hi) continue;
                U offset=c*b*ten[l]+e;
                ++length_cells;
                if (compare(f,lo,e,offset+b*lo)>0) {
                    if (lo==ten[l-1]) break;
                    continue;
                }
                if (compare(f,hi,e,offset+b*hi)<0) continue;
                ++brackets;
                while (lo<hi) {
                    U mid=lo+(hi-lo)/2;
                    if (compare(f,mid,e,offset+b*mid)>=0) hi=mid;
                    else lo=mid+1;
                }
                if (compare(f,lo,e,offset+b*lo)==0) record(f,c,lo,e,offset+b*lo);
            }
        }
    }

    bool minimum_terminal_fits(U f,U qmin) const {
        const unsigned required=(f%2==0 ? 2 : 1)*(f%5==0 ? 5 : 1);
        Wide n=f;
        for (unsigned i=0;i<required;++i) {
            n*=qmin;
            if(n>limit) return false;
        }
        return true;
    }

    void visit(U f,U c,unsigned w,std::size_t start,U qmin) {
        ++prefixes;
        if(w || first_min<=2) terminal(f,c,w,qmin);
        for (std::size_t i=start;i<primes.size();++i) {
            U p=primes[i];
            if(!w && p<first_min) continue;
            if(!w && p>first_max) break;
            unsigned pw=width(p);
            if (w+2*pw+2>digits || Wide(f)*p*(p+1)>limit) break;
            // If this new prime and every later prime occurred once,
            // the prefix-to-encoding ratio would fall at every step.
            // For F <= 100(C+1) a single new p already makes Fp <= 10 C'.
            // Hence either p or a later prime must occur at least twice.
            if (f <= 100*(Wide(c)+1) && Wide(f)*p*p*(p+1)>limit) {
                ++stopped_prime_loops;
                break;
            }
            if (f%2==0 || f%5==0) {
                if (!minimum_terminal_fits(static_cast<U>(Wide(f)*p),p+1)) break;
            }
            Wide power_f=f;
            U next_block=c*ten[pw]+p;
            for (unsigned e=1;;++e) {
                power_f*=p;
                unsigned ew=width(e);
                if (w+pw+ew+width(p+1)+1>digits || power_f*(p+1)>limit) break;
                if (!minimum_terminal_fits(static_cast<U>(power_f),p+1)) break;
                U encoded=next_block*ten[ew]+e;
                if (power_f <= 10*Wide(encoded) && power_f*(p+1)*(p+1)>limit) {
                    ++impossible_simple_tails;
                    continue;
                }
                visit(static_cast<U>(power_f),encoded,w+pw+ew,i+1,p+1);
            }
        }
    }
};

int main(int argc,char**argv) {
    if(argc!=2 && argc!=4) return 2;
    unsigned d=std::stoul(argv[1]);
    if(d<2 || d>20) return 2;
    const unsigned low=argc==4 ? std::stoul(argv[2]) : 2, high=argc==4 ? std::stoul(argv[3]) : 100000000;
    if(low<2 || high<low) return 2;
    Search s(d,true,low,high);
    s.visit(1,0,0,0,2);
    std::cout<<"first_prime_lo="<<low<<" first_prime_hi="<<high<<" exact_digits="<<d<<" max_n="<<s.limit<<" prefix_nodes="<<s.prefixes
             <<" exact_terminal_widths="<<s.length_cells<<" repeated_terminal_brackets="<<s.brackets
             <<" stopped_prime_loops="<<s.stopped_prime_loops<<" impossible_simple_tails="<<s.impossible_simple_tails
             <<" integer_roots="<<s.integer_roots<<" fixed_points="<<s.fixed<<"\n";
}

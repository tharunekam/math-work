#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;

struct Search {
    unsigned digits;
    bool draw_integers;
    U limit;
    U ten[19]{1};
    std::vector<unsigned> primes;
    U prefixes = 0, length_cells = 0, brackets = 0, integer_roots = 0, fixed = 0;

    explicit Search(unsigned d,bool trace) : digits(d), draw_integers(trace) {
        for (unsigned i = 1; i <= 18; ++i) ten[i] = 10 * ten[i-1];
        limit = ten[d] - 1;
        const auto biggest = ten[(d-2)/2] - 1;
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
        return std::upper_bound(ten, ten+19, value) - ten;
    }

    static bool prime(U q) {
        if (q < 2 || (q % 2 == 0 && q != 2)) return false;
        for (U k = 3; k <= q/k; k += 2) if (q%k == 0) return false;
        return true;
    }

    static int compare(U prefix, U q, unsigned e, U target) {
        Wide partial = prefix;
        for (unsigned i = 0; i < e; ++i) {
            partial *= q;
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
                if (num%den) continue;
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
            unsigned ew = width(e);
            U b = ten[ew];
            for (unsigned l=width(qmin); w+l+ew<=digits; ++l) {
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

    void visit(U f,U c,unsigned w,std::size_t start,U qmin) {
        ++prefixes;
        terminal(f,c,w,qmin);
        for (std::size_t i=start;i<primes.size();++i) {
            U p=primes[i];
            unsigned pw=width(p);
            if (w+2*pw+2>digits || Wide(f)*p*(p+1)>limit) break;
            Wide power_f=f;
            U next_block=c*ten[pw]+p;
            for (unsigned e=1;;++e) {
                power_f*=p;
                unsigned ew=width(e);
                if (w+pw+ew+width(p+1)+1>digits || power_f*(p+1)>limit) break;
                U encoded=next_block*ten[ew]+e;
                visit(static_cast<U>(power_f),encoded,w+pw+ew,i+1,p+1);
            }
        }
    }
};

int main(int argc,char**argv) {
    if(argc!=2 && argc!=3) return 2;
    unsigned d=std::stoul(argv[1]);
    if(d<2 || d>18) return 2;
    Search s(d,argc==3);
    s.visit(1,0,0,0,2);
    std::cout<<"max_digits="<<d<<" max_n="<<s.limit<<" prefix_nodes="<<s.prefixes
             <<" exact_terminal_widths="<<s.length_cells<<" repeated_terminal_brackets="<<s.brackets
             <<" integer_roots="<<s.integer_roots<<" fixed_points="<<s.fixed<<"\n";
}

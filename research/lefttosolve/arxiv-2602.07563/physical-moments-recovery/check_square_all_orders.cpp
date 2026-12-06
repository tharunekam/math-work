#include <gmpxx.h>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
using Q = mpq_class;
using Series = std::vector<Q>;

Z absolute(const Z& a) { return a < 0 ? -a : a; }
Z gcd_of(const Z& a, const Z& b) { Z g; mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return g; }
Z lcm_of(const Z& a, const Z& b) { Z g; mpz_lcm(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); return g; }
Z power(const Z& a, unsigned e) { Z r; mpz_pow_ui(r.get_mpz_t(),a.get_mpz_t(),e); return r; }

void primitive(std::vector<Z>& row) {
    Z g=0;
    for (const auto& a : row) { g=gcd_of(g,a); if (g==1) break; }
    if (g==0) throw std::logic_error("zero polynomial");
    if (g!=1) for (auto& a : row) a/=g;
}

bool schur(const Series& P,const Q& R) {
    const unsigned d=P.size()-1;
    Z B=1;
    for (const Q& c : P) B=lcm_of(B,c.get_den());
    std::vector<Z> row(d+1);
    for (unsigned j=0;j<=d;j++)
        row[j]=P[j].get_num()*(B/P[j].get_den())*power(R.get_num(),j)*power(R.get_den(),d-j);
    primitive(row);
    while (row.size()>1) {
        const unsigned n=row.size()-1;
        if (absolute(row[0])<=absolute(row[n])) return false;
        std::vector<Z> next(n);
        for (unsigned j=0;j<n;j++) next[j]=row[0]*row[j]-row[n]*row[n-j];
        primitive(next);
        row.swap(next);
    }
    return row[0]!=0;
}

void verify(unsigned k) {
    if (k<2) throw std::invalid_argument("k must be at least two");
    const unsigned d=k*(k-1)/2, ord=d+2;
    Q zero=0;
    Series alpha;
    std::vector<Series> prev(1,Series(ord+1));
    prev[0][0]=1;
    // Column j only uses the prior stage and the already computed column j-1.
    for (unsigned i=1;i<=k;i++) {
        std::vector<Series> next(i+1,Series(ord+1));
        for (unsigned j=0;j<=i;j++) {
            Q A=0;
            if(j<i) { A=Q(k*(i-j),(k-j)*i); A.canonicalize(); alpha.push_back(A); }
            Q C=Q(k*(i-j+1),i); C.canonicalize();
            for (unsigned p=0;p<=ord;p++) {
                Q term=0;
                if(j<i) term+=prev[j][p]/(k-j);
                if(j>0) term+=prev[j-1][p];
                if(p>0) {
                    if(j>0) term+=C*next[j-1][p-1];
                    term+=A*next[j][p-1];
                }
                next[j][p]=term;
            }
        }
        prev.swap(next);
    }
    Series P=prev.back();
    for (const auto& a:alpha)
        for(unsigned i=ord;i>=1;i--) P[i]-=a*P[i-1];
    if(P[0]!=1 || P[d]==0 || P[d+1]!=0 || P[d+2]!=0)
        throw std::logic_error("physical numerator degree or normalization");
    P.resize(d+1);
    for (unsigned denominator : {k*k, 2*k*k, 4*k*k, 8*k*k, 16*k*k}) {
        Q R(denominator+1,denominator);
        if (!schur(P,R)) continue;
        Q rho=0;
        unsigned unit=0;
        for(const Q& a:alpha) { if(a==1) ++unit; else if(a>rho) rho=a; }
        if(unit!=2*k-1) throw std::logic_error("incorrect first-pole multiplicity");
        Q small=(alpha.size()-unit)*rho, numerator=Q(d)/R;
        unsigned cutoff=1;
        while(small+numerator>=1) {small*=rho; numerator/=R; ++cutoff;}
        // All rates divide this scale; extend it only if some numerator coefficient
        // has additional prime divisibility. This avoids factoring large integers.
        Z B=1;
        for(const Q& a:alpha) B=lcm_of(B,a.get_den());
        for(unsigned i=1;i<=d;i++) {
            Z b_i=power(B,i);
            if(b_i%P[i].get_den()!=0) B=lcm_of(B,P[i].get_den());
        }
        std::vector<Z> C(d+1), rates, acc(alpha.size(),1), sums(cutoff+1,0);
        for (unsigned i=0;i<=d;i++) C[i]=P[i].get_num()*(power(B,i)/P[i].get_den());
        for(const Q& a:alpha) rates.push_back(a.get_num()*(B/a.get_den()));
        sums[0]=d;
        Z scale=1;
        for(unsigned p=1;p<cutoff;p++) {
            scale*=B;
            if(p<=d) sums[p]=-Z(p)*C[p];
            for(unsigned i=1;i<=std::min(d,p-1);i++) sums[p]-=C[i]*sums[p-i];
            Z moment=-sums[p];
            for(unsigned i=0;i<rates.size();i++) {acc[i]*=rates[i];moment+=acc[i];}
            if(moment<k*scale || moment>2*k*scale) throw std::logic_error("cumulant bound failed");
        }
        std::cout<<"k="<<k<<" degree="<<d<<" radius="<<R<<" tail_from="<<cutoff
                 <<" unit_poles="<<unit<<" finite_orders="<<(cutoff-1)<<" PASS"<<std::endl;
        return;
    }
    throw std::runtime_error("strict disk could not be certified");
}
int main(int argc,char**argv) {
    for(int i=1;i<argc;i++) verify(std::stoul(argv[i]));
}

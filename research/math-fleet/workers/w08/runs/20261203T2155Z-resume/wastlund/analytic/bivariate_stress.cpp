// Exact bivariate prefix log-MGF; build with g++ -O2 -std=c++17 file.cpp -lgmpxx -lgmp.
#include <algorithm>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using Rational = mpq_class;
using Row = std::vector<Rational>;
using Series = std::vector<Row>;

bool check(int m, int i, int j, int pmax, int qmax) {
    const int last = std::max(i,j);
    Series unit(pmax+1,Row(qmax+1));
    unit[0][0]=1;
    std::vector<Series> next(last+2,unit);
    for (int s=last;s>0;--s) {
        std::vector<Series> layer(s+1,unit);
        int horizon=m-s;
        for(int live=0;live<=s;++live) {
            int rate=horizon+live;
            if(!rate) continue;
            for (int p=0;p<=pmax;++p) for(int q=0;q<=qmax;++q) {
                Rational v=next[live+1][p][q]*horizon;
                if(live) {
                    Rational t=layer[live-1][p][q];
                    if(p && s<=i) t+=layer[live][p-1][q];
                    if(q && s<=j) t+=layer[live][p][q-1];
                    v+=live*t;
                }
                layer[live][p][q]=v/rate;
            }
        }
        next.swap(layer);
    }
    // Normalize by the explicit marginal transform of Z_j before taking log in x.
    Series f=next[1];
    for (int l=1;l<=j;++l) {
        Rational a(l,m-j+l); a.canonicalize();
        for(int p=0;p<=pmax;++p) for(int q=qmax;q>0;--q)
            f[p][q]-=a*f[p][q-1];
    }
    for(int q=0;q<=qmax;++q) if(f[0][q]!=(q==0)) std::abort();
    Series weighted_log=unit;
    for(int p=1;p<=pmax;++p) for(int q=0;q<=qmax;++q) {
        Rational z=p*f[p][q];
        for(int u=1;u<p;++u) for(int v=0;v<=q;++v)
            z-=weighted_log[u][v]*f[p-u][q-v];
        weighted_log[p][q]=z;
        if(i==1 && q && p==1) {
            mpz_class den;mpz_ui_pow_ui(den.get_mpz_t(),m,q+1);
            if(z!=Rational(1,den)) std::abort();
        }
        if(z<=0) {
            std::cout<<"NEGATIVE m="<<m<<" i="<<i<<" j="<<j<<" p="<<p<<" q="<<q<<" p*[x^p y^q] log F="<<z<<std::endl;
            return false;
        }
    }
    return true;
}
int main(int argc,char** argv) {
    if (argc != 5) return 1;
    int min_m=atoi(argv[1]), max_m=atoi(argv[2]), pmax=atoi(argv[3]), qmax=atoi(argv[4]);
    for(int m=min_m;m<=max_m;++m) {
        int pairs=0;
        for(int j=2;j<=m;++j) for(int i=1;i<=m;++i) if(i!=j) {
            if(!check(m,i,j,pmax,qmax)) return 2;
            ++pairs;
        }
        std::cout<<"m="<<m<<" pairs="<<pairs<<" exact positive mixed coefficients="<<pairs*pmax*qmax<<std::endl;
    }
}

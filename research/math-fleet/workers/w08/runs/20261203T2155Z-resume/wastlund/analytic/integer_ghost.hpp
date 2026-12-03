#pragma once
#include <gmpxx.h>
#include <vector>
using Z=mpz_class;
using Row=std::vector<Z>;
using Matrix=std::vector<Row>;

inline Row cumulants(int k,int m,int n,int pmax,const Z& M,const Z& N) {
    Matrix prev(k+2,Row(pmax+1));
    prev[0][0]=1;
    for(int i=1;i<=k;++i) {
        const Z b=N/(n-k+i);
        Matrix next(k+2,Row(pmax+1));
        for(int d=i;d>=0;--d) {
            Z a=0;
            if(d) a=M/(m-i+d);
            for(int p=0;p<=pmax;++p) {
                Z value=prev[d][p];
                if(d) value+=a*prev[d-1][p];
                if(p) {
                    value+=(d+1)*b*next[d+1][p-1];
                    if(d) value+=d*a*b*next[d][p-1];
                }
                next[d][p]=value;
            }
        }
        next.swap(prev);
    }
    Row K(pmax+1);
    for(int p=1;p<=pmax;++p) {
        Z result=p*prev[0][p];
        for(int r=1;r<p;++r) result-=K[r]*prev[0][p-r];
        K[p]=result;
    }
    return K;
}


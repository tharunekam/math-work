// g++ -O2 -std=c++17 scalar_parameter.cpp -lgmpxx -lgmp
// Newton coefficients of p [t^p] log E exp(t prod_{j=1}^k(s+j) C_{k,m,s+k}).
#include <algorithm>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using Q=mpq_class;
using Z=mpz_class;
using Series=std::vector<Q>;

Series values(int k,int m,int s,int order) {
    Series unit(order+1); unit[0]=1;
    std::vector<Series> next(k+2,unit);
    Z denom=1;
    for(int i=1;i<=k;++i) denom*=s+i;
    for(int i=k;i>=1;--i) {
        const Z weight=denom/(s+i);
        const int h=m-i;
        std::vector<Series> layer(i+1,unit);
        for(int j=0;j<=i;++j) {
            const int rate=h+j;
            if(!rate) continue;
            for(int p=0;p<=order;++p) {
                Q v=h*next[j+1][p];
                if(j) v+=j*layer[j-1][p];
                if(j && p) v+=j*weight*layer[j][p-1];
                layer[j][p]=v/rate;
            }
        }
        next.swap(layer);
    }
    const Series& f=next[1];
    Series log_der(order+1);
    for(int p=1;p<=order;++p) {
        Q v=p*f[p];
        for(int r=1;r<p;++r) v-=log_der[r]*f[p-r];
        log_der[p]=v;
    }
    return log_der;
}

int main(int argc,char**argv) {
    if(argc!=4) return 1;
    int max_k=atoi(argv[1]), extra_m=atoi(argv[2]), order=atoi(argv[3]);
    for(int k=2;k<=max_k;++k) {
        int checked=0;
        for(int m=k;m<=k+extra_m;++m) {
            const int degree=(k-1)*order;
            std::vector<Series> table(order+1,Series(degree+2));
            for(int s=0;s<=degree+1;++s) {
                Series f=values(k,m,s,order);
                for(int p=1;p<=order;++p) table[p][s]=f[p];
            }
            for(int p=1;p<=order;++p) {
                Series diff=table[p];
                int d=(k-1)*p;
                for(int r=0;r<=d+1;++r) {
                    if(r==d+1 && diff[0]!=0) std::abort();
                    if(r<=d) {
                        ++checked;
                        if(diff[0]<=0) {
                            std::cout<<"Nonpositive k="<<k<<" m="<<m<<" p="<<p<<" Newton index="<<r<<" value="<<diff[0]<<std::endl;
                            return 2;
                        }
                    }
                    for(int l=0;l<=d-r;++l) diff[l]=diff[l+1]-diff[l];
                }
            }
        }
        std::cout<<"k="<<k<<" m="<<k<<".."<<k+extra_m<<" p=1.."<<order<<" positive exact Newton coefficients="<<checked<<std::endl;
    }
}

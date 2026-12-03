// Exact integer checks for cumulants at all m,n for the reported (k,p).
// Build: g++ -O2 -std=c++17 scalar_bivariate_newton.cpp -lgmpxx -lgmp
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include "integer_ghost.hpp"

int main(int argc,char**argv) {
    if(argc!=4) return 1;
    int low_k=atoi(argv[1]), max_k=atoi(argv[2]), pmax=atoi(argv[3]);
    for(int k=low_k;k<=max_k;++k) {
        std::vector<Matrix> table(pmax+1);
        for(int p=1;p<=pmax;++p) {
            int n=(k-1)*p+2;
            table[p]=Matrix(n,Row(n));
        }
        int edge=(k-1)*pmax+1;
        for(int x=0;x<=edge;++x) for(int y=0;y<=edge;++y) {
            Z M=1,N=1;
            for(int i=0;i<k;++i) { M*=x+k-i;N*=y+k-i; }
            Row row=cumulants(k,x+k,y+k,pmax,M,N);
            for(int p=1;p<=pmax;++p)
                if(x<(int)table[p].size() && y<(int)table[p].size()) table[p][x][y]=row[p];
        }
        long positive=0,zero=0;
        for(int p=1;p<=pmax;++p) {
            Matrix &v=table[p];
            int n=v.size();
            for(int x=0;x<n;++x) for(int y=0;y<x;++y)
                if(v[x][y]!=v[y][x]) std::abort();
            for(int d=1;d<n;++d) for(int x=n-1;x>=d;--x)
                for(int y=0;y<n;++y) v[x][y]-=v[x-1][y];
            for(int d=1;d<n;++d) for(int y=n-1;y>=d;--y)
                for(int x=0;x<n;++x) v[x][y]-=v[x][y-1];
            for(int x=0;x<n;++x) for(int y=0;y<n;++y) {
                if(x==n-1 || y==n-1) { if(v[x][y]!=0) std::abort(); }
                else if(v[x][y]>0) ++positive;
                else if(v[x][y]==0) ++zero;
                else {
                    std::cout<<"NEGATIVE k="<<k<<" p="<<p<<" x_order="<<x<<" y_order="<<y<<" value="<<v[x][y]<<std::endl;
                    return 2;
                }
            }
            if(v[0][0]<=0) std::abort();
        }
        std::cout<<"k="<<k<<" p=1.."<<pmax<<" strictly positive Newton coefficients="<<positive
                 <<" zero coefficients="<<zero<<" (all integer m,n >= k)"<<std::endl;
    }
}

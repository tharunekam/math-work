#include <algorithm>
#include <cmath>
#include <iostream>

struct Side { int n, r; bool one;
    int low(int i) const { return one ? (i != 0) : std::max(0,i+r-n); }
    int high(int i) const { return one ? (i != 0) : std::min(i,r); }
};

// The top and bottom attainable sums for each class-size pair are monotone in j.
bool misses(Side A,Side B,int m) {
    for(int i=0;i<=A.n;++i) {
        int left=0,right=B.n+1;
        while(left<right) {
            int j=(left+right)/2;
            if (i*j+A.high(i)+B.high(j)+1>=m) right=j;
            else left=j+1;
        }
        if(left<=B.n && i*left+A.low(i)+B.low(left)+1<=m) return false;
    }
    return true;
}

bool solve(int c,int m) {
    for (int a=1;a*a<=c-1;++a) {
        int low=std::max(a,(c-1)/(a+1));
        for (int b=(c-1)/a;b>=low;--b) {
            const int total=c-1-a*b;
            for (int r=std::max(0,total-b);r<=std::min(total,a);++r) {
                int s=total-r;
                for(int qa=0;qa<=(r==1);++qa) for(int qb=0;qb<=(s==1);++qb)
                    if(misses({a,r,bool(qa)},{b,s,bool(qb)},m)) {
                        std::cout<<c<<' '<<m<<' '<<a<<' '<<b<<' '<<r<<' '<<s<<' '<<qa<<' '<<qb<<'\n';
                        return true;
                    }
            }
        }
    }
    return false;
}
int main() { int c,m; while(std::cin>>c>>m) if(!solve(c,m))std::cout<<c<<' '<<m<<'\n'; }

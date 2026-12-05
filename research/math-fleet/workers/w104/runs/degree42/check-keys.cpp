#include "tower.hpp"
#include <cstdio>
int main(){
    for(auto [m,p]:std::vector<std::pair<U,U>>{{3,3},{4,3},{5,5},{6,3},{8,0x1d}}){
        Tower f(m,p);
        for(V x=0;x<V(f.q)*f.q;++x) {
            V y=x,best=x;
            for(U j=0;j<2*m;++j) {best=std::min(best,y);y=f.times(y,y);}
            check(f.key(x)==best,"Frobenius key must be the least field encoding in its orbit");
        }
        std::printf("m=%u: all %llu keys agree with full Frobenius enumeration\n",m,(unsigned long long)f.q*f.q);
    }
}

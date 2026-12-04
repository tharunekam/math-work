#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>

int main() {
    using u64=std::uint64_t;
    bool residues[64]={};
    for(int j=0;j<64;++j) residues[j*j%64]=true;
    int m,M,u,amax;
    while(std::cin>>m>>M>>u>>amax) {
        const u64 coeff=(u==6 ? 3 : 27)*u64(M)*u64(M);
        const u64 top=4*u64(amax)*amax*amax;
        for(u64 b=1;;++b) {
            u64 b3=b*b*b;
            u64 down=coeff*b3*b3;
            if(down>top) break;
            for(u64 a=1;a<=u64(amax);++a) {
                u64 p=4*a*a*a;
                if(p<down) continue;
                u64 q=p-down;
                if(!residues[q%64] || std::gcd(a,b)!=1) continue;
                u64 y=std::sqrt((long double)q);
                while((y+1)*(y+1)<=q) ++y;
                while(y*y>q) --y;
                if(y*y==q) std::cout<<m<<" "<<a<<" "<<b<<" "<<y<<"\n";
            }
        }
    }
}

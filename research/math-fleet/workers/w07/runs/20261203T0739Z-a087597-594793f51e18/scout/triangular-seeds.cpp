#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using U = std::uint64_t;

struct Machine {
    std::array<U,10000> code{}, final{};
    std::array<int,10000> first{}, last{};
    std::array<bool,256> squares{};
    Machine() {
        for(int x=0;x<256;++x) squares[(x*x)%256]=true;
        for(int n=0;n<10000;++n) {
            int a=n%10, b=n/10%10, c=n/100%10, d=n/1000;
            first[n]=a; last[n]=d;
            code[n]=std::abs(a-b)+10*std::abs(b-c)+100*std::abs(c-d);
            final[n]=n<10?0:n<100?code[n]%10:n<1000?code[n]%100:code[n];
        }
    }
    U ghost(U n) const {
        U total=0, scale=1;
        while(n>=10000) {
            auto low = n%10000; n/=10000;
            auto next=n%10;
            total+=scale*(code[low]+1000*std::abs(last[low]-(int)next));
            scale*=10000;
        }
        return total+scale*final[n];
    }
    bool triangular(U x) const {
        U v=8*x+1;
        if(!squares[v%256]) return false;
        U q=std::sqrt((long double)v);
        return q*q==v||(q+1)*(q+1)==v;
    }
};
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    Machine m;
    U start=std::strtoull(argv[1],nullptr,10), end=std::strtoull(argv[2],nullptr,10);
    for(U k=start;k<end;++k) {
        U x=k*(k+1)/2;
        if(m.triangular(m.ghost(x))) std::cout<<x<<"\n";
    }
    return 0;
}

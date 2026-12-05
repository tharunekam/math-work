#include "field-poly.hpp"
#include <array>
int main(){
    int m; Word low;
    while(std::cin>>m>>low){
        if(m>9)continue;
        const unsigned n=2*m, q=1u<<m, size=1u<<n;
        Field f{int(n),low,size-1};
        std::vector<unsigned> counts(size);
        unsigned maximum=0,ymax=0;
        for(unsigned x=0;x<size;++x){
            auto y=f.differential(x,q+11);
            if(++counts[y]>maximum){maximum=counts[y];ymax=y;}
        }
        std::cout<<m<<","<<low<<","<<maximum<<","<<std::hex<<ymax;
        unsigned used=0;
        for(unsigned x=0;x<size&&used<6;++x){
            if(f.differential(x,q+11)==ymax){std::cout<<","<<x;++used;}
        }
        std::cout<<std::dec<<std::endl;
    }
}

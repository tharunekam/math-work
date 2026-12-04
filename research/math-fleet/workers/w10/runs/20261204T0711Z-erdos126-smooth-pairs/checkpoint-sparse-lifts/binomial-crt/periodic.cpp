#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using W=uint32_t;
int main(){
 for(int m=2;m<=21;m++){
    W all=(W(1)<<m)-1,bestR=0;std::vector<int> units;
    for(int h=1;h<=m;h++)if(std::gcd(h,m)==1)units.push_back(h);
    std::vector<double> val(1<<m,-1);double best=99;
    for(W R=1;R<=all;R++){
       W D=0;for(W bits=R;bits;bits&=bits-1){int i=__builtin_ctz(bits);D|=(R<<i|R>>(m-i))&all;}
       if(val[D]<0){double v=0;for(int h:units){int k=1;while(!(D>>(k*h%m)&1))k++;v+=1./k;}val[D]=v/units.size();}
       double ratio=val[D]*m/__builtin_popcount(R);
       if(ratio<best){best=ratio;bestR=R;}
    }
    std::cout<<m<<" "<<best<<" "<<bestR<<'\n';
 }
}

// Exact bounded experiment. The program accepts only three simultaneous positive checks as a hit.
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <string>
#include <vector>

mpz_class power10(int k) {
    mpz_class z;
    mpz_ui_pow_ui(z.get_mpz_t(),10,k);
    return z;
}

mpz_class square_discriminant(const mpz_class &z,const mpz_class &n0,int d) {
    mpz_class n=(n0+d*z)/3;
    mpz_class triangular=n*(n+1)/2;
    auto digits=triangular.get_str();
    std::string output;
    output.reserve(digits.size());
    for (std::size_t i=1;i<digits.size();++i)
        output.push_back('0'+std::abs(digits[i-1]-digits[i]));
    mpz_class difference(output.empty()?"0":output,10);
    return 8*difference+1;
}

int main(int argc,char **argv) {
    if(argc!=4) return 2;
    std::ifstream src(argv[1]);
    std::map<int,std::vector<int>> allowed;
    int tag,num;
    while(src>>tag>>num) allowed[tag].push_back(num);
    int bound=std::atoi(argv[2]),k=std::atoi(argv[3]);
    std::vector<mpz_class> zs={power10(k),power10(k+1),power10(k+3)};
    unsigned long count=0,first=0,second=0,all=0;
    for(int a : {1,2,4}) for(int b : allowed[a]) for(int e : allowed[0]) {
        std::vector<mpz_class> base;
        for(const auto &z:zs) base.push_back(a*z*z*z*z+b*z*z+e);
        int d0=-bound;
        while ((a+b+d0+e)%3) ++d0;
        for(int d=d0;d<=bound;d+=3) {
            if(!d) continue;
            ++count;
            bool hit=true;
            for(int i=0;i<3;++i) {
                mpz_class q=square_discriminant(zs[i],base[i],d);
                if(!mpz_perfect_square_p(q.get_mpz_t())) {hit=false; break;}
                if(i==0) ++first;
                if(i==1) ++second;
            }
            if(hit) {
                ++all;
                std::cout<<"candidate "<<a<<" "<<b<<" "<<d<<" "<<e<<"\n";
            }
        }
    }
    std::cout<<"checked "<<count<<" first "<<first<<" second "<<second<<" all "<<all<<"\n";
}

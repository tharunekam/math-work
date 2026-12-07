#include <cstdint>
#include <cstdlib>
#include <iostream>

int main(int argc,char** argv) {
    const int depth=argc==2 ? std::atoi(argv[1]) : 6;
    if (depth<1 || depth>7) return 1;
    std::uint64_t M=1;
    for (int j=1;j<=depth;++j) {
        M*=16;
        for (std::uint64_t a=1;a<M;a+=2) {
            for (std::uint64_t b=1, D=M-a; ;b+=2) {
                std::uint64_t N=b*b+16*a*a;
                if (N%D==0) {
                    std::uint64_t t=N/D;
                    if (t>=25 && t%24==1) {
                        std::cout<<j<<' '<<a<<' '<<b<<' '<<t<<'\n';
                    }
                }
                if (D<=2*a) break;
                D-=2*a;
            }
        }
    }
}

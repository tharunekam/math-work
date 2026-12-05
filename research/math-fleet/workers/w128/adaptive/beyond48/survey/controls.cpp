#define main fast_suffix_main
#include "fast_suffix.cpp"
#undef main
int main() {
    init();U left,domain;int need;
    while(std::cin>>left>>domain>>need) {
        U available=domain;
        for(int a=0;a<45;++a)for(int d=1;a+2*d<45&&a+3*d<90;++d){
            if(a+3*d<45)continue;
            if(((left>>a)&(left>>(a+d))&(left>>(a+2*d))&1)!=0)
                available &= ~(U{1}<<(a+3*d-45));
        }
        std::cout<<int(explore(W{left},available,need))<<'\n';
    }
}

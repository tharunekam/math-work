#define main lifting_driver
#include "modular.cpp"
#undef main
#include <random>
int main(){
    std::mt19937 rng(963);
    for(int m:{32,64,128,256,512,1024,2048,4096}){
        mod=m;int yes=0,no=0;
        for(int i=0;i<10;i++){
            Base b{};
            for(int&x:b)x=2*(rng()%(m/2))+1;
            b=canonical(b);
            Filter old(b);WeightedFilter compressed(b);
            bool a=old.possible();bool c=compressed.possible();
            if(a!=c){std::cerr<<"mismatch\n";return 2;}
            a?++yes:++no;
        }
        std::cout<<"cross-check m="<<m<<" yes="<<yes<<" no="<<no<<std::endl;
    }
    return 0;
}

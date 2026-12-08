#include "elliptic_modular_fibre.hpp"
int main(int argc,char**argv){
    if(argc<2||argc>3)return 2;bool coset=argc==3&&std::string(argv[2])=="--coset";if(argc==3&&!coset)return 2;int B=std::stoi(argv[1]);if(B<1||B>5000)return 3;
    int group,number;
    while(std::cin>>group>>number){
        std::vector<Fibre> fs;fs.reserve(number);int words=(2*B+64)/64;
        for(int j=0;j<number;++j){
            int p,m,a,b;std::array<Point,3> src;
            if(!(std::cin>>p>>m>>a>>b)||p<5||p>2000||m==0||m==1)return 4;
            for(auto& z:src)std::cin>>z.x>>z.y;Point shift={-1,0};if(coset)std::cin>>shift.x>>shift.y;fs.emplace_back(p,1,m,a,b,src,B,shift);
        }
        std::array<std::vector<Word>,2> scratch;
        for(auto& row:scratch)row.resize(words);
        Word emitted=0;
        for(int a=coset?-B:0;a<=B;++a)for(int b=coset||a? -B:0;b<=B;++b){
            for(auto& row:scratch)std::fill(row.begin(),row.end(),~Word(0));
            for(const auto& f:fs){
                int i=f.id(f.add(f.pts[f.multiples[0][B+a]],f.pts[f.multiples[1][B+b]]));
                Word any=0;
                for(int branch=0;branch<2;++branch){
                    const Word* allowed=f.masks[branch].data()+i*words;
                    for(int w=0;w<words;++w)any|=(scratch[branch][w]&=allowed[w]);
                }
                if(!any)break;
            }
            for(int branch=0;branch<2;++branch)for(int w=0;w<words;++w){
                Word bits=scratch[branch][w];
                while(bits){
                    int c=64*w+__builtin_ctzll(bits)-B;bits&=bits-1;
                    if(c>B||(!coset&&!a&&!b&&c<=0))continue;
                    ++emitted;std::cout<<"pass "<<group<<" "<<a<<" "<<b<<" "<<c<<" "<<branch<<"\n";
                }
            }
        }
        std::cout<<"group "<<group<<" "<<number<<" "<<B<<" "<<emitted<<std::endl;
    }
}

// Box search on four groups of marks, enclosing the full box up to simultaneous sign.
#include "elliptic_modular_fibre.hpp"
#include <cstdlib>
struct Component{
    Fibre f;
    Point fourth;
    std::vector<int> adjusted;
    Component(Fibre curve,Point add):f(std::move(curve)),fourth(add),adjusted(f.multiples[0]){}
    void advance(){for(int& v:adjusted)v=f.id(f.add(f.pts[v],fourth));}
};
int main(int argc,char**argv){
    if(argc<4||argc>5)return 2;const bool shifted=argc==5&&std::string(argv[4])=="--coset";if(argc==5&&!shifted)return 2;
    const int bound=std::stoi(argv[1]),depth=std::stoi(argv[2]),exclude=std::stoi(argv[3]);
    if(bound<1||bound>5000||depth<1||depth>5000||exclude<0||exclude>std::min(depth,bound))return 3;
    const int words=(2*bound+64)/64;
    int group,number;
    while(std::cin>>group>>number){
        std::vector<Component> fs;fs.reserve(number);
        for(int j=0;j<number;++j){
            int p,l,r,a,b;std::array<Point,3> src;Point fourth;
            if(!(std::cin>>p>>l>>r>>a>>b)||p<5||p>2000||!l||!r||l==r)return 4;
            for(auto& z:src)std::cin>>z.x>>z.y;
            std::cin>>fourth.x>>fourth.y;
            Point drift={-1,0};if(shifted)std::cin>>drift.x>>drift.y;
            fs.emplace_back(Fibre(p,l,r,a,b,src,bound,drift),fourth);
            if(shifted){
                auto& c=fs.back();Point minus={fourth.x,c.f.mod(-fourth.y)},start={-1,0};
                for(int k=0;k<depth;++k)start=c.f.add(start,minus);
                for(int& v:c.adjusted)v=c.f.id(c.f.add(c.f.pts[v],start));
            }
        }
        std::array<std::vector<Word>,2> scratch;for(auto& x:scratch)x.resize(words);
        Word emitted=0;
        for(int e=shifted?-depth:0;e<=depth;++e){
            if(e!=(shifted?-depth:0))for(auto& curve:fs)curve.advance();
            for(int a=shifted||e?-bound:0;a<=bound;++a)for(int b=shifted||e||a?-bound:0;b<=bound;++b){
                for(auto& x:scratch)std::fill(x.begin(),x.end(),~Word(0));
                for(const auto& c:fs){
                    const auto& f=c.f;const int i=f.id(f.add(f.pts[c.adjusted[bound+a]],f.pts[f.multiples[1][bound+b]]));
                    Word any=0;
                    for(int side=0;side<2;++side){
                        auto row=f.masks[side].data()+i*words;
                        for(int w=0;w<words;++w)any|=(scratch[side][w]&=row[w]);
                    }
                    if(!any)break;
                }
                for(int side=0;side<2;++side)for(int w=0;w<words;++w){
                    Word bits=scratch[side][w];while(bits){
                        int c=64*w+__builtin_ctzll(bits)-bound;bits&=bits-1;
                        if(c>bound||(!shifted&&!e&&!a&&!b&&c<=0))continue;
                        if(exclude&&std::abs(e)<=exclude&&std::max({std::abs(a),std::abs(b),std::abs(c)})<=exclude)continue;
                        ++emitted;std::cout<<"p "<<group<<" "<<a<<" "<<b<<" "<<c<<" "<<e<<" "<<side<<"\n";
                    }
                }
            }
        }
        std::cout<<"g "<<group<<" "<<emitted<<std::endl;
    }
}

// Replay the frozen source tree while explicitly exposing each optional boundary or guard assumption.
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
struct Frame { std::bitset<279> blue; };
class Replay {
    const std::vector<uint16_t>& words;
    std::vector<std::vector<int>> edges;
    std::array<int,279> reds{};
    std::bitset<279> seen;
    std::size_t cursor=0,leaf=0,multi=0,unit=0;
    int depth=0,maxdepth=0;
    bool banTail;
    static void mark(std::bitset<279>& bits,int x){if(x>=0&&x<279)bits.set(x);}
    void red(int x,Frame& f){
        if(f.blue[x]||seen[x])throw std::runtime_error("incompatible red extension");
        for(int j=0;j<depth;j++){
            int y=reds[j];mark(f.blue,2*x-y);mark(f.blue,2*y-x);
            if((x+y)%2==0)mark(f.blue,(x+y)/2);
        }
        reds[depth++]=x;seen.set(x);
    }
    void undo(){seen.reset(reds[--depth]);}
    void visit(Frame f){
        if(cursor>=words.size())throw std::runtime_error("exhausted input at open node");
        auto word=words[cursor++];if(!word||word>edges.size())throw std::runtime_error("impossible edge ordinal");
        if(banTail&&word==2279)throw std::runtime_error("15-cell tail required");
        const auto& row=edges[word-1];
        for(int x:row)if(seen[x])throw std::runtime_error("listed positive AP already has a red witness");
        int children=0;
        for(int x:row){
            if(f.blue[x])continue;
            Frame next=f;red(x,next);maxdepth=std::max(maxdepth,depth);visit(next);undo();f.blue.set(x);children++;
        }
        if(!children)leaf++;else if(children==1)unit++;else multi++;
    }
public:
    explicit Replay(const std::vector<uint16_t>& w):words(w),banTail(true){
        for(int d=1;d<=17;d++)for(int a=0;a+16*d<278;a++){
            std::vector<int> e;for(int j=0;j<17;j++)e.push_back(a+j*d);edges.push_back(e);
        }
        std::vector<int> last;for(int j=261;j<276;j++)last.push_back(j);edges.push_back(last);
        if(edges.size()!=2279)throw std::runtime_error("wrong original positive geometry");
    }
    bool run(const std::string& name,int v,bool a,bool b,const std::vector<int>& g) {
        Frame f;if(a)f.blue.set(276);if(b)f.blue.set(277);
        try{
            if(v)red(278,f);
            for(int x:g)if(x<0)f.blue.set(-x-1);
            for(int x:g)if(x>0)red(x-1,f);
            visit(f);
            if(cursor!=words.size())throw std::runtime_error("unused trailing proof words");
            std::cout<<name<<" OK "<<cursor<<' '<<leaf<<' '<<unit<<' '<<multi<<' '<<maxdepth<<"\n";return true;
        }catch(const std::exception& e){
            std::cout<<name<<" OPEN "<<cursor<<' '<<e.what()<<"\n";return false;
        }
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 1;std::ifstream f(argv[1],std::ios::binary|std::ios::ate);
    auto s=f.tellg();if(s<1||s%2)return 1;f.seekg(0);std::vector<uint16_t>w(static_cast<std::size_t>(s)/2);f.read(reinterpret_cast<char*>(w.data()),s);
    if(!f)return 1;std::vector<int>g{202,219,238,245,-196,-187};
    Replay(w).run("no-virtual-278",0,true,true,g);Replay(w).run("no-blue-276",1,false,true,g);Replay(w).run("no-blue-277",1,true,false,g);
    Replay(w).run("no-blue187",1,true,true,{202,219,238,245,-196});Replay(w).run("no-blue196",1,true,true,{202,219,238,245,-187});
    Replay(w).run("four-only-with-original-boundary",1,true,true,{202,219,238,245});
    return Replay(w).run("original-boundaries-no-15-tail",1,true,true,g)?0:2;
}

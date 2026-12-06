#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

struct Location { std::streamoff offset=-1; bool second=false; };
struct Parsed { int id=0; bool deletion=false; std::vector<int> clause,hints; };
static Parsed parse(const std::string &line) {
    std::istringstream s(line);
    Parsed p;std::string token;
    if(!(s>>p.id>>token))throw std::runtime_error("truncated LRAT");
    if(token=="d"){p.deletion=true;return p;}
    int x=std::stoi(token);
    while(x){p.clause.push_back(x);if(!(s>>x))throw std::runtime_error("missing clause delimiter");}
    while(s>>x && x){if(x<0)throw std::runtime_error("negative hint");p.hints.push_back(x);}
    if(p.hints.empty())throw std::runtime_error("no hints");
    return p;
}
int main(int argc,char **argv) {
    if(argc!=6)throw std::runtime_error("use input-row-count stage1.lrat selected.ids stage2.lrat combined.lrat");
    const int n=std::atoi(argv[1]);
    std::ifstream first(argv[2]),selected(argv[3]),second(argv[4]);
    std::ofstream dest(argv[5]);
    std::vector<int> warm;
    int i;while(selected>>i)warm.push_back(i);
    std::vector<Location> locations(n+1);
    int oldmax=n,final=0,originalAdds=0,resumedAdds=0;
    auto map2=[&](int x) {
        if(x<=n)return x;
        if(x<=n+int(warm.size()))return warm.at(x-n-1);
        return oldmax + x-n-int(warm.size());
    };
    auto scan=[&](std::ifstream& file,bool later) {
        file.clear();file.seekg(0);std::string row;
        for(;;){
            std::streamoff pos=file.tellg();if(!std::getline(file,row))break;
            auto p=parse(row);if(p.deletion)continue;
            int k=later?map2(p.id):p.id;
            if(k<=n)throw std::runtime_error("non-fresh line");
            if(k>=int(locations.size()))locations.resize(k+1);
            if(locations[k].offset>=0)throw std::runtime_error("duplicate proof ID");
            locations[k]={pos,later};
            if(!later){oldmax=std::max(k,oldmax);++originalAdds;}else{++resumedAdds;}
            if(p.clause.empty())final=k;
        }
    };
    scan(first,false);
    for(int h:warm)if(h<=n||h>oldmax||locations[h].offset<0)throw std::runtime_error("checkpoint assumption is not a prior lemma");
    scan(second,true);
    if(!final)throw std::runtime_error("no complete empty proof");
    auto read=[&](int j) {
        auto l=locations.at(j);if(l.offset<0)throw std::runtime_error("missing earlier proof reference");
        auto &file=l.second?second:first;file.clear();file.seekg(l.offset);
        std::string row;if(!std::getline(file,row))throw std::runtime_error("invalid file location");auto p=parse(row);
        if(l.second){p.id=map2(p.id);for(int &h:p.hints)h=map2(h);}
        if(p.id!=j)throw std::runtime_error("wrong record offset");
        return p;
    };
    std::vector<bool> needed(locations.size());needed[final]=true;
    for(int j=final;j>n;--j)if(needed[j]){
        auto p=read(j);
        for(int h:p.hints){if(h<1||h>=j)throw std::runtime_error("invalid parent");needed[h]=true;}
    }
    std::vector<int> remap(locations.size());for(int j=1;j<=n;++j)remap[j]=j;
    int next=n;uint64_t seen=0;
    for(int j=n+1;j<=final;++j)if(needed[j]){
        auto p=read(j);remap[j]=++next;dest<<next<<' ';
        for(int x:p.clause)dest<<x<<' ';
        dest<<"0 ";
        for(int h:p.hints){if(!remap[h])throw std::runtime_error("unmapped hint");dest<<remap[h]<<' ';++seen;}
        dest<<"0\n";
    }
    std::cout<<"original_additions "<<originalAdds<<" resumed_additions "<<resumedAdds
             <<" warm_rows "<<warm.size()<<" combined_slice "<<next-n<<" sliced_hints "<<seen<<" final "<<next<<"\n";
}

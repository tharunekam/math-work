#define main fast_suffix_main
#include "fast_suffix.cpp"
#undef main

int main(int argc, char **argv) {
    if(argc!=2)return 2;
    const std::string dir=argv[1];
    init();
    std::ofstream ranks(dir+"/rank15.bin",std::ios::binary);
    ranks.write(reinterpret_cast<const char*>(rank15.data()),rank15.size());
    std::ofstream witnesses(dir+"/rank15-witness.bin",std::ios::binary);
    for(unsigned m=0;m<(1u<<15);++m){
        unsigned tag=0;
        for(unsigned d=1;d<=4&&!tag;++d){
            const auto a=m&(m>>d)&(m>>(2*d))&(m>>(3*d));
            if(a)tag=1+std::countr_zero(a)+15*(d-1);
        }
        witnesses.put(static_cast<char>(tag));
    }
    std::ofstream geometry(dir+"/rank15-partitions.json");
    geometry<<"[\n";int part=0;
    for(const auto& pieces:partitions){
        if(part++)geometry<<",\n";
        geometry<<"  [";
        for(size_t j=0;j<pieces.size();++j){if(j)geometry<<',';geometry<<pieces[j];}
        geometry<<"]";
    }
    geometry<<"\n]\n";
}

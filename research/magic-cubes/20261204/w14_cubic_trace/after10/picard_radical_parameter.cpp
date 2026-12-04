#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
struct Local {
    int p;
    std::vector<int> inv;
    std::vector<uint64_t> masks;
};
int main(int argc,char**argv) {
    if(argc!=2)return 2;
    int cap=std::stoi(argv[1]);
    std::ifstream f("picard_param_masks.bin",std::ios::binary);
    auto integer=[&](){uint32_t x;f.read((char*)&x,4);return (int)x;};
    int n=integer(), blocks=integer(), curves=integer();
    std::vector<Local> info;
    for(int i=0;i<n;i++) {
        int p=integer(); Local z{p,std::vector<int>(p),std::vector<uint64_t>((p+1)*blocks)};
        z.inv[1]=1;
        for(int j=2;j<p;j++)z.inv[j]=(p-(p/j)*z.inv[p%j]%p)%p;
        f.read((char*)z.masks.data(),8*z.masks.size());info.push_back(std::move(z));
    }
    if(!f)return 3;
    std::ofstream out("picard_param_survivors.tsv");
    uint64_t total=0,hits=0;
    std::vector<int> is(n);std::vector<uint64_t> mask(blocks);
    for(int b=1;b<=cap;b++) {
        for(int j=0;j<n;j++)is[j]=info[j].inv[b%info[j].p];
        for(int a=1;a<=cap;a++) {
            if(std::gcd(a,b)!=1)continue;
            ++total; std::fill(mask.begin(),mask.end(),UINT64_MAX);
            bool ok=true;
            for(int j=0;j<n;j++) {
                const Local& v=info[j];
                const int z=is[j] ? a*is[j]%v.p : v.p;
                const uint64_t* row=v.masks.data()+z*blocks;
                uint64_t any=0;
                for(int l=0;l<blocks;l++){mask[l]&=row[l];any|=mask[l];}
                if(!any){ok=false;break;}
            }
            if(!ok)continue;
            for(int j=0;j<blocks;j++)for(uint64_t v=mask[j];v;v&=v-1) {
                int idx=64*j+std::countr_zero(v);
                if(idx<curves){out<<a<<'\t'<<b<<'\t'<<idx<<'\n';++hits;}
            }
        }
    }
    std::cout<<"height "<<cap<<" rational parameters "<<total<<" distinct projective forms "<<curves<<" local exceptions "<<hits<<"\n";
}

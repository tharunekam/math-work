// Generate original input-pair witnesses in GF(2^26); the verifier below uses no logarithms.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint32_t;
using Long = std::uint64_t;

struct Field {
    unsigned n;
    Word size, mask, modulus;
    std::vector<Word> exponent, logarithm;

    Field(unsigned degree, Word polynomial) : n(degree), size(Word(1) << n),
      mask(size-1), modulus(polynomial), exponent(mask), logarithm(size) {
        Word x=1;
        for(Word i=0;i<mask;++i) {
            if(i && x==1) throw std::runtime_error("X is not primitive for this modulus");
            exponent[i]=x;
            logarithm[x]=i;
            x<<=1;
            if(x&size) x^=modulus;
        }
        if(x!=1) throw std::runtime_error("bad field cycle");
    }
    Word reduceIndex(Long p) const {
        Word t=Word(p&mask)+Word(p>>n);
        return t>=mask?t-mask:t;
    }
    Word difference(Word x, Word d) const {
        if(x==0) return 1;
        return exponent[reduceIndex(Long(logarithm[x])*d)]
             ^ exponent[reduceIndex(Long(logarithm[x+1])*d)];
    }
    Word multiply(Word a, Word b) const {
        Word s=0;
        while(b) {
            if(b&1) s^=a;
            b>>=1; a<<=1; if(a&size) a^=modulus;
        }
        return s;
    }
    Word directPower(Word a,Word d) const {
        Word s=1;
        while(d) { if(d&1) s=multiply(s,a); d>>=1; if(d) a=multiply(a,a); }
        return s;
    }
    Word directDifference(Word x,Word d) const {return directPower(x,d)^directPower(x+1,d);}
};

int main(int argc,char** argv){
    if(argc!=7) throw std::runtime_error("usage: finder degree modulus keys.txt shard shards result.csv");
    const unsigned n=std::stoul(argv[1]);
    const Word modulus=std::stoul(argv[2],nullptr,0);
    const unsigned shard=std::stoul(argv[4]),shards=std::stoul(argv[5]);
    if(n<2||n>28||shards==0||shard>=shards) throw std::runtime_error("invalid dimensions");
    std::ifstream keysFile(argv[3]);
    std::vector<Word> keys;
    for(Word key;keysFile>>key;)keys.push_back(key);
    if(!keysFile.eof()||keys.empty()||!std::is_sorted(keys.begin(),keys.end())||
       std::adjacent_find(keys.begin(),keys.end())!=keys.end()) throw std::runtime_error("bad key file");
    std::ofstream out(argv[6]);
    if(!out)throw std::runtime_error("cannot create witness output");
    out<<"exponent,target,x0,x1,x2,pairs_examined\n";
    Field f(n,modulus);
    std::vector<std::uint16_t> counts(f.size);
    unsigned local=0,found=0,misses=0;Long evaluations=0;
    for(std::size_t keyIndex=shard;keyIndex<keys.size();keyIndex+=shards){
        const Word d=keys[keyIndex];
        if(!d||d>=f.mask)throw std::runtime_error("out-of-range key");
        if(local%30000==0) std::fill(counts.begin(),counts.end(),0);
        const auto marker=std::uint16_t(2*(local%30000)+1);
        ++local;
        Word x=0,y=0;
        for(;x<f.size;x+=2){
            y=f.difference(x,d);
            auto &v=counts[y];
            if(v==marker+1)break;
            v=v==marker?std::uint16_t(marker+1):marker;
        }
        evaluations+=x/2+1;
        if(x==f.size){
            ++misses;
            out<<d<<",-1,-1,-1,-1,"<<f.size/2<<'\n';
            std::cout<<"NO SIX-INPUT WITNESS key="<<d<<" after full field scan\n";
        }else{
            std::array<Word,3> xs{};unsigned j=0;
            for(Word a=0;a<=x&&j<3;a+=2) if(f.difference(a,d)==y) xs[j++]=a;
            if(j!=3||xs[0]>=xs[1]||xs[1]>=xs[2]||xs[2]!=x)
                throw std::runtime_error("incorrect recovered input words");
            for(Word a:xs)if(f.directDifference(a,d)!=y)throw std::runtime_error("independent packed check");
            ++found;
            out<<d<<','<<y<<','<<xs[0]<<','<<xs[1]<<','<<xs[2]<<','<<x/2+1<<'\n';
        }
        if(local%100==0){out.flush();std::cout<<"shard "<<shard<<" rows "<<local<<" witnesses "<<found
            <<" exceptions "<<misses<<" primary evaluations "<<evaluations<<std::endl;}
    }
    out.close();
    std::cout<<"completed shard "<<shard<<" rows "<<local<<" physical witnesses "<<found<<" exceptions "<<misses<<std::endl;
    return misses?2:0;
}

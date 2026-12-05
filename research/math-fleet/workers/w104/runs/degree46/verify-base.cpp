// Check a complete degree-23 census, independently of the search and its Python replay.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using U=std::uint32_t;
using V=std::uint64_t;
void require(bool x,const char* msg){if(!x)throw std::runtime_error(msg);}
int main(int argc,char**argv){
    require(argc==2,"expected CSV path");
    const U q=1U<<23,mod=q-1,poly=q|0x21;
    std::vector<U> exponent(mod),log(q,q);
    U value=1;
    for(U i=0;i<mod;++i){
        require(value && log[value]==q,"primitive cycle repeats");
        exponent[i]=value;log[value]=i;value<<=1;
        if(value&q)value^=poly;
    }
    require(value==1,"primitive cycle does not close");
    std::vector<unsigned char> covered(q,0),counts(q);
    std::vector<U> lut(q);
    std::ifstream input(argv[1]);std::string line;std::getline(input,line);
    require(line.rfind("d,orbit_size,uniformity_or_lower_bound,output,x0,x1,x2",0)==0,"header");
    U positive=0,negative=0,units=0,previous=0;
    while(std::getline(input,line)){
        std::vector<U> row;std::size_t i=0;
        while(i<line.size()){
            std::size_t j=line.find(',',i);if(j==std::string::npos)j=line.size();
            if(j>i)row.push_back(std::stoul(line.substr(i,j-i)));
            i=j+1;
        }
        require(row.size()>=3,"bad row");
        U d=row[0],orbit=row[1],bound=row[2];
        require(d>previous&&d<mod&&std::gcd(d,mod)==1,"invalid representative");previous=d;
        U len=0,t=d;
        do{
            require(t>=d && !covered[t],"overlap or nonminimum");
            covered[t]=1;++units;++len;t=(2*t)%mod;
        }while(t!=d);
        require(len==orbit,"orbit size");
        auto power=[&](U x){return x?exponent[V(log[x])*d%mod]:0u;};
        if(bound==6){
            require(row.size()==7,"negative row fields");
            std::array<U,6>w{row[4],row[4]^1,row[5],row[5]^1,row[6],row[6]^1};
            std::sort(w.begin(),w.end());
            require(w.back()<q&&std::adjacent_find(w.begin(),w.end())==w.end(),"invalid fibre inputs");
            for(U x:w)require((power(x)^power(x^1))==row[3],"incorrect fibre");
            ++negative;
        }else{
            require(bound==2||bound==4,"unknown verdict");
            for(U x=0;x<q;++x)lut[x]=power(x);
            std::fill(counts.begin(),counts.end(),0);
            U largest=0;
            for(U x=0;x<q;x+=2){
                U y=lut[x]^lut[x^1];
                U mult=(counts[y]+=2);
                require(mult<=bound,"false retained bound");
                largest=std::max(largest,mult);
            }
            require(largest==bound,"wrong retained maximum");++positive;
        }
    }
    for(U v=1;v<mod;++v)require(bool(covered[v])==(std::gcd(v,mod)==1),"coverage error");
    std::cout<<"covered_units="<<units<<" representatives="<<positive+negative
             <<" exact_survivors="<<positive<<" six_point_exclusions="<<negative<<'\n';
}

// Deterministic language of distinct output words in a prescribed 5-adic fiber.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using I=std::int64_t;
static int rem(int x,int m){int r=x%m;return r<0?r+m:r;}
static int legal(int S,int e){
    int normal=0;
    for(int j=0;j<5;++j) if(S&(1<<j)) {
        int x=2*j;
        for(int y=0;y<10;++y) if(std::abs(y-x)==e){int z=y%2?9-y:y;normal|=1<<(z/2);}
    }
    return normal;
}
static void check(int M,int rounds,I C,I num,I den){
    std::array<std::array<int,10>,32> transitions{};
    for(int S=1;S<32;++S)for(int e=0;e<10;++e)transitions[S][e]=legal(S,e);
    const int h=(M+1)/2;
    auto tr=[&](const std::vector<I>& v){std::vector<I> w(32*M);
        for(int S=1;S<32;++S)for(int c=0;c<M;++c){I low=std::numeric_limits<I>::max();
            for(int j=0;j<5;++j){int ext=c+M*j;I count=0;
                for(int e=c%5;e<10;e+=5){int out=transitions[S][e];if(!out)continue;
                    int cp=rem((ext-e)/5*h,M);if(rem(e+10*cp-ext,5*M))throw std::runtime_error("bad congruence");count+=v[out*M+cp];}
                low=std::min(low,count);}
            w[S*M+c]=low;}
        return w;};
    std::vector<I> v(32*M,1);std::fill(v.begin(),v.begin()+M,0);for(int i=0;i<rounds;++i)v=tr(v);for(I& z:v)z=std::max<I>(0,z-C);const auto w=tr(v);
    int pos=0,ix=-1;for(int i=M;i<32*M;++i){if(den*w[i]<num*v[i])throw std::runtime_error("false lower bound");if(!v[i])continue;++pos;if(ix<0||w[i]*v[ix]<w[ix]*v[i])ix=i;}
    auto min0=*std::min_element(v.begin()+M,v.begin()+2*M);auto mx=*std::max_element(v.begin(),v.end());auto g=std::gcd(w[ix],v[ix]);
    if(min0<=0)throw std::runtime_error("zero single-digit initial state");
    int seed=0;while(rem(32*seed+1,M))++seed;
    std::cout<<"{\"lookahead\":"<<M<<",\"rounds\":"<<rounds<<",\"clip\":"<<C<<",\"states\":"<<31*M<<",\"checked_lifts\":"<<155*M<<",\"positive\":"<<pos<<",\"ratio\":["<<num<<","<<den<<"],\"worst\":["<<w[ix]/g<<","<<v[ix]/g<<"],\"worst_support_mask\":"<<ix/M<<",\"worst_residue\":"<<ix%M<<",\"min_start_weight\":"<<min0<<",\"specific_seed_residue\":"<<seed<<",\"specific_seed_weight\":"<<v[M+seed]<<",\"max_weight\":"<<mx<<"}";
}
int main(){std::cout<<"[\n";check(25,12,2,13,10);std::cout<<",\n";check(125,20,10,8,5);std::cout<<",\n";check(625,20,15,5,3);std::cout<<",\n";check(3125,23,100,17,10);std::cout<<"\n]\n";}

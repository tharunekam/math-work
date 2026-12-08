// Search only cosets proved disjoint from the entire four-generator subgroup.
#include "mw_finite.hpp"
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <string>

using Q=mpq_class;
struct RationalPoint { Q x,y; };
struct Index { unsigned generator,code; };

int residue(const Q& v,int p,const std::vector<int>& inverse) {
    const int d=mpz_fdiv_ui(v.get_den_mpz_t(),p);
    if(!d)return -1;
    return mpz_fdiv_ui(v.get_num_mpz_t(),p)*inverse[d]%p;
}
Point point(const RationalPoint& t,int p,const std::vector<int>& inverse) {
    int x=residue(t.x,p,inverse);if(x<0)return infinity;
    int y=residue(t.y,p,inverse);if(y<0)throw std::runtime_error("Bad good-prime reduction");
    return {x,y};
}

std::vector<Point> pairSums(const Curve& c,Point a,Point b,int n) {
    auto span=[&](Point pt) {
        std::vector<Point> z(2*n+1,infinity);
        for(int k=1;k<=n;++k){z[n+k]=c.add(z[n+k-1],pt);z[n-k]=c.neg(z[n+k]);}
        return z;
    };
    auto first=span(a),second=span(b);
    std::vector<Point> result;result.reserve(first.size()*second.size());
    for(auto x:first)for(auto y:second)result.push_back(c.add(x,y));
    return result;
}

int main(int argc,char** argv) {
    if(argc!=3 && argc!=4)return 2;
    const int bound=std::stoi(argv[2]);
    const int inner=argc==4 ? std::stoi(argv[3]) : -1;
    if(bound<1||bound>15||inner>=bound||inner< -1)return 3;
    std::ifstream witness(argv[1]);std::map<int,std::vector<int>> certified;
    std::string line;
    while(std::getline(witness,line)) {
        if(line.rfind("outside ",0)!=0)continue;
        int id,k;
        if(sscanf(line.c_str(),"outside %d%d",&id,&k)!=2)return 4;
        certified[id].push_back(k);
    }
    int id,n;Q gap,third,left,right;
    while(std::cin>>id>>gap>>third>>left>>right>>n) {
        gap.canonicalize();third.canonicalize();left.canonicalize();right.canonicalize();
        std::vector<RationalPoint> data(n);
        for(auto& v:data){if(!(std::cin>>v.x>>v.y))return 5;v.x.canonicalize();v.y.canonicalize();}
        auto& extra=certified[id]; if(extra.empty()) continue;
        std::vector<Index> candidates;
        std::vector<std::pair<int,U64>> counts;
        const unsigned width=(2*bound+1)*(2*bound+1);
        const unsigned innerWidth=inner<0 ? 0 : (2*inner+1)*(2*inner+1);
        const U64 total=U64(extra.size())*(U64(width)*width-U64(innerWidth)*innerWidth);
        std::vector<bool> innerPair(width);
        for(unsigned i=0;i<width;++i) {
            const int a=int(i/(2*bound+1))-bound, b=int(i%(2*bound+1))-bound;
            innerPair[i]=std::abs(a)<=inner && std::abs(b)<=inner;
        }
        for(int p=401;counts.size()<24 && (counts.empty()||!candidates.empty());++p) {
            if(!prime(p))continue;
            std::vector<int> inverse(p,0);inverse[1]=1;
            for(int k=2;k<p;++k)inverse[k]=p-p/k*inverse[p%k]%p;
            int d=residue(gap,p,inverse),h=residue(third,p,inverse),a=residue(left,p,inverse),b=residue(right,p,inverse);
            if(d<=0||h<=0||d==h||a<0||b<0)continue;
            Curve curve(p);curve.set(d,h);
            std::vector<bool> square(p),allowed(p);
            for(int k=0;k<p;++k)square[k*k%p]=true;
            for(int x=0;x<p;++x)allowed[x]=square[x]&&square[(x+d)%p]&&square[(x+h)%p]&&square[(x+a)%p]&&square[(x+b)%p];
            auto L=pairSums(curve,point(data[0],p,inverse),point(data[1],p,inverse),bound);
            auto R=pairSums(curve,point(data[2],p,inverse),point(data[3],p,inverse),bound);
            std::vector<std::vector<Point>> shifted;shifted.reserve(extra.size());
            for(int k:extra) {
                auto T=point(data[k],p,inverse);std::vector<Point> row;row.reserve(width);
                for(auto w:L)row.push_back(curve.add(T,w));shifted.push_back(std::move(row));
            }
            auto pass=[&](unsigned row,unsigned i,unsigned j){
                auto z=curve.add(shifted[row][i],R[j]);return z.x<0||allowed[z.x];
            };
            if(counts.empty()) {
                for(unsigned row=0;row<extra.size();++row)for(unsigned i=0;i<width;++i)
                    for(unsigned j=0;j<width;++j)if(!(innerPair[i] && innerPair[j]) && pass(row,i,j))candidates.push_back({row,i*width+j});
            } else {
                candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[&](Index at){
                    return !pass(at.generator,at.code/width,at.code%width);
                }),candidates.end());
            }
            counts.push_back({p,candidates.size()});
        }
        for(auto v:candidates)std::cout<<"candidate "<<id<<' '<<extra[v.generator]<<' '<<v.code<<'\n';
        std::cout<<"chart "<<id<<' '<<extra.size()<<' '<<total;
        for(auto [p,c]:counts)std::cout<<' '<<p<<' '<<c;std::cout<<'\n';
    }
}

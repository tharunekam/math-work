// A finite-field image outside the four known images proves nonmembership over Q.
#include "mw_finite.hpp"
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <string>

using Q=mpq_class;
struct RationalPoint { Q x,y; };

int reduce(const Q& value,int p) {
    const int d=mpz_fdiv_ui(value.get_den_mpz_t(),p);
    if(!d) return -1;
    int exponent=p-2,base=d,inverse=1;
    for(;exponent;exponent/=2,base=base*base%p) if(exponent%2)inverse=inverse*base%p;
    return int(mpz_fdiv_ui(value.get_num_mpz_t(),p))*inverse%p;
}

Point reduce(const RationalPoint& pt,int p) {
    int x=reduce(pt.x,p);
    if(x<0)return infinity;
    int y=reduce(pt.y,p);
    if(y<0)throw std::runtime_error("Finite x has nonintegral y at a good prime");
    return {x,y};
}

int index(Point a,int p) {return a.x<0 ? 2*p : 2*a.x+(a.y>p/2);}

std::vector<bool> knownSubgroup(const Curve& curve,const std::vector<Point>& pts,int p,int& size) {
    std::vector<Point> group{infinity};
    std::vector<bool> seen(2*p+1);
    seen[index(infinity,p)]=true;
    for(int j=0;j<4;++j) {
        auto step=pts[j];
        if(seen[index(step,p)])continue;
        // Expand by cosets of the subgroup generated in the earlier steps.
        const auto previous=group.size();
        auto shift=step;
        while(!seen[index(shift,p)]) {
            for(std::size_t k=0;k<previous;++k) {
                auto w=curve.add(shift,group[k]);
                if(seen[index(w,p)])throw std::runtime_error("Repeated coset");
                seen[index(w,p)]=true;group.push_back(w);
            }
            shift=curve.add(shift,step);
        }
    }
    size=group.size();
    return seen;
}

int main(int argc,char** argv) {
    if(argc!=2)return 2;
    const int primeCount=std::stoi(argv[1]);
    int id,n;Q gap,third,left,right;
    while(std::cin>>id>>gap>>third>>left>>right>>n) {
        gap.canonicalize();third.canonicalize();
        std::vector<RationalPoint> data(n);
        for(auto& t:data) {
            if(!(std::cin>>t.x>>t.y))return 3;
            t.x.canonicalize();t.y.canonicalize();
            if(t.y*t.y!=t.x*(t.x+gap)*(t.x+third))return 4;
        }
        std::vector<bool> marked(n);
        int good=0,proved=0;
        for(int p=7;good<primeCount;++p) {
            if(!prime(p))continue;
            const int d=reduce(gap,p),z=reduce(third,p);
            if(d<=0||z<=0||d==z)continue;
            ++good;
            Curve curve(p);curve.set(d,z);
            std::vector<Point> pts;
            for(int k=0;k<4;++k)pts.push_back(reduce(data[k],p));
            int size=0;
            auto group=knownSubgroup(curve,pts,p,size);
            for(int k=4;k<n;++k) {
                if(marked[k]) continue;
                auto pt=reduce(data[k],p);
                if(group[index(pt,p)])continue;
                std::cout<<"outside "<<id<<' '<<k<<' '<<p<<' '<<size<<' '<<pt.x<<' '<<pt.y<<'\n';
                marked[k]=true;++proved;
            }
            if(proved==n-4)break;
        }
        std::cout<<"chart "<<id<<' '<<n-4<<' '<<good<<' '<<proved<<'\n';
    }
}

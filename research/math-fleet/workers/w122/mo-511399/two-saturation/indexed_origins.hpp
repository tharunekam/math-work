#pragma once
#include "elliptic.hpp"
#include <fstream>
#include <tuple>
#include <numeric>

inline Z zgcd(const Z& a,const Z& b){Z r;mpz_gcd(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return r;}
inline Z zlcm(const Z& a,const Z& b){Z r;mpz_lcm(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return r;}
struct Abscissa {Q x;Z den;std::array<Z,2> num;bool fresh;};

inline void test_origins(const Curve& E,const std::map<Q,int>& depths,std::ostream& out,Z a,Z b,Z c){
    std::map<std::array<Z,3>,std::set<Z>> hits;
    unsigned long pairs=0,visited=0,edges=0,origins=0;Z largest=0;
    for(int sign:{-1,1}){
        std::array<Q,3> roots=E.e;
        for(Q& e:roots)e*=sign;
        std::sort(roots.begin(),roots.end());
        std::vector<Abscissa> points;
        for(const auto& [x,d]:depths){
            Q z=sign*x;
            if(z>roots[2])points.push_back({z,z.get_den(),
                {z.get_num()-z.get_den()*roots[0].get_num(),z.get_num()-z.get_den()*roots[1].get_num()},d>0});
        }
        std::set<Q> tried;
        auto inspect=[&](const Abscissa& v,const Abscissa& w){
                ++visited;Z l=zlcm(v.den,w.den);std::array<Z,2> g,ceil;bool ok=true;
                for(int k=0;k<2;++k){
                    Z gap=roots[2].get_num()-roots[k].get_num(), low=l*gap;
                    if(std::min(v.num[k],w.num[k])<=low){ok=false;break;}
                    g[k]=zgcd(v.num[k],w.num[k]);if(g[k]<=low){ok=false;break;}
                    ceil[k]=(g[k]-1)/low;
                }
                if(!ok)return;
                ++edges;int k=ceil[0]<ceil[1]?0:1;largest=std::max(largest,ceil[k]);
                Q G(g[k],l);G.canonicalize();
                for(Z q=1;q<=ceil[k];++q){
                    Q O=roots[k]+G/q;
                    if(O>=v.x || O>=w.x || tried.contains(O))continue;
                    Z n=1,d=0;
                    for(Q e:roots){Q z=O-e;n=zlcm(n,z.get_num());d=zgcd(d,z.get_den());}
                    Q h(n,d);h.canonicalize();
                    Q z1=(v.x-O)/h,z2=(w.x-O)/h;
                    if(z1.get_den()!=1 || z2.get_den()!=1)continue;
                    tried.insert(O);++origins;
                    std::array<Z,3> coeff;
                    for(int k=0;k<3;++k){Q z=h/(O-roots[k]);assert(z.get_den()==1);coeff[k]=z.get_num();}
                    std::sort(coeff.begin(),coeff.end());
                    auto valid=[&](const Z& x){Z y=(1+coeff[0]*x)*(1+coeff[1]*x)*(1+coeff[2]*x);return mpz_perfect_square_p(y.get_mpz_t())!=0;};
                    if(!valid(z1.get_num()))continue;
                    for(const auto& t:points){
                        if(t.x<=O)continue;Q x=(t.x-O)/h;
                        if(x.get_den()==1){assert(valid(x.get_num()));hits[coeff].insert(x.get_num());}
                    }
                }
        };
        using Slot=std::pair<std::size_t,unsigned>;
        std::map<Z,std::vector<Slot>> buckets;
        std::vector<bool> high(points.size());
        std::size_t old=0;
        for(const auto& v:points)old+=!v.fresh;
        pairs+=points.size()*(points.size()-1)/2-old*(old-1)/2;
        for(std::size_t i=0;i<points.size();++i){
            const auto& v=points[i];Z denroot=sqrt(v.den);assert(denroot*denroot==v.den);
            Z bound;
            for(int k=0;k<2;++k){
                Z gap=roots[2].get_num()-roots[k].get_num();
                Z t=(v.num[k]-1)/(v.den*gap);
                if(k==0 || t<bound)bound=t;
            }
            Z imax=sqrt(bound);
            if(imax>256){high[i]=true;continue;}
            for(unsigned j=1;j<=imax.get_ui();++j){
                auto& bin=buckets[denroot*j];
                for(const auto& [l,k]:bin)if((v.fresh || points[l].fresh) && std::gcd(j,k)==1)inspect(v,points[l]);
                bin.emplace_back(i,j);
            }
        }
        for(std::size_t i=0;i<points.size();++i)if(high[i]){
            for(std::size_t j=0;j<points.size();++j){
                if(i==j || (high[j] && j<i) || (!points[i].fresh && !points[j].fresh))continue;
                inspect(points[i],points[j]);
            }
        }
    }
    out<<"[["<<a<<","<<b<<","<<c<<"],"<<pairs<<","<<edges<<","<<origins<<","<<largest<<",[";
    bool sep=false;for(const auto& [s,marks]:hits){
        if(sep)out<<",";out<<"[["<<s[0]<<","<<s[1]<<","<<s[2]<<"],[";bool sp=false;
        for(const Z& x:marks){if(sp)out<<",";out<<x;sp=true;}out<<"]]";sep=true;
    }
    out<<"],"<<visited<<"]\n";
}

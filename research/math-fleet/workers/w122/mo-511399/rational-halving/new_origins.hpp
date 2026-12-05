#pragma once
#include "elliptic.hpp"
#include <fstream>
#include <tuple>

inline Z zgcd(const Z& a,const Z& b){Z r;mpz_gcd(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return r;}
inline Z zlcm(const Z& a,const Z& b){Z r;mpz_lcm(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return r;}
struct Abscissa {Q x;Z den;std::array<Z,2> num;bool fresh;};

inline void test_origins(const Curve& E,const std::map<Q,int>& depths,std::ostream& out,Z a,Z b,Z c){
    std::map<std::array<Z,3>,std::set<Z>> hits;
    unsigned long pairs=0,edges=0,origins=0;Z largest=0;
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
        for(std::size_t i=0;i<points.size();++i){
            const auto& v=points[i];if(!v.fresh)continue;
            for(std::size_t j=0;j<points.size();++j){
                const auto& w=points[j];
                if(i==j || (w.fresh && j<i))continue;
                ++pairs;Z l=zlcm(v.den,w.den);std::array<Z,2> g,ceil;bool ok=true;
                for(int k=0;k<2;++k){
                    Z gap=roots[2].get_num()-roots[k].get_num(), low=l*gap;
                    if(std::min(v.num[k],w.num[k])<=low){ok=false;break;}
                    g[k]=zgcd(v.num[k],w.num[k]);if(g[k]<=low){ok=false;break;}
                    ceil[k]=(g[k]-1)/low;
                }
                if(!ok)continue;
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
            }
        }
    }
    out<<"[["<<a<<","<<b<<","<<c<<"],"<<pairs<<","<<edges<<","<<origins<<","<<largest<<",[";
    bool sep=false;for(const auto& [s,marks]:hits){
        if(sep)out<<",";out<<"[["<<s[0]<<","<<s[1]<<","<<s[2]<<"],[";bool sp=false;
        for(const Z& x:marks){if(sp)out<<",";out<<x;sp=true;}out<<"]]";sep=true;
    }
    out<<"]]\n";
}

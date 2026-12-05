#pragma once
#include "indexed_origins.hpp"
inline void single_origins(const Curve& E,const std::map<Q,int>& pool,std::ostream& out,Z a,Z b,Z c,unsigned cap){
    std::map<std::array<Z,3>,std::set<Z>> result;Z largest=0;
    unsigned long tested=0,truncated=0,outer=0,valid=0;
    for(int sign:{-1,1}){
        std::array<Q,3> r=E.e;for(Q& e:r)e*=sign;std::sort(r.begin(),r.end());std::set<Q> origins;
        for(auto const& [coord,isnew]:pool){
            Q z=sign*coord;if(!isnew || z<=r[2])continue;++outer;
            Z D=z.get_den(),P=z.get_num();std::array<Z,3> V;for(int i=0;i<3;++i)V[i]=P-D*r[i].get_num();
            int k=0;Z h=(V[0]-1)/(D*(r[2].get_num()-r[0].get_num()));Z other=(V[1]-1)/(D*(r[2].get_num()-r[1].get_num()));
            if(other<h){k=1;h=other;}
            largest=std::max(largest,h);unsigned lim=cap;
            if(h>cap)++truncated;else lim=h.get_ui();
            for(unsigned q=2;q<=lim;++q){
                ++tested;bool ok=true;
                for(int j=0;j<3;++j)if(j!=k){
                    Z num=V[j]*q,den=V[k]+D*(r[k].get_num()-r[j].get_num())*q;
                    if(!mpz_divisible_p(num.get_mpz_t(),den.get_mpz_t())){ok=false;break;}
                }
                if(!ok)continue;Q O=r[k]+(z-r[k])/q;if(!origins.insert(O).second)continue;
                Z n=1,d=0;std::array<Z,3> abc;
                for(Q e:r){Q delta=O-e;n=zlcm(n,delta.get_num());d=zgcd(d,delta.get_den());}
                Q H(n,d);H.canonicalize();for(int j=0;j<3;++j){Q slope=H/(O-r[j]);assert(slope.get_den()==1);abc[j]=slope.get_num();}
                std::sort(abc.begin(),abc.end());Q x=(z-O)/H;assert(x.get_den()==1 && x>0);Z X=x.get_num();
                Z val=(1+abc[0]*X)*(1+abc[1]*X)*(1+abc[2]*X);
                if(!mpz_perfect_square_p(val.get_mpz_t()))continue;++valid;
                for(auto const& [u,t]:pool){
                    Q w=(sign*u-O)/H;if(w<=0 || w.get_den()!=1)continue;Z m=w.get_num(),v=(1+abc[0]*m)*(1+abc[1]*m)*(1+abc[2]*m);
                    assert(mpz_perfect_square_p(v.get_mpz_t()));result[abc].insert(m);
                }
            }
        }
    }
    out<<"[["<<a<<","<<b<<","<<c<<"],"<<outer<<","<<largest<<","<<truncated<<","<<tested<<","<<valid<<",[";
    bool comma=false;for(const auto& [abc,xs]:result){if(comma)out<<",";out<<"[["<<abc[0]<<","<<abc[1]<<","<<abc[2]<<"],[";
        bool c2=false;for(const Z& x:xs){if(c2)out<<",";out<<x;c2=true;}out<<"]]";comma=true;}out<<"]]\n";
}

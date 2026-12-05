// Fixed imaginary-output search in the norm rotation of the residual power.
#include "model.hpp"
#include <unordered_map>
struct Pair { V first,second; };
int main(){
    const Model f;
    constexpr V full_order=V(q)*q-1;
    constexpr U r=256,s=mask-1;
    V d=s+V(mask)*(V((r+order-s)%order)*(q/2)%order),dn=d;
    unsigned shifts=0;
    while(dn%order!=1&&shifts<48){dn=2*dn%full_order;++shifts;}
    require(dn%order==1,"no norm rotation");U i=(dn-1)/order;
    std::vector<U> powers(q),head(q,q),next(q/2);
    U generator_power=power(2,i),x=1,y=1;
    for(U j=0;j<mask;++j){powers[x]=y;x=mul(x,2);y=mul(y,generator_power);}
    require(x==1&&y==1,"incomplete base power table");
    for(U z=0;z<q;z+=2){U k=powers[z]^powers[z^1];next[z/2]=head[k];head[k]=z;}
    std::cerr<<"rotation="<<shifts<<" normalized_norm_exponent="<<i<<std::endl;
    for(U t=1;t<q;++t){
        std::unordered_map<U,Pair> seen;seen.reserve(140000);
        V matches=0;
        for(U B=2;B<q;++B){
            U denominator=mul(B,powers[B^1]);U k=mul(t,power(denominator,q-2));
            if(head[k]==q)continue;
            U invB=power(B,q-2), invB2=mul(invB,invB),diff=mul(t,invB);
            for(U z=head[k];z<q;z=next[z/2]){
                ++matches;U norm=mul(z,B^1),rhs=mul(norm,invB2)^f.eta;
                if(__builtin_parity(f.trace_mask&rhs))continue;
                U A=mul(B,f.as_root(rhs));U real=mul(A,diff)^powers[norm^B^1];
                if((real^t)<real){real^=t;A^=B;}
                V point=f.pack(A,B)&~V(1);
                auto [spot,fresh]=seen.emplace(real,Pair{point,0});
                if(fresh)continue;
                if(!spot->second.second){spot->second.second=point;continue;}
                std::array<V,3> roots{point,spot->second.first,spot->second.second};
                std::sort(roots.begin(),roots.end());
                require(roots[0]<roots[1]&&roots[1]<roots[2],"repeated recovered pair");
                V out=f.epow(point,d)^f.epow(point^1,d);
                for(V z0:roots){
                    require((f.epow(z0,d)^f.epow(z0^1,d))==out,"original derivative mismatch");
                    require((f.epow(z0,dn)^f.epow(z0^1,dn))==f.pack(real,t),"norm derivative mismatch");
                }
                std::cout<<"s,r,d,status,output,x0,x1,x2,norm_matches\n"<<s<<','<<r<<','<<d<<",6,"<<out<<','<<roots[0]<<','<<roots[1]<<','<<roots[2]<<','<<matches<<'\n';
                return 0;
            }
        }
    }
    throw std::runtime_error("no residual certificate");
}

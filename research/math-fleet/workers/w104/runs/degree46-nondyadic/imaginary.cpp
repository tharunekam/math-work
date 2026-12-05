#include "tower.hpp"
#include <array>
#include <unordered_map>

// Solve the trace-coordinate equation for a fixed nonzero imaginary output.
int main(){
    const U m=23,q=1u<<m;
    const V d=17592209113088ull;
    Tower f(m,0x21);
    std::vector<U> root(q,q);
    for(U t=0;t<q;++t)root[f.mul(t,t)^t]=t;
    const U beta=1;
    std::unordered_map<U,std::vector<V>> fibres;
    for(U u=2;u<q;++u){
        U v=f.mul(u,u)^u,v2=f.mul(v,v),v3=f.mul(v,v2),v4=f.mul(v2,v2);
        U h=v2^1;
        if(!h)continue;
        U c=v4^v3^v2^1^f.div(v3,u)^f.div(beta,f.mul(u,v));
        U a0=root[f.div(c,f.mul(h,h))];
        if(a0==q)continue;
        for(U j=0;j<2;j++){
            U n=f.mul(h,a0^j);
            U w=root[f.div(n,v2)^1];
            if(w==q)continue;
            for(U i=0;i<2;i++){
                U a=root[f.mul(v,w^i)^f.mul(u,u)];
                if(a==q)continue;
                V x=f.pack(a,u);
                V y=f.power(x,q+11)^f.power(x^1,q+11);
                check((y>>m)==beta,"imaginary component");
                U real=y&(q-1);
                if(real&1){real^=1;x^=u;}
                x&=~V(1);
                auto& xs=fibres[real];
                if(std::find(xs.begin(),xs.end(),x)!=xs.end())continue;
                xs.push_back(x);
                if(xs.size()==3){
                    V output=f.power(x,d)^f.power(x^1,d);
                    std::cout<<"u "<<u<<" normalized "<<f.pack(real,beta)<<" output "<<output<<" inputs";
                    for(V t:xs){
                        check((f.power(t,d)^f.power(t^1,d))==output,"original replay");
                        std::cout<<" "<<t<<" "<<(t^1);
                    }
                    std::cout<<std::endl;
                    return 0;
                }
            }
        }
    }
    return 1;
}

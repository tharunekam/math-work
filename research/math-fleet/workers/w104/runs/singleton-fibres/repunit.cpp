// Folded derivatives for the geometric sums d=1+2^s+...+2^((k-1)s).
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint32_t;
using V=std::uint64_t;
struct Field {
    U q,p,N;std::vector<U> ex,lg;
    Field(unsigned m,U low):q(1u<<m),p(q|low),N(q-1),ex(2*N),lg(q,q){
        for(U g=2;g<q;++g){
            U v=1,i=0;
            do{ex[i++]=v;v=slow(v,g);}while(v!=1&&i<N);
            if(i!=N)continue;
            if(v!=1)throw std::runtime_error("bad field");
            for(U j=0;j<N;++j){lg[ex[j]]=j;ex[j+N]=ex[j];}return;
        }
        throw std::runtime_error("no primitive element");
    }
    U slow(U x,U y)const{U r=0;while(y){if(y&1)r^=x;y>>=1;x<<=1;if(x&q)x^=p;}return r;}
    U mul(U x,U y)const{return x&&y?ex[lg[x]+lg[y]]:0;}
    U folded(U z,U d)const{
        // x^2=x+z. The coefficient of x in x^d is x^d+(x+1)^d.
        U a=1,b=0,xa=0,xb=1;
        while(d){
            if(d&1){U cross=mul(b,xb);U next=mul(a,xa)^mul(z,cross);
                b=mul(a,xb)^mul(b,xa)^cross;a=next;}
            d>>=1;
            if(d){U t=mul(xb,xb);xa=mul(xa,xa)^mul(z,t);xb=t;}
        }
        return b;
    }
};
int main(){unsigned p,low;
    std::cout<<"p,low,s_mod_2p,k_mod_3p,d_mod,output,roots,representative,local_max\n";
    while(std::cin>>p>>low){
        Field f(p,low);const U H=(1u<<(2*p))-1;
        for(U s=2;s<2*p;s+=2){
            U d=0,t=1;
            for(U k=1;k<3*p;++k){
                d=(d+t)%H;t=(V(t)<<s)%H;
                if(k%3==0||k%p==0||k%p==1)continue;
                std::vector<U> count(f.q),point(f.q);
                for(U z=0;z<f.q;++z){U b=f.folded(z,d);point[b]=z;++count[b];}
                U chosen=0;
                for(U b=2;b<f.q;++b)if(count[b]==1){chosen=b;break;}
                if(!chosen)for(U b=2;b<f.q;++b)if(count[b]>=3){chosen=b;break;}
                U maximum=*std::max_element(count.begin(),count.end());
                std::cout<<p<<","<<low<<","<<s<<","<<k<<","<<d<<","<<chosen<<","
                         <<(chosen?count[chosen]:0)<<","<<(chosen?point[chosen]:0)<<","<<maximum<<"\n";
            }
        }
    }
}

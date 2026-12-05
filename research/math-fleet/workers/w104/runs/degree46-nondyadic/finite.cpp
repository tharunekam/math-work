#include "field-poly.hpp"
#include <set>
static Poly multiply(const Field& f,const Poly& a,const Poly& b){
    if(a.empty()||b.empty())return {};
    Poly c(a.size()+b.size()-1);
    for(unsigned i=0;i<a.size();++i)if(a[i])for(unsigned j=0;j<b.size();++j)if(b[j])
        c[i+j]^=f.mul(a[i],b[j]);
    trim(c);return c;
}
static Poly powerPoly(const Field& f,Poly a,int k){
    Poly b{1};
    while(k){if(k&1)b=multiply(f,b,a);a=multiply(f,a,a);k>>=1;}
    return b;
}
static Elem conjugate(const Field& f,Elem x){
    for(int i=0;i<f.n/2;++i)x=f.mul(x,x);
    return x;
}
static void ensure(bool b){if(!b)throw std::runtime_error("verification failure");}
int main(){
    int m;Word low;
    while(std::cin>>m>>low){
        int n=2*m; Elem q=Elem(1)<<m;Field f{n,low,(Elem(1)<<n)-1};
        Elem d=q+11;
        if(m<=7){
            std::vector<unsigned> counts(f.mask+1);
            unsigned maximum=0;
            for(Elem a=0;a<=f.mask;++a){auto y=f.power(a,d)^f.power(a^1,d);maximum=std::max(maximum,++counts[y]);}
            if(maximum<6){std::cout<<m<<","<<low<<",exact,"<<maximum<<std::endl;continue;}
        }
        std::mt19937_64 rng(104+m);
        Elem w=1;
        while(w==1||!w)w=f.power(sample(f,rng),f.mask/3);
        ensure((f.mul(w,w)^w)==1);
        Poly U=powerPoly(f,{1,1},11),V(12);V[11]=1;
        Poly H=U;add(H,V);
        Poly H11=powerPoly(f,H,11);
        for(int round=0;round<1000;++round){
            Elem g=sample(f,rng),B=(g^conjugate(f,g))^w,C=B^1;
            Poly A=U,T=V;add(A,{B});add(T,{B});
            Poly a11=powerPoly(f,A,11),t11=powerPoly(f,T,11);
            Poly E=a11;add(E,t11);E.insert(E.begin(),0);
            add(E,t11);Poly c=H11;for(auto& z:c)z=f.mul(z,C);add(E,c);
            E=monic(f,E);ensure(E.size()==115);
            Poly xq{0,1};for(int j=0;j<m;++j)xq=square(f,xq,E);
            Poly constraint=multiply(f,H,xq);add(constraint,A);reduce(f,constraint,E);
            Poly lin=gcd(f,E,constraint);
            if(lin.size()<7)continue;
            Poly xq2=xq;for(int j=0;j<m;++j)xq2=square(f,xq2,E);
            add(xq2,Poly{0,1});lin=gcd(f,lin,xq2);
            if(lin.size()<7)continue;
            std::vector<Elem> xs;roots(f,lin,rng,xs);
            ensure(xs.size()==6);
            ensure(std::set<Elem>(xs.begin(),xs.end()).size()==6);
            for(Elem x:xs)ensure((f.power(x,d)^f.power(x^1,d))==B);
            std::cout<<m<<","<<low<<",six,"<<hex(B);
            for(auto x:xs)std::cout<<","<<hex(x);
            std::cout<<","<<round+1<<std::endl;
            break;
        }
    }
}

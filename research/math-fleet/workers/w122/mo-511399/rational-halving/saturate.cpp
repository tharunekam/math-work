#include "elliptic.hpp"
int main(int argc,char**argv) {
    if(argc!=3)return 2;
    int R=std::atoi(argv[1]),depth=std::atoi(argv[2]);Z a,b,c,x0;
    while(std::cin>>a>>b>>c>>x0){
        Curve E(a,b,c);Z D=a*b*c,yy=(1+a*x0)*(1+b*x0)*(1+c*x0);
        Z y=sqrt(yy);assert(y*y==yy);Point O(0,Q(D)),T(Q(D*x0),Q(D*y)),H;
        assert(E.valid(O)&&E.valid(T));bool yes=E.half(E.add(T,neg(O)),H);assert(yes);
        int refinements=0;Point V=O,W=H;
        while(refinements<depth && E.refine(V,W))++refinements;
        auto first=E.multiples(V,R), second=E.multiples(W,R);
        unsigned probes=0;std::map<Z,Z> found;
        auto test=[&](const Q& X){
            ++probes;if(X<=0 || X.get_den()!=1 || !mpz_divisible_p(X.get_num_mpz_t(),D.get_mpz_t()))return;
            Z x=X.get_num()/D, val=(1+a*x)*(1+b*x)*(1+c*x), z=sqrt(val);
            assert(z*z==val);found[x]=z;
        };
        for(int i=0;i<=R;++i)for(int j=(i?i-R:1);j<=R-i;++j){
            Point P=E.add(first[i],j<0?neg(second[-j]):second[j]);
            if(!P.finite || P.y==0)continue;
            test(P.x);
            for(int k=0;k<3;++k)test(E.e[k]+(E.e[k]-E.e[(k+1)%3])*(E.e[k]-E.e[(k+2)%3])/(P.x-E.e[k]));
        }
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],"<<x0<<","<<refinements<<","<<probes<<",[";
        bool sep=false;for(const auto& [x,z]:found){if(sep)std::cout<<",";std::cout<<"["<<x<<","<<z<<"]";sep=true;}
        std::cout<<"]]\n";
    }
}

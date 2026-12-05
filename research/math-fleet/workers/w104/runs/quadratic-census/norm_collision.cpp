#include "tower.hpp"
// Fiber enumeration for x -> x*N(x)^i, normalized by a Frobenius power.
// Fixing a nonzero imaginary output gives a one-dimensional lookup problem.
int main(int argc,char**argv) {
    check(argc==4,"usage: norm_collision m low inventory");
    U m=std::stoul(argv[1]);
    Tower f(m,std::stoul(argv[2],nullptr,0));
    U q=f.q, a=q-1; V M=V(q)*q-1;
    std::vector<U> root(q,q), square(q), head(q), next(q/2), values(q), den(q);
    for(U w=0;w<q;++w) {
        square[w]=f.mul(w,w);
        root[square[w]^w]=w;
    }
    std::vector<V> x0(q),x1(q);
    std::ifstream in(argv[3]); U s,r,u,v; V d;
    std::cout<<"s,r,d,status,output,x0,x1,x2,inputs_tested\n";
    while(in>>s>>r>>d>>u>>v) {
        if(s>u||(s==u&&r>v))continue;
        V dn=d;
        U shift=0;
        while(dn%f.h!=1 && shift<2*m) {
            dn=dn*2%M; ++shift;
        }
        if(shift==2*m)continue;
        U i=(dn-1)/f.h;
        if(!i)continue;
        for(U x=1;x<q;++x)values[x]=f.exp[V(f.log[x])*i%a];
        std::fill(head.begin(),head.end(),q);
        for(U z=0;z<q;z+=2) {
            U k=values[z]^values[z^1];
            next[z/2]=head[k]; head[k]=z;
        }
        for(U b=2;b<q;++b)den[b]=f.mul(b,values[b^1]);
        bool found=false;
        V tested=0;
        for(U t=1;t<q&&!found;++t) {
            std::fill(x0.begin(),x0.end(),M+1);
            std::fill(x1.begin(),x1.end(),M+1);
            for(U b=2;b<q&&!found;++b) {
                U k=f.div(t,den[b]);
                for(U z=head[k];z!=q;z=next[z/2]) {
                    ++tested;
                    U norm=f.mul(z,b^1), w=root[f.div(norm,square[b])^f.eta];
                    if(w==q)continue;
                    U A=f.mul(b,w);
                    U diff=f.div(t,b);
                    U real=f.mul(A,diff)^values[norm^b^1];
                    // Conjugating the input adds t to the real output component.
                    if((real^t)<real) {real^=t; A^=b;}
                    V x=f.pack(A,b)&~V(1);
                    if(x0[real]>M)x0[real]=x;
                    else if(x1[real]>M)x1[real]=x;
                    else {
                        std::vector<V> ws{x0[real],x1[real],x};
                        std::sort(ws.begin(),ws.end());
                        check(ws[0]<ws[1]&&ws[1]<ws[2],"repeated input pair");
                        V orig=f.power(x,d)^f.power(x^1,d);
                        for(auto p:ws) {
                            check((f.power(p,d)^f.power(p^1,d))==orig,"original direct replay");
                            check((f.power(p,dn)^f.power(p^1,dn))==f.pack(real,t),"normalized direct replay");
                        }
                        std::cout<<s<<','<<r<<','<<d<<",6,"<<orig<<','<<ws[0]<<','<<ws[1]<<','<<ws[2]<<','<<tested<<std::endl;
                        found=true;break;
                    }
                }
            }
        }
        if(!found)std::cout<<s<<','<<r<<','<<d<<",unresolved,,,,,"<<tested<<std::endl;
    }
}

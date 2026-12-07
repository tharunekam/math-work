// Distinct normalized-factor and elementary-symmetric replay for seven and nine marks.
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
using U=uint64_t;using W=unsigned __int128;
constexpr int P=93,F=62,J=8;
constexpr W Q=W(1)<<P,R=W(1)<<94,B=W(1)<<32;
constexpr unsigned MAX=13333335;
W ceildiv(W x,W y){return (x+y-1)/y;}
W scaled(W x,W y){
    const W mask=(W(1)<<32)-1;
    W a=(x&mask)*y,b=((x>>32)&mask)*y,c=(x>>64)*y;
    W whole=(a>>94)+(b>>62)+(c>>30);
    W rem=(a&((W(1)<<94)-1))+((b&((W(1)<<62)-1))<<32)+((c&((W(1)<<30)-1))<<64);
    return whole+(rem>>94);
}
struct Input{
    std::array<W,22> ex{};
    std::array<W,J+1> ord{};
    std::array<U,12> xb{},ob{};
    U mask=0;
    int nbits=0;
};
struct Work {
    int n,p,shift;bool reverse=false;unsigned m;
    W c,z,baseLo;
    U cells=0,leaves=0,templates=0;
    std::array<U,12> wc{},wo{};
    void markOrd(Input& v,int e){
        for(int i=0;i<J;i++)v.ord[i]+=(v.ord[i+1]>>e)/(m-i);
        for(int i=10;i>0;i--)v.ob[i]+=v.ob[i-1]<<e;
    }
    void markEx(Input& v,int e){
        v.mask|=U(1)<<e;v.nbits++;
        for(int j=p;j>0;j--)v.ex[j]+=(v.ex[j-1]>>e)/j;
        for(int i=10;i>0;i--)v.xb[i]+=v.xb[i-1]<<e;
    }
    void search(const Input& v,int e){
        cells++;
        if(v.nbits>=n)return;
        const W mass=R>>(e-1);
        W s0=scaled(baseLo,v.ord[0]), t0=scaled(c,v.ex[p]);
        W s1=scaled(z,v.ord[0]+4*F+ceildiv(4*mass,m))+1;
        const W maxTail=ceildiv(4*mass,p);
        const W reducedTail=maxTail-(maxTail>>(n-v.nbits-1))+1;
        W t1=scaled(c,v.ex[p]+4*F+reducedTail)+1;
        if(s0>t1||t0>s1)return;
        if(e>F){
            if(leaves<1000)std::cout<<"open "<<(reverse?-n:n)<<" "<<m<<" "<<shift<<" "<<v.mask<<"\n";
            leaves++;return;
        }
        U diff=0;
        for(int j=0;j<=10;j++)diff+=wc[j]*v.xb[j]-wo[j]*v.ob[j];
        bool bit=(diff>>e)&1;
        Input first=v,second=v;
        if(bit)markOrd(first,e);else markOrd(second,e);
        markEx(second,e);
        search(first,e+1);search(second,e+1);
    }
    void run(int a){
        reverse=(a<0);n=std::abs(a);p=n+(reverse?0:2);
        wc[0]=1;wo[0]=1;
        for(int j=1;j<=10;j++){wc[j]=wc[j-1]*(j+(reverse?0:2));wo[j]=wo[j-1]*(j+(reverse?2:0));}
        W fact=1;
        for(int j=2;j<=p;j++)fact*=j;
        z=Q;
        for(m=2;m<=MAX;m++){
            int b=31-__builtin_clz(m);
            W raw=z*m;
            if(raw>=Q<<(b+1))b++;
            z=ceildiv(raw,W(1)<<b);
            if(m<2003||!(m&1))continue;
            baseLo=z-3*m;
            for(shift=0;shift<P-1;shift++){
                if(fact>W(1)<<(shift+3)||2*fact<W(1)<<shift)continue;
                c=fact*(Q>>(shift+1));
                if(c>z+ceildiv(z,m-1)||c+ceildiv(c,p-1)<baseLo)continue;
                assert(U(m-2)*(m-1)/2>U(n)*(F+P+4)+128);
                templates++;
                Input v;
                v.ex.fill(R);v.ord.fill(R);v.xb[0]=v.ob[0]=1;
                search(v,1);
            }
        }
        std::cout<<"summary "<<(reverse?-n:n)<<" "<<templates<<" "<<cells<<" "<<leaves<<"\n"<<std::flush;
    }
};
int main(int argc,char**argv){for(int i=1;i<argc;i++){Work w;w.run(std::atoi(argv[i]));}}

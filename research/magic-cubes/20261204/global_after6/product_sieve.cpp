#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>

struct Pt { int x=-1,y=0; };
struct Local {
    int p,dh,dv,scale,offset,jmax,mmax,words,order_mask;
    Pt H,P,Q;
    std::vector<int> inv,cubes;
    std::vector<Pt> left,right;
    std::vector<uint64_t> masks;
    std::vector<uint16_t> row;
    double density=0;
    int mod(long long a) const {a%=p;return int(a<0?a+p:a);}
    int cube(int a) const{return int((long long)a*a%p*a%p);}
    Pt add(Pt a,Pt b) const {
        if(a.x<0)return b;if(b.x<0)return a;
        int slope;
        if(a.x==b.x){
            if((a.y+b.y)%p==0)return Pt{};
            slope=mod(3LL*a.x*a.x%p*inv[2*a.y%p]);
        }else slope=mod((long long)(b.y-a.y)*inv[mod(b.x-a.x)]);
        int rx=mod((long long)slope*slope-a.x-b.x);
        return {rx,mod((long long)slope*(a.x-rx)-a.y)};
    }
    std::vector<Pt> multiples(Pt x,int bound) const {
        std::vector<Pt> a(2*bound+1);
        for(int j=1;j<=bound;j++){
            a[bound+j]=add(a[bound+j-1],x);auto t=a[bound+j];
            a[bound-j]=t.x<0?Pt{}:Pt{t.x,mod(-t.y)};
        }
        return a;
    }
    int lowercube(Pt a,int d,int s)const {
        if(a.x<=0)return p;
        return cube(mod((long long)mod(a.y-36LL*d)*inv[6*a.x%p]%p*s));
    }
    void initialize(int jj,int mm,int second){
        jmax=jj;mmax=mm;words=(2*jj+64)/64;
        inv.assign(p,0);inv[1]=1;
        for(int i=2;i<p;i++)inv[i]=p-int((long long)(p/i)*inv[p%i]%p);
        cubes.assign(p,0);for(int i=0;i<p;i++)cubes[cube(i)]=1;
        left=multiples(P,mm);right=multiples(Q,mm);
        row.resize(2*mm+1);
        auto T=multiples(H,jj);
        masks.assign((p+1)*words,0);
        for(int j=-jj;j<=jj;j++){
            if(j==0||abs(j)==1||abs(j)==second)continue;
            int h=lowercube(T[j+jj],dh,scale);
            size_t pos=(j+jj)/64;uint64_t bit=uint64_t(1)<<((j+jj)%64);
            masks[(size_t)p*words+pos]|=bit;
            for(int v=0;v<p;v++){
                if(h==p||cubes[mod(h+v-offset)])masks[(size_t)v*words+pos]|=bit;
            }
        }
        uint64_t possible=0;
        for(uint64_t x:masks)possible+=std::popcount(x);
        density=double(possible)/((double)(p+1)*(2*jj+1));
    }
    void prepare(int m){
        Pt a=left[m+mmax];
        for(int i=0;i<=2*mmax;i++)row[i]=lowercube(add(a,right[i]),dv,1);
    }
    const uint64_t* mask(int n)const{return &masks[(size_t)row[n+mmax]*words];}
};
int main(int argc,char**argv){
    if(argc!=6)return 2;
    std::ifstream in(argv[1]);int J=atoi(argv[2]),M=atoi(argv[3]),second=atoi(argv[4]),wanted=atoi(argv[5]);
    std::vector<Local> ps;
    while(in){
        Local a;
        if(!(in>>a.p>>a.dh>>a.H.x>>a.H.y>>a.dv>>a.P.x>>a.P.y>>a.Q.x>>a.Q.y>>a.scale>>a.offset))break;
        a.initialize(J,M,second);ps.push_back(std::move(a));
        if((int)ps.size()==wanted)break;
    }
    if((int)ps.size()!=wanted)return 3;
    std::sort(ps.begin(),ps.end(),[](const Local&a,const Local&b){return a.density<b.density;});
    int W=ps[0].words;uint64_t candidates=0,all=0;
    std::vector<const uint64_t*> masks(wanted);
    for(int m=-M;m<=M;m++){
        for(auto &s:ps)s.prepare(m);
        for(int n=-M;n<=M;n++){
            if(abs(m)+abs(n)<=1)continue;
            all+=2*J-4;
            for(int h=0;h<wanted;h++)masks[h]=ps[h].mask(n);
            for(int w=0;w<W;w++){
                uint64_t x=masks[0][w]&masks[1][w]&masks[2][w]&masks[3][w];
                int h=4;
                while(x&&h+3<wanted){
                    x&=masks[h][w]&masks[h+1][w]&masks[h+2][w]&masks[h+3][w];h+=4;
                }
                while(x&&h<wanted)x&=masks[h++][w];
                while(x){
                    int j=64*w+std::countr_zero(x)-J;x&=x-1;
                    std::cout<<j<<" "<<m<<" "<<n<<"\n";candidates++;
                }
            }
        }
    }
    std::cerr<<"horizontal indices ±"<<J<<" vertical coefficients ±"<<M
             <<" primes "<<wanted<<" nondegenerate signed vectors "<<all
             <<" survivors "<<candidates<<"\n";
}

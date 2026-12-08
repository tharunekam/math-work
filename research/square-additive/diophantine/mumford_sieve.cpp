// Hermite composition and monic Mumford reduction of rational point divisors at good primes.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using Nat=std::uint64_t;
struct Poly{int a[16]{};int n=-1;void trim(){while(n>=0&&!a[n])--n;}};
struct Trial{int m,idx[8],sign;};
int binom(int n,int k){if(k>n)return 0;int z=1;for(int i=1;i<=k;++i)z=z*(n+1-i)/i;return z;}
bool prime(int p){for(int j=2;j<=p/j;++j)if(p%j==0)return false;return p>=2;}
struct Field{
    int p;Poly f;std::vector<int> inv,x;std::vector<std::array<int,8>> jet;std::vector<bool> good,sq;std::vector<int> root;
    explicit Field(int p):p(p),inv(p),good(p,true),sq(p),root(p,-1){inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-p/i*inv[p%i]%p;
        for(int i=0;i<p;++i){sq[i*i%p]=true;root[i*i%p]=i;}}
    int mod(long v){int z=v%p;return z<0?z+p:z;}
    int rat(const mpq_class& z){int d=mpz_fdiv_ui(z.get_den_mpz_t(),p);return d?mpz_fdiv_ui(z.get_num_mpz_t(),p)*inv[d]%p:-1;}
    bool prepare(const std::array<mpq_class,6>& fs,const std::vector<mpq_class>&xx,const std::vector<mpq_class>&yy){
        f.n=5;for(int i=0;i<=5;++i)if((f.a[i]=rat(fs[i]))<0)return false;
        for(unsigned i=0;i<xx.size();++i){
            int t=rat(xx[i]),y=rat(yy[i]);if(t<0||y<0||(!y&&yy[i]!=0)||std::find(x.begin(),x.end(),t)!=x.end())return false;
            x.push_back(t);std::array<int,8> h{};h[0]=y;
            for(int k=0;k<8;++k){
                int df=0;for(int j=5;j>=k;--j)df=(df*t+f.a[j]*binom(j,k))%p;
                if(!k&&df!=y*y%p)std::abort();
                if(k&&y){for(int j=1;j<k;++j)df-=h[j]*h[k-j];h[k]=mod(df)*inv[2*y%p]%p;}
            }
            jet.push_back(h);
            if(yy[i]==0)for(int j=0;j<p;++j)good[j]=good[j]&&sq[mod(j-t)];
        }
        return true;
    }
    Poly divrem(Poly a,const Poly& b,bool quotient){
        Poly q; q.n=a.n-b.n;
        for(int i=a.n;i>=b.n;--i){
            int v=a.a[i];q.a[i-b.n]=v;
            for(int k=0;k<=b.n;++k)a.a[i-b.n+k]=mod(a.a[i-b.n+k]-v*b.a[k]);
        }
        a.trim();q.trim();return quotient?q:a;
    }
    bool possible(const Trial&t,bool full){
        Poly u,v;u.a[0]=1;u.n=0;v.n=t.m-1;int dd[8][8]={};
        for(int i=0;i<t.m;++i){
            int h=t.idx[i],a=x[h],sign=(t.sign>>h)&1?-1:1;dd[i][0]=mod(sign*jet[h][0]);
            for(int j=1;j<=i;++j){int k=t.idx[i-j];dd[i][j]=k==h?mod(sign*jet[h][j]):mod(dd[i][j-1]-dd[i-1][j-1])*inv[mod(a-x[k])]%p;}
            for(int j=0;j<=i;++j)v.a[j]=(v.a[j]+dd[i][i]*u.a[j])%p;
            for(int j=i+1;j>=1;--j)u.a[j]=mod(u.a[j-1]-a*u.a[j]);
            u.a[0]=mod(-a*u.a[0]);++u.n;
        }
        v.trim();
        while(u.n>2){
            if(u.n>=4&&v.n!=u.n-1)return true;
            Poly s=f;
            for(int i=0;i<=v.n;++i)for(int j=0;j<=v.n;++j)s.a[i+j]=mod(s.a[i+j]-v.a[i]*v.a[j]);
            s.n=std::max(f.n,2*v.n);s.trim();Poly next=divrem(s,u,true);
            if(next.n<0)return true;
            int monic=inv[next.a[next.n]];for(int i=0;i<=next.n;++i)next.a[i]=next.a[i]*monic%p;
            v=divrem(v,next,false);for(int i=0;i<=v.n;++i)v.a[i]=mod(-v.a[i]);u=next;
        }
        if(u.n==0)return false;
        if(u.n==1)return !full||good[mod(-u.a[0])];
        int dis=mod(u.a[1]*u.a[1]-4*u.a[0]);if(!sq[dis])return false;
        int w=root[dis];return !full||good[mod(w-u.a[1])*inv[2]%p]||good[mod(-w-u.a[1])*inv[2]%p];
    }
};
void enumerate(int m,int pos,int lo,int branch,Trial t,const std::vector<mpq_class>& y,std::vector<Trial>& out){
    if(pos==m){
        int mask=0;for(int j=0;j<m;++j)if(y[t.idx[j]]!=0)mask|=1<<t.idx[j];
        if(!mask)return;mask&=mask-1;t.m=m;
        for(int sub=mask;;sub=(sub-1)&mask){t.sign=sub;out.push_back(t);if(!sub)break;}return;
    }
    for(int i=lo;i<int(y.size());++i){
        bool w=y[i]==0;if(w&&(branch>=2||(pos&&t.idx[pos-1]==i)))continue;
        t.idx[pos]=i;enumerate(m,pos+1,i,branch+w,t,y,out);
    }
}
int main(int argc,char**argv){
    if(argc!=5)return 2;int lo=std::stoi(argv[1]),hi=std::stoi(argv[2]),np=std::stoi(argv[3]);bool full=std::stoi(argv[4])!=0;
    if(lo<3||hi>8||lo>hi||np<1||np>80)return 2;int id,n;
    while(std::cin>>id>>n){
        if(n<3||n>18)return 3;std::array<mpq_class,6>f;std::vector<mpq_class>x(n),y(n);
        for(auto& z:f)if(!(std::cin>>z))return 4;for(int i=0;i<n;++i)std::cin>>x[i]>>y[i];
        std::vector<Trial> cs;Trial z{};for(int m=lo;m<=hi;++m)enumerate(m,0,0,0,z,y,cs);
        Nat total=cs.size();for(int p=43,k=0;k<np;++p)if(prime(p)){
            Field fld(p);if(!fld.prepare(f,x,y))continue;++k;
            cs.erase(std::remove_if(cs.begin(),cs.end(),[&](const Trial& c){return !fld.possible(c,full);}),cs.end());
        }
        for(auto& c:cs){std::cout<<"hit "<<id<<' '<<c.m;for(int j=0;j<c.m;++j)std::cout<<' '<<c.idx[j];std::cout<<' '<<c.sign<<'\n';}
        std::cout<<"curve "<<id<<' '<<total<<' '<<cs.size()<<'\n';
    }
}

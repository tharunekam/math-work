// Sieve residual quadratic factors after Hermite interpolation on a genus-two curve.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
struct Case{int m,node[4],sign;};
bool prime(int p){for(int j=2;j<=p/j;++j)if(p%j==0)return false;return p>=2;}
int choose(int n,int k){int v=1;for(int i=1;i<=k;++i)v=v*(n+1-i)/i;return v;}
struct Field{
    int p;std::array<int,6> f;std::vector<int> x,inv;std::vector<bool> sq;
    std::vector<std::array<int,4>> jet;
    explicit Field(int p):p(p),inv(p),sq(p){inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-p/i*inv[p%i]%p;for(int i=0;i<p;++i)sq[i*i%p]=true;}
    int mod(int x){int a=x%p;return a<0?a+p:a;}
    int rat(const mpq_class& v){int d=mpz_fdiv_ui(v.get_den_mpz_t(),p);return d?mpz_fdiv_ui(v.get_num_mpz_t(),p)*inv[d]%p:-1;}
    bool prepare(const std::array<mpq_class,6>& ff,const std::vector<mpq_class>&xx,const std::vector<mpq_class>&yy){
        for(int i=0;i<=5;++i)if((f[i]=rat(ff[i]))<0)return false;
        for(unsigned i=0;i<xx.size();++i){
            int a=rat(xx[i]),y=rat(yy[i]);if(a<0||y<0||(!y&&yy[i]!=0)||std::find(x.begin(),x.end(),a)!=x.end())return false;
            x.push_back(a);std::array<int,4> h{y,0,0,0};int fp[4]={};
            for(int k=0;k<=3;++k)for(int j=5;j>=k;--j)fp[k]=(fp[k]*a+f[j]*choose(j,k))%p;
            if(h[0]*h[0]%p!=fp[0])std::abort();
            if(y)for(int k=1;k<=3;++k){
                int z=fp[k];for(int j=1;j<k;++j)z-=h[j]*h[k-j];
                h[k]=mod(z)*inv[(2*y)%p]%p;
            }
            jet.push_back(h);
        }
        return true;
    }
    bool possible(const Case&c){
        int dd[4][4]={},g[4]={},pol[5]={1,0,0,0,0},s1=0,s2=0;
        for(int i=0;i<c.m;++i){
            int node=c.node[i],a=x[node],sg=(c.sign>>node)&1?-1:1;dd[i][0]=mod(sg*jet[node][0]);
            for(int j=1;j<=i;++j){
                int prev=c.node[i-j];
                dd[i][j]=prev==node?mod(sg*jet[node][j]):mod(dd[i][j-1]-dd[i-1][j-1])*inv[mod(a-x[prev])]%p;
            }
            for(int j=0;j<=i;++j)g[j]=(g[j]+dd[i][i]*pol[j])%p;
            for(int j=i+1;j>=1;--j)pol[j]=mod(pol[j-1]-a*pol[j]);
            pol[0]=mod(-a*pol[0]);s2=(s2+s1*a)%p;s1=(s1+a)%p;
        }
        int A,B,C;
        if(c.m==3){
            A=1;B=mod(f[4]-g[2]*g[2]+s1);C=mod(f[3]-2*g[2]*g[1]+B*s1-s2);
        }else{
            A=mod(-g[3]*g[3]);B=mod(1-2*g[3]*g[2]+A*s1);C=mod(f[4]-g[2]*g[2]-2*g[3]*g[1]+B*s1-A*s2);
        }
        return !A||sq[mod(B*B-4*A*C)];
    }
};
void cases(int m,int i,int low,Case c,const std::vector<mpq_class>& y,std::vector<Case>& cases){
    if(i==m){
        int avail=0;for(int k=0;k<m;++k)if(y[c.node[k]]!=0)avail|=1<<c.node[k];
        if(!avail)return;
        avail&=avail-1;
        for(int sub=avail;;sub=(sub-1)&avail){c.m=m;c.sign=sub;cases.push_back(c);if(!sub)break;}
        return;
    }
    for(int j=low;j<int(y.size());++j){if(i&&j==c.node[i-1]&&y[j]==0)continue;c.node[i]=j;::cases(m,i+1,j,c,y,cases);}
}
int main(int argc,char**argv){
    if(argc!=2)return 2;int np=std::stoi(argv[1]),id,n;std::array<mpq_class,6>f;
    while(std::cin>>id>>n){
        if(n<3||n>18)return 3;
        for(auto& z:f)if(!(std::cin>>z))return 4;
        std::vector<mpq_class>x(n),y(n);for(int j=0;j<n;++j)std::cin>>x[j]>>y[j];
        std::vector<Case> candidates;Case blank{};
        cases(3,0,0,blank,y,candidates);cases(4,0,0,blank,y,candidates);unsigned total=candidates.size();
        for(int p=43,done=0;done<np;++p)if(prime(p)){
            Field F(p);if(!F.prepare(f,x,y))continue;++done;
            candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[&](const Case& c){return !F.possible(c);}),candidates.end());
        }
        for(auto& c:candidates){std::cout<<"hit "<<id<<' '<<c.m;for(int j=0;j<c.m;++j)std::cout<<' '<<c.node[j];std::cout<<' '<<c.sign<<'\n';}
        std::cout<<"curve "<<id<<' '<<total<<' '<<candidates.size()<<'\n';
    }
}

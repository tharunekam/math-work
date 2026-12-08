// Search the projective residue line for a degree-(3,1) Hermite interpolation condition.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <vector>
bool prime(int p){for(int d=2;d<=p/d;++d)if(p%d==0)return false;return p>=2;}
using Four=std::array<int,4>;using QFour=std::array<mpq_class,4>;
struct Field{
    int p;std::vector<int> inv,root;Four t,c,mark{},s1{},s2{};
    Field(int p):p(p),inv(p),root(p,-1){inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-p/i*inv[p%i]%p;
        for(int i=0;i<p;++i)root[i*i%p]=i;}
    int mod(long x)const{int v=x%p;return v<0?v+p:v;}
    int value(const mpq_class&q)const{int d=mpz_fdiv_ui(q.get_den_mpz_t(),p);return d?mpz_fdiv_ui(q.get_num_mpz_t(),p)*inv[d]%p:-1;}
    bool prepare(const QFour& tt,const QFour&cc,const QFour&mm){
        for(int i=0;i<4;++i){t[i]=value(tt[i]);c[i]=value(cc[i]);mark[i]=value(mm[i]);if(t[i]<0||c[i]<0||mark[i]<0||(!mark[i]&&mm[i]!=0))return false;}
        for(int i=0;i<4;++i)for(int j=0;j<i;++j)if(t[i]==t[j])return false;
        for(int i=0;i<4;++i)if(mark[i]){
            int f=1;for(int a:c){int x=mod(t[i]+a);if(!x)return false;f=f*x%p;s1[i]+=inv[x];s2[i]+=inv[x]*inv[x]%p;}
            if(f!=mark[i]*mark[i]%p)std::abort();
        }
        return true;
    }
    bool possible(const Four&m,int& witness)const{
        int idx[6],next=0,u5=0,u4=0;
        for(int i=0;i<4;++i)for(int n=0;n<m[i];++n){
            idx[next++]=i;u4=mod(u4-u5*t[i]);u5=mod(u5-t[i]);
        }
        int W[4][3][3]={};
        for(int node=0;node<4;++node)for(int jet=0;jet<m[node];++jet){
            int dd[6][6]={},poly[7]={1},g[6]={};
            for(int i=0;i<6;++i){
                int w=idx[i];dd[i][0]=int(w==node&&jet==0);
                for(int j=1;j<=i;++j){int prev=idx[i-j];dd[i][j]=prev==w?int(w==node&&j==jet):mod(dd[i][j-1]-dd[i-1][j-1])*inv[mod(t[w]-t[prev])]%p;}
                for(int j=0;j<=i;++j)g[j]=(g[j]+dd[i][i]*poly[j])%p;
                for(int j=i+1;j>=1;--j)poly[j]=mod(poly[j-1]-t[w]*poly[j]);poly[0]=mod(-t[w]*poly[0]);
            }
            for(int k=0;k<3;++k)W[node][jet][k]=g[3+k];
        }
        for(int C=p;C>=0;--C){
            bool isinf=C==p,bad=false,zero_jet=false;int v[4][3]={};int nonzero=0;
            for(int i=0;i<4;++i){
                const int b=isinf?1:mod(t[i]+C);
                if(root[b]<0){bad=true;break;}
                if(!isinf&&!b&&m[i]>1)zero_jet=true;
                int y=mark[i]*(isinf?1:root[b])%p;if(y)nonzero|=1<<i;
                int l0=mod(s1[i]+(isinf?0:inv[b])),l2=mod(s2[i]+(isinf?0:inv[b]*inv[b]%p));
                int ff[3]={y,y*l0%p*inv[2]%p,y*mod(l0*l0-2*l2)%p*inv[8]%p};
                for(int j=0;j<m[i];++j)for(int k=0;k<3;++k)v[i][k]=(v[i][k]+ff[j]*W[i][j][k])%p;
            }
            if(bad)continue;
            if(zero_jet){witness=C;return true;}
            int mask=nonzero&(nonzero-1);
            for(int sub=mask;;sub=(sub-1)&mask){
                int h[3]={};for(int i=0;i<4;++i)for(int k=0;k<3;++k)h[k]+=((sub>>i)&1)?-v[i][k]:v[i][k];
                int a=mod(h[0]),b=mod(h[1]),d=mod(h[2]);
                if(!mod(d*a-d*d%p*u4+b*d%p*u5-b*b)){witness=C;return true;}
                if(!sub)break;
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;int limit=std::stoi(argv[1]),id;QFour r,c,m;
    while(std::cin>>id){
        for(auto* list:{&r,&c,&m})for(auto&x:*list)if(!(std::cin>>x))return 3;
        std::vector<Four> supports;
        for(int i=0;i<4;++i)for(int j=i;j<4;++j){Four mm{1,1,1,1};mm[i]++;mm[j]++;if(m[i]!=0&&m[j]!=0)supports.push_back(mm);}
        std::vector<int> exclude(supports.size(),0);
        for(int p=11,used=0;used<limit&&std::find(exclude.begin(),exclude.end(),0)!=exclude.end();++p)if(prime(p)){
            Field f(p);if(!f.prepare(r,c,m))continue;++used;
            for(unsigned j=0;j<supports.size();++j)if(!exclude[j]){int w=-1;if(!f.possible(supports[j],w))exclude[j]=p;}
        }
        std::cout<<"case "<<id;
        for(unsigned i=0;i<supports.size();++i)std::cout<<' '<<exclude[i];
        std::cout<<'\n';
    }
}

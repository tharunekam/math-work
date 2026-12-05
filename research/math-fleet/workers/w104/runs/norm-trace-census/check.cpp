// Compare the norm-pair formula with all original derivatives in binary towers.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using Vec=std::vector<unsigned>;
static void ensure(bool ok){if(!ok)throw std::runtime_error("census identity");}
static unsigned mul(unsigned a,unsigned b,unsigned q,unsigned red){
    unsigned v=0;
    while(b){if(b&1)v^=a;b>>=1;a<<=1;if(a&q)a^=q|red;}
    return v;
}
int main(){
    const unsigned lows[]={0,0,3,3,3,5,3,3,27,17};
    unsigned long long configurations=0,derivatives=0,entries=0;
    for(unsigned m=2;m<=8;++m){
        const unsigned q=1u<<m,order=q-1;
        Vec mult(q*q),tr(q),iv(q),norm(q*q);
        for(unsigned a=0;a<q;a++)for(unsigned b=0;b<q;b++)
            mult[a*q+b]=mul(a,b,q,lows[m]);
        auto M=[&](unsigned a,unsigned b){return mult[a*q+b];};
        unsigned eta=0;
        for(unsigned a=1;a<q;a++){
            unsigned u=a;
            for(unsigned i=1;i<m;i++)u=M(u,u)^a;
            ensure(u<=1);tr[a]=u;if(u&&!eta)eta=a;
            for(unsigned b=1;b<q;b++)if(M(a,b)==1){iv[a]=b;break;}
            ensure(iv[a]!=0);
        }
        for(unsigned x=0;x<q*q;x++){
            unsigned a=x%q,t=x/q;
            norm[x]=M(a,a)^M(a,t)^M(eta,M(t,t));
            ensure(!x||norm[x]);
        }
        std::vector<Vec> frob(2*m,Vec(q*q));
        std::iota(frob[0].begin(),frob[0].end(),0);
        for(unsigned j=1;j<2*m;j++)for(unsigned x=0;x<q*q;x++){
            unsigned y=frob[j-1][x],a=y%q,t=y/q,tt=M(t,t);
            frob[j][x]=(M(a,a)^M(eta,tt))+q*tt;
        }
        Vec H(q,1); H[0]=0;
        for(unsigned h=0;h<order;h++){
            Vec predicted(q);
            for(unsigned n=1;n<q;n++)for(unsigned nn=1;nn<q;nn++){
                if(H[n]!=H[nn])continue;
                unsigned t=n^nn^1;
                if(!t||!tr[M(n,iv[M(t,t)])])continue;
                predicted[H[n]]+=2;
            }
            auto g=std::gcd(h,order);
            ensure(std::accumulate(predicted.begin(),predicted.end(),0u)==g*q);
            ensure(*std::max_element(predicted.begin(),predicted.end())>=g*g+1);
            for(unsigned j=0;j<2*m;j++){
                Vec raw(q),base(q),outer(q),values(q*q);
                for(unsigned x=0;x<q*q;x++){
                    auto z=frob[j][x],a=H[norm[x]];
                    values[x]=M(z%q,a)+q*M(z/q,a);
                }
                for(unsigned x=0;x<q*q;x++){
                    auto y=values[x]^values[x^1];
                    if(y>=q)continue;
                    raw[y]++;(x<q?base:outer)[y]++;
                }
                for(unsigned y=0;y<q;y++){
                    ensure(raw[y]==base[y]+predicted[y]&&outer[y]==predicted[y]);
                    if(g==1 && y){
                        unsigned n=1;while(H[n]!=y)n++;
                        ensure(outer[y]==2*tr[n]);
                    }
                }
                configurations++;derivatives+=q*q;entries+=q;
            }
            for(unsigned x=1;x<q;x++)H[x]=M(H[x],x);
        }
    }
    std::cout<<"{\"half_degrees\":[2,3,4,5,6,7,8],\"parameter_pairs\":"
             <<configurations<<",\"original_derivatives\":"<<derivatives
             <<",\"target_counts_compared\":"<<entries<<"}\n";
}

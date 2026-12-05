// Compare original negative Gold derivatives and the relative subfield census.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=uint32_t;using V=std::vector<U>;
static U mul(U a,U b,U q,U low){
    U r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&q)a^=q|low;}return r;
}
static void check(bool t){if(!t)throw std::runtime_error("census disagreement");}
static U e_power(U a,U e,U q,U p){U v=1;while(e){if(e&1)v=mul(v,a,q,p);a=mul(a,a,q,p);e>>=1;}return v;}
int main(){
    U m,low;unsigned long long diff=0,cubes=0,outputs=0,profiles=0;
    while(std::cin>>m>>low){
        U q=1<<m,M=q-1,bak=M;V primes;
        for(U i=2;i*i<=bak;i++)if(bak%i==0){primes.push_back(i);while(bak%i==0)bak/=i;}
        if(bak>1)primes.push_back(bak);U a=1;
        for(;a<q;a++){bool ok=true;for(auto p:primes)if(e_power(a,M/p,q,low)==1)ok=false;if(ok)break;}
        check(a<q);V log(q),exp(2*M);U v=1;
        for(U i=0;i<M;i++){exp[i]=v;log[v]=i;v=mul(v,a,q,low);}
        check(v==1);std::copy(exp.begin(),exp.begin()+M,exp.begin()+M);
        auto pow=[&](U x,uint64_t d){return x?exp[(log[x]*d)%M]:0u;};
        auto mult=[&](U x,U y){return x&&y?exp[log[x]+log[y]]:0u;};
        for(U i=0;i<m;i++){
            U g=std::gcd(i,m),L=m/g,Q=1u<<g,e=(g%2?0:2),d=M-((1u<<i)+1)%M;
            V raw(q),base(q),quadratic(q),cubic(q);U total=0;
            for(U x=0;x<q;x++){
                auto y=pow(x,d)^pow(x^1,d);raw[y]++;diff++;
                if(pow(y,Q)!=y)continue;
                total++;
                if(pow(x,Q)==x)base[y]++;
                else if(pow(x,uint64_t(Q)*Q)==x)quadratic[y]++;
                else{
                    check(L%3==0);
                    U u=pow(x,Q),v=pow(u,Q);check(pow(v,Q)==x);
                    check((mult(x,u)^mult(u,v)^mult(v,x)^x^u^v^1)==0);
                    check(mult(mult(mult(x,u),v),y)==1);
                    cubic[y]++;cubes++;
                }
            }
            uint64_t expected=Q;if(L%2==0)expected+=uint64_t(Q)*Q-Q;
            if(L%3==0)expected+=uint64_t(Q)*Q+Q-e;
            check(expected==total);
            check(raw[0]==(L%2?0:Q));check(raw[1]==2+(L%3?e:2*(Q+1)-e));
            for(U y=0;y<q;y++)if(pow(y,Q)==y){
                check(raw[y]==base[y]+quadratic[y]+cubic[y]);outputs++;
                if(L%3==0&&Q<=64&&y){
                    U C=pow(y,M-1),irreducible=0;V sub;
                    for(U x=0;x<q;x++)if(pow(x,Q)==x)sub.push_back(x);
                    for(auto A:sub){
                        bool root=false;
                        for(auto x:sub)if((pow(x,3)^mult(A,pow(x,2))^mult(A^1,x)^C)==0){root=true;break;}
                        if(!root)irreducible++;
                    }
                    check(cubic[y]==3*irreducible);
                }
            }
            profiles++;
        }
    }
    std::cout<<"{\"checked_index_pairs\":"<<profiles<<",\"raw_derivatives\":"<<diff
             <<",\"ground_targets\":"<<outputs<<",\"strict_cubic_values\":"<<cubes<<"}\n";
}

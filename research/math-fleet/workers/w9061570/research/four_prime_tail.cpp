#define FOUR_PRIME_HELPERS_ONLY
#include "four_prime_square.cpp"

#include <map>

struct Cell {
    unsigned low,high,width,exponent;
    W base,place,expPlace;
};
int main(int argc,char**argv) {
    bool dry=argc>1 && std::string(argv[1])=="dry";
    unsigned limit=argc>2?std::stoul(argv[2]):17321;
    std::vector<bool> prime(limit+1,true);prime[0]=prime[1]=false;
    for(unsigned i=2;U(i)*i<=limit;++i)if(prime[i])for(unsigned j=i*i;j<=limit;j+=i)prime[j]=false;
    std::array<W,32> ten{1};for(unsigned j=1;j<ten.size();++j)ten[j]=ten[j-1]*10;
    const W high=W(1000000000000000ULL)*100000000000000ULL;
    std::map<unsigned,std::array<U,5>> stats;
    for(unsigned q=7;q<=limit;++q){
        if(!prime[q]) continue;
        unsigned l=digits(q);
        for(unsigned e=3;e<=11;++e) {
            W mw=powcap(q,e,U(1e15));if(mw>U(1e15))break;
            if(mw/q>=U(100000000)*e)continue;
            U m=mw;
            unsigned de=digits(e);
            W shift=ten[l+de];
            if(mw>=shift*1000000)continue;
            U inv=0;for(unsigned k=1;k<10;++k)if((W(k)*m+1)%10==0)inv=(W(k)*m+1)/10;
            assert(inv&&(W(10)*inv)%m==1);
            U coefficient=powmod(inv,l+de,m),suffix=q*ten[de]+e;
            U res=W((m-suffix%m)%m)*coefficient%m;
            auto &st=stats[e];++st[0];
            std::array<std::vector<Cell>,3> cells;
            for(unsigned i=0;i<3;++i)for(unsigned d=1;d<=l;++d){
                unsigned u=std::max<unsigned>(2,ten[d-1]),v=std::min<unsigned>(q-1,ten[d]-1);
                if(e%2==0 && i==0){if(d!=1)continue;u=2;v=2;}
                else if(i==0 || e%2)u=std::max(u,3U);
                while(u<=v && (!prime[u] || (u==5 && e%5!=0)))++u;
                while(u<=v && (!prime[v] || (v==5 && e%5!=0)))--v;
                if(u>v)continue;
                for(unsigned a=1;a<=30;++a) {
                    W bx=ten[digits(a)],upow=powcap(u,a,high);
                    if(upow>high)continue;
                    // Other two factors have decimal/number ratio at most 100.
                    if(upow>shift*10000*ten[d]*bx/mw)continue;
                    cells[i].push_back({u,v,d,a,upow,ten[d],bx});
                }
            }
            for(const auto&A:cells[0])for(const auto&B:cells[1]) {
                if(A.low>=B.high)continue;
                W left=shift*A.place*A.expPlace*B.place*B.expPlace;
                if(A.base>left*100/(B.base*mw))continue;
                for(const auto&C:cells[2]){
                    if(B.low>=C.high)continue;
                    W max=shift*A.place*A.expPlace*B.place*B.expPlace*C.place*C.expPlace/mw;
                    if(A.base>max/B.base || A.base*B.base>max/C.base)continue;
                    W lo=(A.low*A.expPlace+A.exponent)*B.place*B.expPlace*C.place;
                    W hi=((A.high*A.expPlace+A.exponent)+1)*B.place*B.expPlace*C.place;
                    U t0=W((res+m-C.exponent)%m)*powmod(inv,digits(C.exponent),m)%m;
                    W t=lo+(t0+m-U(lo%m))%m;
                    if(t>=hi)continue;
                    ++st[1];st[2]+=1+(hi-1-t)/m;
                    if(dry)continue;
                    for(;t<hi;t+=m){
                        unsigned s=t%C.place;
                        if(s<C.low || s>C.high || !prime[s])continue;
                        W prefix=t/C.place;
                        if(prefix%B.expPlace!=B.exponent)continue;
                        prefix/=B.expPlace;
                        unsigned r=prefix%B.place;
                        if(r<B.low||r>B.high||r>=s||!prime[r])continue;
                        prefix/=B.place;
                        if(prefix%A.expPlace!=A.exponent)continue;
                        unsigned p=prefix/A.expPlace;
                        if(p<A.low||p>A.high||p>=r||!prime[p])continue;
                        ++st[3];
                        W enc=t*C.expPlace+C.exponent,n=enc*shift+suffix;
                        assert(n%mw==0);
                        W remain=n/mw;
                        const unsigned ps[]{p,r,s},es[]{A.exponent,B.exponent,C.exponent};
                        bool ok=true;
                        for(unsigned j=0;j<3;++j){
                            W z=powcap(ps[j],es[j],remain);
                            if(z>remain||remain%z){ok=false;break;}
                            remain/=z;
                        }
                        if(ok&&remain==1){
                            ++st[4];
                            std::cout<<"MATCH "<<p<<" "<<A.exponent<<" "<<r<<" "<<B.exponent<<" "<<s<<" "<<C.exponent<<" "<<q<<" "<<e<<" "<<decimal(n)<<"\n"<<std::flush;
                        }
                    }
                }
            }
        }
    }
    for(auto &[e,v]:stats)std::cout<<"q_cap="<<limit<<" e="<<e<<" prime_q="<<v[0]<<" feasible_cells="<<v[1]<<" congruent_prefixes="<<v[2]<<" ordered_prime_parses="<<v[3]<<" exact_matches="<<v[4]<<" dry="<<dry<<"\n";
}

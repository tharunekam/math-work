#include "index_filter.hpp"
int main(int argc,char**argv){
    if(argc!=4)return 2;
    unsigned L=std::atoi(argv[1]),H=std::atoi(argv[2]),M=std::atoi(argv[3]);
    std::vector<bool> prime(M+1,true);prime[0]=prime[1]=false;
    for(unsigned i=2;i*i<=M;++i)if(prime[i])for(unsigned j=i*i;j<=M;j+=i)prime[j]=false;
    std::set<unsigned> mods{64,81,125,49,121,169,27,25,16,8,4,9};
    for(unsigned i=2;i<=M;++i)if(prime[i])mods.insert(i);
    std::vector<Filter> filters;
    for(unsigned p:mods){Filter f(p,L);if(!f.orbit.empty())filters.push_back(std::move(f));}
    std::vector<unsigned> count(H+1),g(H+1,L),first(H+1,L);
    std::vector<unsigned> xs(H);
    for(unsigned n=0;n<L;++n){
        std::iota(xs.begin(),xs.end(),1);std::size_t end=xs.size();
        for(const auto& f:filters){
            unsigned t=f.orbit[n%f.orbit.size()];std::size_t m=0;
            for(std::size_t i=0;i<end;++i){unsigned x=xs[i];if(f.accepts(t,x))xs[m++]=x;}
            end=m;
        }
        for(std::size_t i=0;i<end;++i){unsigned x=xs[i];++count[x];g[x]=std::gcd(g[x],n);first[x]=std::min(first[x],n);}
    }
    std::cout<<"{\"period\":"<<L<<",\"height\":"<<H<<",\"moduli\":[";
    for(std::size_t i=0;i<filters.size();++i){if(i)std::cout<<",";std::cout<<filters[i].m;}
    std::cout<<"],\"survivors\":[";bool sep=false;
    for(unsigned x=1;x<=H;++x)if(count[x]){
        if(sep)std::cout<<",";std::cout<<"["<<x<<","<<count[x]<<","<<g[x]<<","<<first[x]<<"]";sep=true;
    }
    std::cout<<"]}\n";
}

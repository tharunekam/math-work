#include "pyth_product_graph.hpp"
bool bucket(unsigned b,const std::vector<std::vector<unsigned>>& by,const std::vector<Direction>& ds,Stats& count){
    std::vector<End> ends;u64 expected=0;
    for(unsigned k=0;k<by.size();++k){
        unsigned z=k^b;if(z<k)continue;
        expected+=z==k?u64(by[k].size())*(by[k].size()+1)/2:u64(by[k].size())*by[z].size();
    }
    ends.reserve(2*expected);
    for(unsigned k=0;k<by.size();++k){unsigned z=k^b;if(z<k)continue;
        for(std::size_t i=0;i<by[k].size();++i){
            unsigned u=by[k][i];
            for(std::size_t j=(k==z?i:0);j<by[z].size();++j){
                unsigned v=by[z][j];u64 code=(u64(u)<<33)|(u64(v)<<1);
                ends.push_back({canonical(ds[u].loghash+ds[v].loghash),code});
                ends.push_back({canonical(ds[u].loghash-ds[v].loghash),code|1});
            }
        }
    }
    if(ends.size()!=2*expected)std::abort();count.edges+=expected;
    return analyse(ends,ds,count);
}
int main(int argc,char**argv){
    if(argc!=3)return 2;const int H=std::stoi(argv[1]),nb=std::stoi(argv[2]);
    if(H<2||H>30000||nb<1||(nb&(nb-1))||nb>65536)return 3;
    std::vector<unsigned> sp(2*H+1);for(int i=2;i<=2*H;++i)if(!sp[i])for(int j=i;j<=2*H;j+=i)if(!sp[j])sp[j]=i;
    std::vector<u64> log(2*H+1),cl(2*H+1);
    for(int i=2;i<=2*H;++i){log[i]=log[i/sp[i]]+mix(2*sp[i]);cl[i]=cl[i/sp[i]]^mix(2*sp[i]+1);}
    std::vector<Direction> directions;std::vector<std::vector<unsigned>> by(nb);
    for(int m=2;m<=H;++m)for(int n=1+(m%2);n<m;n+=2)if(std::gcd(m,n)==1){
        u64 a=u64(m-n)*(m+n),b=2ULL*m*n;
        u64 h=log[m-n]+log[m+n]-log[2]-log[m]-log[n];
        u64 c=cl[m-n]^cl[m+n]^cl[2]^cl[m]^cl[n];
        if(a<b){std::swap(a,b);h=-h;}by[c&(nb-1)].push_back(directions.size());
        directions.push_back({a,b,h,c});
    }
    Stats stats;
    for(int b=0;b<nb;++b){
        if(bucket(b,by,directions,stats))return 0;
        if((b+1)%16==0||b+1==nb)std::cout<<"progress "<<b+1<<" "<<stats.edges<<" "<<stats.near<<std::endl;
    }
    std::cout<<"summary "<<H<<" "<<nb<<" "<<directions.size()<<" "<<stats.edges<<" "<<stats.hash_ties<<" "
             <<stats.pruned_nodes<<" "<<stats.kept_edges<<" "<<stats.hash_collisions<<" "<<stats.near<<std::endl;
}

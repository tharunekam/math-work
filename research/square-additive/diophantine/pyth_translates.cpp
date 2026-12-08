// Find common four-element multiplicative translates in a reciprocal-closed finite set.
#include "pyth_product_graph.hpp"
#include <array>
#include <set>
#include <string>
using Shape=std::array<Rat,3>;
using Wide=__uint128_t;
Rat inverse(Rat p){return {p.second,p.first};}
Rat quotient(Rat p,Rat q){
    const u64 g=std::gcd(p.first,q.first),h=std::gcd(p.second,q.second);
    return {(p.first/g)*(q.second/h),(p.second/h)*(q.first/g)};
}
bool lessValue(Rat p,Rat q){return Wide(p.first)*q.second<Wide(q.first)*p.second;}
struct Translations {
    struct Observation{u64 hash;std::array<unsigned,5> direction;};
    std::vector<Observation> observations;
    std::vector<Rat> byId;
    std::unordered_map<u64,unsigned> ids;
    u64 edges=0,rich=0,probes=0,symmetric=0,near=0,distinct=0;
    bool found=false,triples=false;
    static u64 key(Rat p){return (p.first<<32)|p.second;}
    explicit Translations(const std::vector<Direction>& ds,bool useTriples):triples(useTriples){
        for(const auto& d:ds)for(auto r:{Rat{d.n,d.d},Rat{d.d,d.n}}){
            ids.emplace(key(r),byId.size());byId.push_back(r);
        }
    }
    static u64 hashRatio(Rat r){return mix(r.first)^mix(r.second+0x2383689ULL);}
    void list(bool includeAll){
        std::sort(observations.begin(),observations.end(),[](const Observation& a,const Observation& b){return a.hash<b.hash;});
        for(std::size_t i=0;i<observations.size();){
            std::size_t j=i+1;while(j<observations.size()&&observations[i].hash==observations[j].hash)++j;
            if(j-i==1&&!includeAll){++distinct;i=j;continue;}
            std::map<Shape,std::set<Rat>> scales;
            for(std::size_t r=i;r<j;++r){
                const auto& v=observations[r].direction;Rat x=byId[v[0]];
                const Shape shape={quotient(byId[v[1]],x),quotient(byId[v[2]],x),quotient(byId[v[3]],x)};
                auto& ss=scales[shape];ss.insert(x);ss.insert(byId[v[4]]);
            }
            distinct+=scales.size();
            for(const auto& [k,v]:scales){
                if(v.size()>=3)++near;
                if(v.size()>=4)found=true;
                if(includeAll||v.size()>=3){
                    std::cout<<(triples?"core":(v.size()>=4?"five":(v.size()==3?"near":"shape")));
                    print(k[0]);print(k[1]);if(!triples)print(k[2]);
                    for(auto z:v)print(z);
                    std::cout<<std::endl;
                }
            }
            i=j;
        }
    }
    void visit(Rat m,const std::vector<u64>& codes,const std::vector<Direction>& ds){
        if(m==Rat{1,1}||codes.size()<(triples?2u:3u))return;
        std::map<Rat,Rat> partners;
        for(u64 code:codes){
            const auto& a=ds[code>>33];const auto& b=ds[(code>>1)&0xffffffffULL];
            Rat p={a.n,a.d},q={b.n,b.d};
            if(!(code&1)){partners[inverse(p)]=q;partners[inverse(q)]=p;}
            else{
                if(lessValue(p,q))std::swap(p,q);
                partners[q]=p;partners[inverse(p)]=inverse(q);
            }
        }
        if(partners.size()<(triples?3u:5u))return;
        ++rich;std::vector<std::pair<Rat,Rat>> values(partners.begin(),partners.end());
        std::sort(values.begin(),values.end(),[](auto& x,auto& y){return lessValue(x.first,y.first);});
        std::vector<unsigned> first,second;
        for(auto [p,q]:values){first.push_back(ids.at(key(p)));second.push_back(ids.at(key(q)));}
        if(triples){
            for(unsigned i=0;i+2<values.size();++i)for(unsigned j=i+1;j+1<values.size();++j){
                const u64 h1=hashRatio(quotient(values[j].first,values[i].first));
                for(unsigned k=j+1;k<values.size();++k){
                    const u64 h=mix(h1)^hashRatio(quotient(values[k].first,values[i].first));
                    observations.push_back({h,{first[i],first[j],first[k],first[k],second[i]}});++probes;
                }
            }
            return;
        }
        for(unsigned i=0;i+3<values.size();++i){Rat x=values[i].first;
            for(unsigned j=i+1;j+2<values.size();++j){Rat r1=quotient(values[j].first,x);
                for(unsigned k=j+1;k+1<values.size();++k){Rat r2=quotient(values[k].first,x);
                    for(unsigned l=k+1;l<values.size();++l){
                        if(quotient(values[l].first,values[k].first)==r1){++symmetric;continue;}
                        Rat r3=quotient(values[l].first,x);
                        const u64 h=mix(mix(hashRatio(r1))^hashRatio(r2))^hashRatio(r3);
                        observations.push_back({h,{first[i],first[j],first[k],first[l],second[i]}});++probes;
                    }
                }
            }
        }
    }
    void bucket(std::vector<End>& ends,const std::vector<Direction>& ds){
        std::sort(ends.begin(),ends.end(),[](const End& a,const End& b){return a.key<b.key;});
        for(std::size_t i=0;i<ends.size();){
            std::size_t j=i+1;while(j<ends.size()&&ends[i].key==ends[j].key)++j;
            if(j-i>=(triples?2u:3u)){
                std::map<Rat,std::vector<u64>> exact;
                for(std::size_t t=i;t<j;++t)exact[endpoint(ends[t].code,ds)].push_back(ends[t].code);
                for(const auto& [m,codes]:exact)visit(m,codes,ds);
            }
            i=j;
        }
    }
};
void search(const std::vector<Direction>& ds,unsigned nb,bool listAll,bool reciprocal=false,bool triples=false){
    Stats orbit;
    Translations index(ds,triples);std::vector<std::vector<unsigned>> buckets(nb);
    for(unsigned i=0;i<ds.size();++i)buckets[ds[i].classhash&(nb-1)].push_back(i);
    for(unsigned b=0;b<nb;++b){
        std::vector<End> e;std::size_t total=0;
        for(unsigned i=0;i<nb;++i){unsigned j=i^b;if(i>j)continue;
            total+=i==j?buckets[i].size()*(buckets[i].size()+1)/2:buckets[i].size()*buckets[j].size();}
        e.reserve(2*total);
        for(unsigned i=0;i<nb;++i){unsigned j=i^b;if(i>j)continue;
            for(unsigned h=0;h<buckets[i].size();++h)for(unsigned k=i==j?h:0;k<buckets[j].size();++k){
                unsigned a=buckets[i][h],c=buckets[j][k];u64 code=(u64(a)<<33)|(u64(c)<<1);
                e.push_back({canonical(ds[a].loghash+ds[c].loghash),code});
                e.push_back({canonical(ds[a].loghash-ds[c].loghash),code|1});
            }
        }
        if(e.size()!=2*total)std::abort();index.edges+=total;index.bucket(e,ds);
        if(reciprocal&&analyse(e,ds,orbit)){std::cout<<"orbit_witness"<<std::endl;return;}

        if(index.found&&!listAll)break;
    }
    if(reciprocal)std::cout<<"reciprocal "<<orbit.pruned_nodes<<" "<<orbit.kept_edges<<" "<<orbit.near<<std::endl;
    index.list(listAll);
    std::cout<<"summary "<<ds.size()<<" "<<index.edges<<" "<<index.rich<<" "<<index.symmetric<<" "<<index.probes<<" "<<index.distinct<<" "<<index.near<<" "<<index.found<<std::endl;
}
int main(int argc,char**argv){
    if(argc<3||argc>4)return 2;std::vector<Direction> ds;
    bool triples=argc==4&&std::string(argv[3])=="--triples";if(argc==4&&!triples)return 2;
    if(std::string(argv[1])=="--abstract"){
        unsigned n,d;while(std::cin>>n>>d){
            if(n<=d||d==0||std::gcd(n,d)!=1||n>1000000000)return 3;
            ds.push_back({n,d,0,0});
        }
        search(ds,1,std::string(argv[2])=="all",false,triples);return 0;
    }
    if(std::string(argv[1])=="--directions"){
        const unsigned nb=std::stoul(argv[2]);if(!nb||(nb&(nb-1))||nb>65536)return 3;
        u64 n,d;std::set<Rat> seen;
        auto factor=[](u64 v){
            u64 lg=0,cl=0;
            for(u64 p=2;p<=v/p;p+=p==2?1:2)while(v%p==0){v/=p;lg+=mix(2*p);cl^=mix(2*p+1);}
            if(v>1){lg+=mix(2*v);cl^=mix(2*v+1);}
            return std::pair<u64,u64>(lg,cl);
        };
        while(std::cin>>n>>d){
            if(n<=d||d==0||n>2100000000ULL||std::gcd(n,d)!=1||!seen.emplace(n,d).second)return 4;
            auto [nl,nc]=factor(n);auto [dl,dc]=factor(d);ds.push_back({n,d,nl-dl,nc^dc});
        }
        search(ds,nb,false,!triples,triples);return 0;
    }
    const int h=std::stoi(argv[1]),nb=std::stoi(argv[2]);if(h<2||h>5000||nb<1||(nb&(nb-1))||nb>65536)return 4;
    std::vector<unsigned> sp(2*h+1);
    for(int p=2;p<=2*h;++p)if(!sp[p])for(int j=p;j<=2*h;j+=p)if(!sp[j])sp[j]=p;
    std::vector<u64> lg(2*h+1),cl(2*h+1);
    for(int i=2;i<=2*h;++i){lg[i]=lg[i/sp[i]]+mix(2*sp[i]);cl[i]=cl[i/sp[i]]^mix(2*sp[i]+1);}
    for(int m=2;m<=h;++m)for(int n=1+(m%2);n<m;n+=2)if(std::gcd(m,n)==1){
        u64 a=u64(m-n)*(m+n),b=2ULL*m*n,log=lg[m-n]+lg[m+n]-lg[2]-lg[m]-lg[n];
        if(a<b){std::swap(a,b);log=-log;}
        ds.push_back({a,b,log,cl[m-n]^cl[m+n]^cl[2]^cl[m]^cl[n]});
    }
    search(ds,nb,false,false,triples);
}

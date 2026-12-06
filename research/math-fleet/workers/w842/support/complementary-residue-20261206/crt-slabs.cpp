// Exact complementary-residue CRT audit for the W842 affine-plane slab lemma.
// This variant requires joint coverage of positive gaps, not every residue of each modulus.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using U=uint64_t;
static constexpr U K=626, START=56063258;
static const std::vector<unsigned> A={631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787};
bool prime(U n){if(n<2)return false;if(n%2==0)return n==2;for(U d=3;d<=n/d;d+=2)if(n%d==0)return false;return true;}
std::vector<unsigned> primes(){std::vector<unsigned> p;for(unsigned i=2;i<=A.back();i++)if(prime(i))p.push_back(i);return p;}
U q_for(U e){U q=(e-3)/(A.back()+1);while(!prime(q))--q;return q;}
U inverse(U a,U p){for(U i=1;i<p;++i)if(a*i%p==1)return i;assert(false);return 0;}
struct Row{U e,q,z;};
struct Bad{unsigned p;std::vector<uint8_t> flag;std::vector<unsigned> list;};
std::vector<Bad> bad_sets(Row row,bool alternate){
    U u=row.e-row.q-2;assert(prime(row.q)&&row.z>=u&&row.z+2<=row.e);
    assert(A.back()*row.q<u&&row.q*row.q>=row.e&&(A.front()-1)*u>(K-1)*row.e);
    U w=row.z-u+1;std::vector<Bad> out;
    for(auto p:A){assert(prime(p)&&p>K);out.push_back({p,std::vector<uint8_t>(p,1),{}});}
    auto pp=primes();
    if(!alternate){
        std::vector<uint8_t> ok(w,1);
        for(auto p:pp)for(U i=(p-u%p)%p;i<w;i+=p)ok[i]=0;
        for(U i=0;i<w;++i)if(ok[i])for(auto& b:out)b.flag[(b.p-(u+i)%b.p)%b.p]=0;
    } else {
        U first=u+(u%2==0),size=first>row.z?0:(row.z-first)/2+1;
        std::vector<uint8_t> ok(size,1);
        for(auto p:pp)if(p!=2){U delta=(p-first%p)%p;if(delta%2)delta+=p;for(U i=delta/2;i<size;i+=p)ok[i]=0;}
        for(U i=0;i<size;++i)if(ok[i])for(auto& b:out)b.flag[(b.p-(first+2*i)%b.p)%b.p]=0;
    }
    for(auto& b:out){assert(b.flag[0]);for(unsigned r=0;r<b.p;++r)if(b.flag[r])b.list.push_back(r);}
    std::sort(out.begin(),out.end(),[](const Bad& x,const Bad& y){if(x.list.size()!=y.list.size())return x.list.size()<y.list.size();return x.p<y.p;});
    return out;
}
struct Check{U first_failure=0, candidates=0;};
Check check(Row row,bool alternate){
    auto b=bad_sets(row,alternate);U limit=(K-1)*row.e;Check result;
    // The independently replayed algorithm uses the next-best three moduli when
    // available, and the symmetric CRT expression instead of sequential lifting.
    if(alternate)std::rotate(b.begin(),b.begin()+1,b.end());
    U p=b[0].p,q=b[1].p,r=b[2].p,pq=p*q,P=pq*r;
    U inv12=inverse(p%q,q),inv3=inverse(pq%r,r);
    U e1=q*r*inverse((q*r)%p,p),e2=p*r*inverse((p*r)%q,q),e3=pq*inv3;
    for(U x:b[0].list)for(U y:b[1].list){
        U xy=x+p*((y+q-x%q)%q*inv12%q);
        for(U z:b[2].list){
            U g0=alternate?(x*e1+y*e2+z*e3)%P:xy+pq*((z+r-xy%r)%r*inv3%r);
            for(U g=g0?g0:P;g<=limit;g+=P){
                ++result.candidates;bool all=true;
                for(size_t i=3;i<b.size();++i)if(!b[i].flag[g%b[i].p]){all=false;break;}
                if(all){result.first_failure=g;return result;}
            }
        }
    }
    return result;
}
int main(int argc,char**argv){
    std::string mode=argc>1?argv[1]:"pilot";
    if(mode=="pilot"){
        for(U e:{START,40000000UL,30000000UL,20000000UL,15000000UL,10000000UL}){
            U q=q_for(e),u=e-q-2;Row row{e,q,u+q*3/4};
            auto t=std::chrono::steady_clock::now();auto c=check(row,false);
            std::cout<<e<<" "<<q<<" "<<row.z<<" candidates "<<c.candidates<<" failure "<<c.first_failure<<" ms "<<std::chrono::duration<double,std::milli>(std::chrono::steady_clock::now()-t).count()<<std::endl;
        }return 0;
    }
    if(mode=="generate"){
        U lower=std::stoull(argv[2]);std::ofstream out(argv[3]);out<<"e,q,z,candidates\n";
        U e=START,n=0,checked=0;
        while(e>=lower){
            U q=q_for(e),u=e-q-2;Row row{e,q,u+(e>=20000000?q/2:q*3/4)};Check c;
            for(;;){c=check(row,false);if(!c.first_failure)break;if(row.z>=e-2){std::cerr<<"failed at "<<e<<" gap "<<c.first_failure<<"\n";return 1;}row.z=std::min(e-2,row.z+std::max<U>(1,q/16));}
            out<<e<<','<<q<<','<<row.z<<','<<c.candidates<<'\n';++n;checked+=c.candidates;e=row.z+1;
            if(n%250==0){out.flush();std::cerr<<"slabs "<<n<<" next "<<e<<" checked "<<checked<<"\n";}
        }
        std::cout<<"covered "<<e+1<<".."<<START<<", slabs "<<n<<", checked "<<checked<<"\n";return 0;
    }
    if(mode=="verify"){
        std::ifstream in(argv[2]);std::string line;std::getline(in,line);bool counted=line=="e,q,z,candidates";assert(counted||line=="e,q,z");
        U e=START,n=0,checked=0;while(std::getline(in,line)){std::replace(line.begin(),line.end(),',',' ');std::istringstream ss(line);Row row;U original;assert(bool(ss>>row.e>>row.q>>row.z));if(counted)assert(bool(ss>>original));assert(row.e==e);auto c=check(row,true);assert(!c.first_failure);++n;checked+=c.candidates;e=row.z+1;}
        assert(n>0);std::cout<<"independently covered "<<e+1<<".."<<START<<", slabs "<<n<<", checked "<<checked<<"\n";return 0;
    }
    return 2;
}

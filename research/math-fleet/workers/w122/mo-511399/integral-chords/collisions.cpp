// A necessary square-class test for three distinct collinear positive inputs.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using U=std::uint64_t;
U tag(U n){n+=0x9e3779b97f4a7c15ULL;n=(n^(n>>30))*0xbf58476d1ce4e5b9ULL;n=(n^(n>>27))*0x94d049bb133111ebULL;return n^(n>>31);}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 unsigned B=std::stoul(argv[1]),X=std::stoul(argv[2]);
 if(!B || X<3 || U(B)*X>20000000)return 2;
 unsigned N=B*X+1;std::vector<unsigned> prime(N+1);
 std::vector<U> fp(N+1);
 for(unsigned p=2;p<=N;++p)if(!prime[p])for(unsigned j=p;j<=N;j+=p)if(!prime[j])prime[j]=p;
 for(unsigned j=2;j<=N;++j)fp[j]=fp[j/prime[j]]^tag(prime[j]);
 unsigned capacity=1;while(capacity<2*B)capacity*=2;
 std::vector<unsigned> stamp(capacity),head(capacity),next(B+1);
 std::vector<U> keys(capacity),partial(B+1);
 U total=0;unsigned row=0;
 for(unsigned u=1;u<X;++u)for(unsigned v=u+1;v<X;++v){
  for(unsigned a=1;a<=B;++a)partial[a]=fp[a]^fp[a*u+1]^fp[a*v+1];
  for(unsigned w=v+1;w<=X;++w){
   ++row;
   for(unsigned b=1;b<=B;++b){
    U sig=partial[b]^fp[b*w+1];unsigned slot=unsigned(sig)&(capacity-1);
    while(stamp[slot]==row && keys[slot]!=sig)slot=(slot+1)&(capacity-1);
    if(stamp[slot]!=row){stamp[slot]=row;keys[slot]=sig;head[slot]=0;}
    for(unsigned a=head[slot];a;a=next[a]){
     std::cout<<u<<' '<<v<<' '<<w<<' '<<a<<' '<<b<<'\n';++total;
    }
    next[b]=head[slot];head[slot]=b;
   }
  }
 }
 std::cerr<<"input_triples "<<row<<" lower_coefficient_bound "<<B<<" hash_matches "<<total<<"\n";
}

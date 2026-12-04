#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=uint32_t; using W=uint64_t;
struct Prime{U p;std::vector<unsigned char> nr;std::vector<U> rem;};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 std::ifstream f(argv[1]);std::vector<mpz_class> A;std::vector<bool> old;mpz_class v;int flag;
 while(f>>v>>flag){if(v<=0||(!A.empty()&&v<=A.back())||(flag!=0&&flag!=1))return 2;A.push_back(v);old.push_back(flag);}
 const U N=A.size();if(N>5000||A[0]!=1||!old[0])return 3;
 std::vector<Prime> pp;
 for(U p=50021;pp.size()<64;p+=2){bool prime=true;for(U i=3;i*i<=p;i+=2)if(p%i==0){prime=false;break;}if(!prime)continue;Prime s{p,std::vector<unsigned char>(p,1),{}};for(U i=0;i<p;i++)s.nr[W(i)*i%p]=0;for(const auto&n:A)s.rem.push_back(mpz_fdiv_ui(n.get_mpz_t(),p));pp.push_back(std::move(s));}
 std::unordered_map<W,std::vector<U>> hits;
 std::vector<U> label(N),next(N);std::vector<mpz_class> vals(N);std::vector<int> bucket(65536);
 W tested=0,exact=0;mpz_class a12,a123;U least=32;
 for(U j=0;j<N;j++){U used=0;std::fill(label.begin(),label.end(),0);
   for(const auto&s:pp){U xp=s.rem[j];bool ok=true;for(U ap:s.rem)if((W(ap)*xp+1)%s.p==0){ok=false;break;}if(!ok)continue;
     for(U i=0;i<N;i++)label[i]|=U(s.nr[(W(s.rem[i])*xp+1)%s.p])<<used;
     if(++used==32)break;}
   if(!used)return 4;least=std::min(least,used);
   std::fill(bucket.begin(),bucket.end(),-1);
   for(U i=0;i<N;i++){U m=label[i]&65535;next[i]=bucket[m];bucket[m]=i;vals[i]=A[i]*A[j]+1;}
   for(U i=1;i+1<N;i++){
     U seek=label[0]^label[i];
     for(int h=bucket[seek&65535];h>int(i);h=int(next[h])){
       if((old[i]&&old[h]&&old[j])||label[h]!=seek)continue;
       tested++;a12=vals[0]*vals[i];a123=a12*vals[h];if(!mpz_perfect_square_p(a123.get_mpz_t()))continue;
       hits[W(i)*N+h].push_back(j);exact++;
     }
   }
 }
 U kept=0;
 for(const auto&kv:hits){U i=kv.first/N,h=kv.first%N;
   if(kv.second.size()<2&&!(old[i]&&old[h]))continue;
   std::cout<<A[i]<<'\t'<<A[h]<<'\t'<<kv.second.size();for(U j:kv.second)std::cout<<'\t'<<A[j];std::cout<<'\n';kept++;}
 std::cerr<<"pool="<<N<<" minimum_filters="<<least<<" exact_tests="<<tested<<" verified_incidences="<<exact<<" coefficient_pairs="<<hits.size()<<" retained="<<kept<<'\n';
}

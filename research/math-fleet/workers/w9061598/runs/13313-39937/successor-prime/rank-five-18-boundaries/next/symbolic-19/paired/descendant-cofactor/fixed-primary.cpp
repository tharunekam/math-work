#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=uint64_t;
using Z=mpz_class;
Z powz(U b,unsigned e){Z v;mpz_ui_pow_ui(v.get_mpz_t(),static_cast<unsigned long>(b),e);return v;}
unsigned ppow(unsigned x,unsigned e,unsigned p){unsigned long long v=1;while(e){if(e&1U)v=v*x%p;x=static_cast<unsigned>(static_cast<U>(x)*x%p);e>>=1;}return static_cast<unsigned>(v);}
struct Root{unsigned p,w;};
std::vector<unsigned> primes(){std::vector<bool> composite(8192);std::vector<unsigned> out;for(unsigned p=2;p<=8191;p++){if(composite[p])continue;out.push_back(p);for(unsigned k=p*p;k<=8191;k+=p)composite[k]=true;}return out;}
void add(std::vector<Root>& roots,U a,U b,unsigned p){
 const unsigned step=a%p,offset=b%p;
 if(!step){if(!offset)throw std::runtime_error("constant prime factor");return;}
 const unsigned w=static_cast<unsigned>(static_cast<U>((p-offset)%p)*ppow(step,p-2,p)%p);
 for(auto it=roots.rbegin();it!=roots.rend()&&it->p==p;++it)if(it->w==w)return;
 roots.push_back({p,w});
}
int main(int argc,char**argv){if(argc!=4||sizeof(unsigned long)<8)return 2;const unsigned part=std::stoul(argv[2]),parts=std::stoul(argv[3]);if(part>=parts||parts==0)return 2;
 const Z C=(powz(2,3328)+1)/((powz(2,256)+1)*13313*39937), fixed=(powz(1238926361552897ULL,8)+1)/2;const auto ps=primes();
 std::ifstream in(argv[1]);unsigned j,d;U low,high,total=0;int count=0;const U span=1U<<20;std::vector<unsigned char> blocked(span);
 while(in>>j>>d>>low>>high){const U len=high-low+1,start=low+len*part/parts,stop=low+len*(part+1)/parts;std::vector<Root> roots;
  for(const auto p:ps){add(roots,39936,13313,p);add(roots,U(j)*39936,U(j)*13313-1,p);add(roots,U(d)*j*39936,U(d)*(U(j)*13313-1)-1,p);}
  U divisions=0,rHits=0,common=0;for(U a=start;a<stop;a+=span){const U size=std::min(span,stop-a);std::fill_n(blocked.begin(),size,0);
   for(const auto& v:roots){const unsigned residue=a%v.p;for(U x=(v.w+v.p-residue)%v.p;x<size;x+=v.p)blocked[x]=1;}
   for(U i=0;i<size;i++)if(!blocked[i]){const U k=a+i,r=13313+39936*k;divisions++;if(mpz_divisible_ui_p(C.get_mpz_t(),static_cast<unsigned long>(r))){
     rHits++;const Z q=Z(static_cast<unsigned long>(r))*j-1,Q=q*d-1;if(mpz_divisible_p(fixed.get_mpz_t(),Q.get_mpz_t())){common++;std::cerr<<"MATCH "<<k<<' '<<r<<' '<<q<<' '<<Q<<'\n';}}}
  }
  std::cout<<"{\"range\":"<<count<<",\"j\":"<<j<<",\"d\":"<<d<<",\"first\":"<<start<<",\"stop\":"<<stop<<",\"parameters\":"<<(stop-start)<<",\"directDivisions\":"<<divisions<<",\"rDivisors\":"<<rHits<<",\"common\":"<<common<<"}"<<std::endl;
  if(common)return 3;total+=stop-start;count++;
 }
 if(count!=10||total==0)return 4;
}

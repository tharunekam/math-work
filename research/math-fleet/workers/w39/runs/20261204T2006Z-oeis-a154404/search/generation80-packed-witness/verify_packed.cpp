// Independent W39 g80 verifier: reconstruct exact Fibonacci/Catalan values,
// use linear base-prime sieve and odd segmented composite flags; exact trial division outside.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using U=uint64_t; using W=__uint128_t;
int main(int argc,char**argv){
 assert(argc==4); U lo=std::stoull(argv[1]), N=std::stoull(argv[2]), hi=lo+N-1;assert(N&&lo>1000003&&hi<100000000000000000ULL);
 std::vector<U> f(2,1);f[0]=0;while(f.back()<=hi)f.push_back(f[f.size()-1]+f[f.size()-2]);
 std::vector<U> c{1};for(U t=1;c.back()<=hi;++t){W v=1;for(U j=1;j<=t;++j)v=v*(t+j)/j;c.push_back(v/(t+1));}
 U lim=0;while((lim+1)*(lim+1)<=hi)++lim;std::vector<unsigned> lp(lim+1),ps;
 for(unsigned i=2;i<=lim;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>lim)break;lp[p*i]=p;}}
 U left=(lo-1000000)|1,right=hi-2;std::vector<bool> composite((right-left)/2+1);
 for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);if(v>right)continue;for(U j=(v-left)/2;j<composite.size();j+=p)composite[j]=true;}
 FILE*fp=fopen(argv[3],"rb");assert(fp);std::vector<unsigned char> buf(2*N);assert(fread(buf.data(),1,buf.size(),fp)==buf.size()&&fgetc(fp)==EOF);fclose(fp);
 U inside=0,outside=0,trial=0,least=hi;
 for(U i=0;i<N;++i){unsigned s=buf[2*i+1],t=buf[2*i];U n=lo+i;assert(s>=2&&s<f.size()&&t>=1&&t<c.size()&&s<=n+1&&t<=n);assert(W(f[s])+c[t]+3<=n);U p=n-f[s]-c[t];assert(p>=3&&(p&1));
  if(left<=p&&p<=right){assert(!composite[(p-left)/2]);++inside;}else{++outside;for(U q:ps){if(q*q>p)break;++trial;assert(p%q!=0);}}
  least=std::min(least,p);
 }
 std::cout<<"verified "<<lo<<" "<<hi<<" "<<N<<" segment "<<inside<<" outside "<<outside<<" trial "<<trial<<" min_prime "<<least<<"\n";
}

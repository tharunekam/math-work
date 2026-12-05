#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using U=uint64_t;
using M=__uint128_t;
struct Profile{U red,lowblock,highblock;};
U bit(int i){return U(1)<<i;}
std::vector<U> shortrows;
std::vector<M> longrows;
std::vector<Profile> pro[6];
Profile profile(U red){
 U low=0,high=0;
 for(U p=red;p;p&=p-1)for(U q=p&(p-1);q;q&=q-1){
  int a=__builtin_ctzll(p),b=__builtin_ctzll(q);
  int t=2*b-a-51;if(t>=0&&t<51)high|=bit(t);
  t=51+2*a-b;if(t>=0&&t<51)low|=bit(t);
 }
 return {red,low,high};
}
void choose(U red,U allowed,int size,int remaining){
 if(!remaining){
  for(U row:shortrows)if(!(row&red))return;
  pro[size].push_back(profile(red));return;
 }
 while(__builtin_popcountll(allowed)>=remaining){
  int j=__builtin_ctzll(allowed);U chosen=bit(j);allowed^=chosen;U next=allowed;
  for(U p=red;p;p&=p-1){int i=__builtin_ctzll(p),x=2*j-i;if(x<51)next&=~bit(x);}
  choose(red|chosen,next,size,remaining-1);
 }
}
int main(){
 for(int d=1;16*d<102;d++)for(int a=0;a+16*d<102;++a){
  M mask=0;for(int j=0;j<17;++j)mask|=M(1)<<(a+j*d);
  if(a+16*d<51)shortrows.push_back((U)mask);
  if(a<51&&a+16*d>=51)longrows.push_back(mask);
 }
 for(int k:{3,4,5}){choose(0,bit(51)-1,k,k);printf("51 length, %d red: %zu\n",k,pro[k].size());}fflush(stdout);
 FILE*f=fopen("exact102-halfjoin.txt","w");int total=0;
 for(int k:{3,4,5}){int count=0;
  for(Profile a:pro[k])for(Profile b:pro[8-k]){
   if((a.highblock&b.red)||(a.red&b.lowblock)) continue;
   M m=M(a.red)|(M(b.red)<<51);bool ok=true;for(M row:longrows)if(!(row&m)){ok=false;break;}if(!ok)continue;
   ++count;for(int i=0;i<102;i++)if((m>>i)&1)fprintf(f,"%d ",i);fputc('\n',f);
  }
  printf("%d+%d: %d\n",k,8-k,count);fflush(stdout);total+=count;
 }
 fclose(f);printf("102 cell exact8: %d\n",total);
}

#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
using M=__uint128_t;
int n,cap;std::vector<M> rows;unsigned long long count=0,nodes=0;M support=0,common=~M(0);std::vector<M> values;
M bit(int p){return M(1)<<p;}
int index(M x){auto lo=(unsigned long long)x;return lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(x>>64));}
int pop(M x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
void visit(M red,M allowed,int k){
 ++nodes; M avail=0;int best=128;
 for(M r:rows)if(!(r&red)){M x=r&allowed;int s=pop(x);if(s<best){best=s;avail=x;if(!s)return;}}
 if(best==128){if(k!=0){printf("found nonminimal size %d (unsupported exact enumeration)\n",cap-k);exit(2);}++count;support|=red;common&=red;values.push_back(red);return;}
 if(!k)return;
 while(avail){int a=index(avail);M ra=bit(a);avail^=ra;allowed^=ra;M next=allowed;
  for(M existing=red;existing;){int b=index(existing);existing^=bit(b);int c=2*a-b;if(0<=c&&c<n)next&=~bit(c);c=2*b-a;if(0<=c&&c<n)next&=~bit(c);if((a+b)%2==0)next&=~bit((a+b)/2);}
  visit(red|ra,next,k-1);
 }
}
int main(int argc,char**argv){n=atoi(argv[1]);cap=atoi(argv[2]);for(int d=1;16*d<n;++d)for(int a=0;a+16*d<n;++a){M r=0;for(int j=0;j<17;++j)r|=bit(a+j*d);rows.push_back(r);}visit(0,bit(n)-1,cap);
 printf("%d %d: %llu witnesses, %llu nodes, absent =",n,cap,count,nodes);for(int p=0;p<n;++p)if(!(bit(p)&support))printf(" %d",p);printf(", forced =");for(int p=0;p<n;++p)if(bit(p)&common)printf(" %d",p);puts("");
 if(argc>3){FILE* f=fopen(argv[3],"w");for(M red:values){for(int p=0;p<n;p++)if(red&bit(p))fprintf(f,"%d ",p);fputc('\n',f);}fclose(f);}
}

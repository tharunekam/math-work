#include <array>
#include <algorithm>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using U=uint64_t;
struct M {
 U a=0,b=0,c=0;
 explicit operator bool() const {return a||b||c;}
 int count() const{return __builtin_popcountll(a)+__builtin_popcountll(b)+__builtin_popcountll(c);}
 int first() const{return a?__builtin_ctzll(a):(b?64+__builtin_ctzll(b):128+__builtin_ctzll(c));}
 M operator|(M o)const{return {a|o.a,b|o.b,c|o.c};}
 M operator&(M o)const{return {a&o.a,b&o.b,c&o.c};}
 M operator~()const{return {~a,~b,~c};}
 void add(int i){if(i<64)a|=U(1)<<i;else if(i<128)b|=U(1)<<(i-64);else c|=U(1)<<(i-128);}
};
std::vector<M> rows;std::vector<int> red;
M forbidden[192][192];unsigned long long nodes=0;
bool search(M chosen,M allowed,int room){
 ++nodes;
 int best=18, lower=0;M target,used;
 for(const auto& row:rows)if(!(row&chosen)){
  auto avail=row&allowed;int sz=avail.count();if(!sz)return false;
  if(sz<best){best=sz;target=avail;}
  if(!(used&avail)){used=used|avail;if(++lower>room)return false;}
 }
 if(best==18)return true;
 while(target){int a=target.first();M b;b.add(a);target=target&~b;allowed=allowed&~b;auto next=allowed;for(int s:red)next=next&~forbidden[s][a];red.push_back(a);if(search(chosen|b,next,room-1))return true;red.pop_back();}
 return false;
}
int main(int argc,char**argv){if(argc<3)return 1;int n=std::atoi(argv[1]),room=std::atoi(argv[2]);if(n>192)return 2;M allowed;
 for(int i=0;i<n;i++)allowed.add(i);
 for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){auto &m=forbidden[i][j];for(int k:{2*i-j,2*j-i})if(k>=0&&k<n)m.add(k);if((i+j)%2==0)m.add((i+j)/2);}
 for(int d=1;16*d<n;d++)for(int a=0;a+16*d<n;a++){M m;for(int t=0;t<17;t++)m.add(a+t*d);rows.push_back(m);}
 for(int arg=3;arg<argc;arg++){int i=std::atoi(argv[arg]);if(i<0||i>=n)return 3;M b;b.add(i);allowed=allowed&~b;}
 bool sat=search({},allowed,room);printf("%d %d %s %llu",n,room,sat?"SAT":"UNSAT",nodes);for(int a:red)printf(" %d",a);puts("");
}

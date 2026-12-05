#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using M=__uint128_t;
int width,goal;
unsigned long long nodes=0;
M forbid[128][128]{};
M bit(int i) { return M(1)<<i; }
int count(M x) { return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int index(M x) { return (unsigned long long)x?__builtin_ctzll((unsigned long long)x):64+__builtin_ctzll((unsigned long long)(x>>64));}
std::vector<M> rows;
std::vector<int> red;
bool visit(M selected,M allowed,int room) {
 ++nodes;
 int score=18,lower=0; M used=0,best=0;
 for(M s:rows) if(!(s&selected)) {
  M candidates=s&allowed;
  int size=count(candidates);
  if(!size) return false;
  if(size<score) {score=size;best=candidates;}
  if(!room)return false;
 }
 if(!best) return true;
 while(best) {
  int j=index(best);M one=bit(j);
  best^=one;allowed&=~one;
  M next=allowed;
  for(int i:red) next &=~forbid[i][j];
  red.push_back(j);
  if(visit(selected|one,next,room-1))return true;
  red.pop_back();
 }
 return false;
}
int main(int argc,char**argv) {
 width=atoi(argv[1]);goal=atoi(argv[2]);
 for(int i=0;i<width;i++) for(int j=0;j<width;j++) if(i!=j){
  for(int k:{2*i-j,2*j-i}) if(k>=0 && k<width) forbid[i][j]|=bit(k);
  if((i+j)%2==0)forbid[i][j]|=bit((i+j)/2);
 }
 for(int d=1;16*d<width;d++)for(int a=0;a+16*d<width;a++) {
  M row=0;for(int t=0;t<17;t++)row|=bit(a+t*d);
  rows.push_back(row);
 }
 M back=bit(51)-1;unsigned total=0;int seen=0;
 for(int a=0;a<17;a++)for(int b=17;b<34;b++)for(int c=34;c<51;c++){
  if(a+c==2*b)continue;
  M sel=bit(a)|bit(b)|bit(c);bool valid=true;
  for(M row:rows)if((row&back)==row&&!(row&sel))valid=false;
  if(!valid)continue;
  seen++;
  M allowed=(bit(width)-1)&~back&~(forbid[a][b]|forbid[a][c]|forbid[b][c]);
  red={a,b,c};nodes=0;
  bool ok=visit(sel,allowed,4);
  std::cout<<a<<" "<<b<<" "<<c<<" "<<nodes<<" "<<(ok?"SAT":"UNSAT")<<std::endl;
  total+=nodes;
 }
 std::cout<<"patterns="<<seen<<" total="<<total<<std::endl;
}

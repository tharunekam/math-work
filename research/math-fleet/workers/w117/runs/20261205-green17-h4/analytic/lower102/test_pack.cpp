#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
using M=__uint128_t;
constexpr int width=102;
struct Row{M cells; int id;};
std::vector<Row> rows;
M forbid[width][width]{};
M bit(int i){return M(1)<<i;}
int count(M m){return __builtin_popcountll((unsigned long long)m)+__builtin_popcountll((unsigned long long)(m>>64));}
std::vector<int> tuple,wit;
int bad=0,good=0, emptyRow=0;
bool sub(const std::vector<Row>&v,M used,int j,int k){
 if(!k)return true;
 if(j+k>(int)v.size())return false;
 for(int i=j;i+k<=(int)v.size();i++)if(!(v[i].cells&used)){
   wit.push_back(v[i].id);
   if(sub(v,used|v[i].cells,i+1,k-1))return true;
   wit.pop_back();
 }
 return false;
}
void go(int blocks, M reds, M notRed,int s,int need){
 if(s<blocks){
  for(int j=17*s;j<17*(s+1);j++)if(!(bit(j)&notRed)){
   M b=notRed; for(int k:tuple)b|=forbid[k][j];
   tuple.push_back(j);go(blocks,reds|bit(j),b,s+1,need);tuple.pop_back();
  }
  return;
 }
 std::vector<Row> v;
 for(auto r:rows)if(!(r.cells&reds)){
  auto avail=r.cells&~notRed;
  if(!avail){emptyRow++;return;}
  v.push_back({avail,r.id});
 }
 std::stable_sort(v.begin(),v.end(),[](auto a,auto b){return count(a.cells)<count(b.cells);});
 wit.clear();
 if(!sub(v,0,0,need)){
  if(bad<8){std::cerr<<"missing";for(int i:tuple)std::cerr<<" "<<i;std::cerr<<std::endl;}
  bad++;
 }else good++;
}
int main(int argc,char**argv){
 int b=atoi(argv[1]);
 for(int j=0;j<width;j++)for(int i=0;i<width;i++)if(i!=j){
  for(int k:{2*i-j,2*j-i}) if(k>=0&&k<width)forbid[i][j]|=bit(k);
  if((i+j)%2==0)forbid[i][j]|=bit((i+j)/2);
 }
 for(int d=1;16*d<width;d++)for(int a=0;a+16*d<width;a++) {
  M row=0;for(int t=0;t<17;t++)row|=bit(a+t*d);
  rows.push_back({row,(int)rows.size()});
 }
 go(b,0,0,0,8-b);
 std::cout<<"blocks="<<b<<" packed="<<good<<" empty="<<emptyRow<<" failed="<<bad<<std::endl;
}

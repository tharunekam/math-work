#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
int clique(const vector<int>&a,int candidates,int need){
 if(!need)return true;
 while(popcount(unsigned(candidates))>=need){
   int v=countr_zero(unsigned(candidates));candidates&=candidates-1;
   if(clique(a,candidates&a[v],need-1))return true;
 }
 return false;
}
bool five(const vector<int>&a,int left,int k){
 if(!left||popcount(unsigned(left))<=k)return true;
 if(!k)return false;
 int v=countr_zero(unsigned(left));
 int available=(left&~(1<<v))&~a[v];
 for(int s=available;;s=(s-1)&available){
   bool independent=true;
   for(int z=s;z;z&=z-1)if(a[countr_zero(unsigned(z))]&s){independent=false;break;}
   if(independent&&five(a,left^(1<<v)^s,k-1))return true;
   if(s==0)break;
 }return false;
}

int main(int argc,char**argv){
 int r=stoi(argv[1]);int64_t n=0,noClique=0,minim=0,sub12=0,only13=0;string line;
 while(getline(cin,line)){
  replace(line.begin(),line.end(),',',' ');istringstream input(line);vector<int>m(r),a(r);
  for(int &v:m)input>>v;
  for(int j=0;j<r;j++)for(int i=0;i<j;i++)if(m[i]&m[j]){a[i]|=1<<j;a[j]|=1<<i;}
  int all=(1<<r)-1;if(clique(a,all,6)){n++;continue;}noClique++;
  assert(!five(a,all,5));bool nontrivial=false,small=false;
  for(int set=all-1;set;--set){
   if(popcount(unsigned(set))<6)continue;
   int used=0;vector<int>bs;
   for(int t=set;t;t&=t-1){int k=countr_zero(unsigned(t));used|=m[k];bs.push_back(m[k]);}
   if(small||((used==8191)&&nontrivial))continue;
   if(!five(a,set,5)){nontrivial=true;if(used!=8191){small=true;}}
  }
  if(!nontrivial)minim++;else if(small)sub12++;else only13++;
  cout<<n<<' '<<(nontrivial?(small?"smaller_support":"full_core"):"minimal_full")<<' ';
  for(int x:m)cout<<x<<',';cout<<'\n';n++;
 }
 cerr<<"rank="<<r<<" tested="<<n<<" noSixClique="<<noClique<<" minimal_full="<<minim<<" has_smaller_support_hard_core="<<sub12<<" proper_hard_core_full_only="<<only13<<'\n';
}

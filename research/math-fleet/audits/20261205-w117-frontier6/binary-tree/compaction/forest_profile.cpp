#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <unordered_map>
#include <vector>
struct Key { uint32_t split,red,blue; bool operator==(const Key&) const=default; };
struct Hash { size_t operator()(Key k)const noexcept {
  uint64_t h=k.split;
  h=(h^k.red)*11400714819323198485ull;return (h^k.blue)*1099511628211ull;
}};
int main() {
 std::unordered_map<Key,uint32_t,Hash> intern;
 std::vector<uint32_t> stack;
 std::vector<uint32_t> depth{0},count{0};
 std::vector<uint64_t> at{0};
 int lo,hi; uint64_t ops=0,leaves=0;
 while((lo=std::getchar())!=EOF){
  hi=std::getchar(); if(hi==EOF)return 2;
  uint32_t s=lo+(hi<<8);++ops;
  if(!s){++leaves;stack.push_back(0);continue;}
  if(s>278||stack.size()<2)return 3;
  uint32_t blue=stack.back();stack.pop_back();uint32_t red=stack.back();stack.pop_back();
  uint32_t n=intern.size()+1;
  auto p=intern.try_emplace({s,red,blue},n);uint32_t id=p.first->second;
  if(p.second){depth.push_back(1+std::max(depth[red],depth[blue]));count.push_back(0);}
  if(at.size()<=depth[id])at.resize(depth[id]+1);
  at[depth[id]]++;count[id]++;stack.push_back(id);
 }
 if(stack.size()!=1||2*leaves!=ops+1)return 4;
 std::cout<<"{\"ops\":"<<ops<<",\"leaves\":"<<leaves<<",\"unique_nonterminal_subtrees\":"<<intern.size()
 <<",\"max_height\":"<<depth[stack.back()]<<",\"multiplicity_by_height\":[";
 for(uint32_t h=1;h<at.size();++h){
  uint64_t uniq=std::count(depth.begin(),depth.end(),h);if(h>1)std::cout<<",";
  std::cout<<"["<<h<<","<<at[h]<<","<<uniq<<"]";
 }
 std::cout<<"]}\n";
}

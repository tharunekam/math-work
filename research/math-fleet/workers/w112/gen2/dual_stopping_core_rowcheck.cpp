#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
static Word bit(int i){return Word{1}<<i;}
static Word first(Word x){return x & -x;}
static std::vector<Word> ridges(Word f){
    std::vector<Word> out;
    for(Word v=f;v;v-=first(v))out.push_back(f^first(v));
    return out;
}

class Enumerator {
  const int dimension, maxfacets;
  const Word node_limit;
  std::unordered_map<Word,Word> incidence;
  std::unordered_set<Word> forbidden;
  std::vector<Word> family;
  Word visited=0, rank_prunes=0, size_prunes=0;
  bool stopped=false;

  bool push(Word f){
    bool new_row=false;
    Word column=bit(family.size());
    for(Word r:ridges(f)){
      Word &signature=incidence[r];
      new_row|=signature==0;
      signature|=column;
    }
    family.push_back(f);
    forbidden.insert(f);
    if(new_row)return true;
    // Each row is represented by the set of chosen facets incident to it.
    // Rank is recomputed on the entire rectangular matrix, using highest
    // bits as pivots. No facet-boundary elimination from the other checker
    // is used here.
    Word pivots[64]={};
    int rank=0;
    for(const auto &[r,raw]:incidence){
      Word v=raw;
      while(v){
        int j=63-std::countl_zero(v);
        if(pivots[j])v^=pivots[j];
        else {pivots[j]=v;++rank;break;}
      }
      if(rank==(int)family.size())return true;
    }
    return false;
  }
  void pop(){
    Word f=family.back();family.pop_back();
    Word flag=bit(family.size());
    for(Word r:ridges(f)){
      auto it=incidence.find(r);
      it->second^=flag;
      if(!it->second)incidence.erase(it);
    }
    forbidden.erase(f);
  }
  bool search(int live){
    if(++visited>node_limit){stopped=true;return false;}
    int open=0,best=maxfacets+1;
    const int remain=maxfacets-(int)family.size();
    std::vector<Word> open_ridges;
    Word chosen_ridge=0, choices=0, current=bit(live)-1;
    for(const auto &[r,signature]:incidence)if(std::has_single_bit(signature)){
      ++open;
      open_ridges.push_back(r);
      Word options=0;
      for(Word v=current&~r;v;v-=first(v))
        if(!forbidden.contains(r|first(v)))options|=first(v);
      if(live<maxfacets)options|=bit(live);
      int count=std::popcount(options);
      // Stable tie-breaking is independent of hash-table iteration order.
      if(count<best || (count==best && r>chosen_ridge)){
        best=count; chosen_ridge=r; choices=options;
      }
    }
    if(!open)return true;
    if(!best || open>dimension*remain){++size_prunes;return false;}
    // A future facet can cover two current free ridges only if their union
    // is itself an allowed k-facet. Pairwise incompatible open ridges must
    // be completed by distinct future facets.
    std::sort(open_ridges.begin(),open_ridges.end());
    std::vector<Word> packing;
    for(Word r:open_ridges){
      bool incompatible=true;
      for(Word t:packing){
        Word f=r|t;
        if(std::popcount(f)==dimension && !forbidden.contains(f)){incompatible=false;break;}
      }
      if(incompatible){
        packing.push_back(r);
        if((int)packing.size()>remain){++size_prunes;return false;}
      }
    }
    Word tried=0;
    // Increasing vertex index puts the unique new-vertex branch last.
    for(Word v=choices;v;v-=first(v)){
      Word x=first(v),f=chosen_ridge|x;
      // A new ridge seen in no earlier facet must occur in another, later
      // facet. Two ridges of f cannot use the same other facet.
      int fresh=0;
      for(Word r:ridges(f))fresh+=!incidence.contains(r);
      if(fresh>=remain){
        ++size_prunes;tried|=x;forbidden.insert(f);continue;
      }
      bool independent=push(f);
      if(independent && search(live+int(x==bit(live))))return true;
      if(!independent)++rank_prunes;
      pop();
      if(stopped)break;
      tried|=x;forbidden.insert(f);
    }
    for(Word v=tried;v;v-=first(v))forbidden.erase(chosen_ridge|first(v));
    return false;
  }
 public:
  Enumerator(int d,int n,Word cap):dimension(d),maxfacets(n),node_limit(cap){}
  int run(){
    if(dimension<2 || maxfacets<dimension+2 || maxfacets>=63)return 2;
    Word root=bit(dimension-1)-1;
    for(int j=0;j!=3;++j)if(!push(root|bit(dimension-1+j)))std::abort();
    bool found=search(dimension+2);
    std::cout<<"{\"rank\":"<<dimension<<",\"limit\":"<<maxfacets
             <<",\"nodes\":"<<visited<<",\"size_prunes\":"<<size_prunes
             <<",\"rank_prunes\":"<<rank_prunes<<",\"state\":\""
             <<(found?"found":stopped?"budget":"excluded")<<"\",\"facets\":[";
    if(found)for(std::size_t i=0;i<family.size();++i){if(i)std::cout<<',';std::cout<<family[i];}
    std::cout<<"]}\n";
    return stopped?3:0;
  }
};
int main(int argc,char** argv) {
  return argc==4?Enumerator(std::atoi(argv[1]),std::atoi(argv[2]),std::strtoull(argv[3],nullptr,10)).run():2;
}

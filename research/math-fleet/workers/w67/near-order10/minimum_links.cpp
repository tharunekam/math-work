// Enumerate links of a minimum-degree vertex for a tetrahedron-free extension.
// All outputs are exact labelled graph masks. The algorithm partitions the
// covers of the forbidden triangle clauses by their first omitted pair.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using word=std::uint64_t;
static int count(word m) { return __builtin_popcountll(m); }
struct LinkSearch {
  int n, m, target, needed, missing;
  word all;
  std::vector<word> triangles, boundMask, answers;
  std::vector<int> upper;
  std::uint64_t nodes=0;
  unsigned limit;
  bool minimal_profile;
  int degree[12]{},codegree[12][12]{},pair_id[12][12]{};
  std::array<int,11> base_profile{};
  bool representative(word link) const {
    if(!minimal_profile)return true;
    int d[12]{},ld[12]{};
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j) if((link>>pair_id[i][j])&1){++ld[i];++ld[j];}
    for(int i=0;i<n;++i)d[i]=degree[i]+ld[i];
    for(int u=0;u<n;++u)if(d[u]==needed){
      std::array<int,11> candidate{};int p=0;
      for(int v=0;v<n;++v)if(u!=v){int i=std::min(u,v),j=std::max(u,v);
        candidate[p++]=d[v]-codegree[i][j]-int((link>>pair_id[i][j])&1);}
      candidate[p++]=needed-ld[u];
      std::sort(candidate.begin(),candidate.begin()+n);
      if(std::lexicographical_compare(candidate.begin(),candidate.begin()+n,base_profile.begin(),base_profile.begin()+n))return false;
    }
    return true;
  }
  bool cut=false;
  void complete(word D, word choices, int k) {
    if(cut)return;
    if(k==0) {
      for(unsigned i=0;i<upper.size();++i) if(count(D&boundMask[i])>upper[i])return;
      if(!representative(all^D))return;
      if(answers.size()==limit){cut=true;return;}
      answers.push_back(all^D);return;
    }
    while(count(choices)>=k) {
      word bit=choices&-choices; choices^=bit;
      complete(D|bit,choices,k-1);
    }
  }
  void dfs(word D, word P) {
    if(cut)return;
    ++nodes;
    while(true) {
      if(count(D)>missing || count(P)>needed)return;
      for(unsigned i=0;i<upper.size();++i) {
        int cur=count(D&boundMask[i]);
        if(cur>upper[i])return;
        if(cur==upper[i])P|=boundMask[i]&~D;
      }
      if(count(P)>needed)return;
      word selected=0,packing=0,single=0;
      int best=4,lb=0;
      for(auto t:triangles){
        if(t&D)continue;
        word available=t&~P;
        int size=count(available);
        if(size==0)return;
        if(size==1){single=available;break;}
        if(!(packing&available)){packing|=available;++lb;}
        if(size<best){best=size;selected=available;}
      }
      if(single){D|=single;continue;}
      if(count(D)+lb>missing)return;
      if(!selected){complete(D,all&~(D|P),missing-count(D));return;}
      word earlier=0;
      while(selected){
        word bit=selected&-selected;selected^=bit;
        dfs(D|bit,P|earlier);earlier|=bit;
      }
      return;
    }
  }
};
extern "C" int minimum_links(int n,const unsigned char *base,int target,int previous,
                             word *out,unsigned limit,word *nodes,int minimal_profile){
  if(n<3||n>11)return -2;
  LinkSearch h;h.n=n;h.target=target;h.limit=limit;h.minimal_profile=minimal_profile;
  int ids[12][12]{},d[12]{},co[12][12]{},m=0;
  word star[12]{};
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
    ids[i][j]=m;star[i]|=word(1)<<m;star[j]|=word(1)<<m;++m;
  }
  h.all=(word(1)<<m)-1;
  int t=0,e=0;
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k,++t)if(base[t]){
    ++e;++d[i];++d[j];++d[k];++co[i][j];++co[i][k];++co[j][k];
    h.triangles.push_back((word(1)<<ids[i][j])|(word(1)<<ids[i][k])|(word(1)<<ids[j][k]));
  }
  for(int i=0;i<n;++i){h.degree[i]=d[i];h.base_profile[i]=d[i];for(int j=i+1;j<n;++j){h.codegree[i][j]=co[i][j];h.pair_id[i][j]=ids[i][j];}}
  std::sort(h.base_profile.begin(),h.base_profile.begin()+n);
  h.needed=target-e;h.missing=m-h.needed;
  if(h.needed<0||h.needed>m){*nodes=0;return 0;}
  for(int i=0;i<n;++i){
    int cap=n-1-h.needed+d[i];
    if(cap<n-1){h.boundMask.push_back(star[i]);h.upper.push_back(cap);}
  }
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
    int cap=2*n-3-target+previous+d[i]+d[j]-co[i][j];
    if(cap<2*n-3){h.boundMask.push_back(star[i]|star[j]);h.upper.push_back(cap);}
  }
  h.dfs(0,0);*nodes=h.nodes;
  if(h.cut)return -1;
  std::copy(h.answers.begin(),h.answers.end(),out);
  return static_cast<int>(h.answers.size());
}

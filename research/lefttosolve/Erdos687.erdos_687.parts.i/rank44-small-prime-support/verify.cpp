#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int width=307, budgetSlots=36, period=4849845;
const std::array<int,7> fixed={3,5,7,11,13,17,19};

bool prime(int n){
  for(int d=2;d*d<=n;++d) if(n%d==0) return false;
  return n>=2;
}
struct Prime {
  int p;
  std::array<int,width+1> residue{};
  explicit Prime(int q):p(q){for(int x=1;x<=width;++x)residue[x]=x%q;}
};
const std::vector<Prime> rest=[]{
  std::vector<Prime> rows;
  for(int p=23;p<width;p+=2) if(prime(p)) rows.emplace_back(p);
  return rows;
}();

struct Need { int minimum; std::vector<int> sites; };
struct Search {
  std::uint64_t limit,nodes=0;
  int shortLimit;
  std::vector<std::pair<int,int>> chosen;
  std::vector<int> singles;
  Search(std::uint64_t n,int h):limit(n),shortLimit(h){}
  // 1: explicit cover, 0: complete exclusion, -1: unfinished.
  int visit(const std::vector<int>& stock,unsigned index,int slots,int h,const std::vector<Need>& needs){
    if(++nodes>limit)return -1;
    if(static_cast<int>(stock.size())<=slots){singles=stock;return 1;}
    if(!slots||!h||index==rest.size())return 0;
    std::vector<int> other(h,1),first;
    for(unsigned j=index;j<rest.size();++j){
      std::vector<int> counts(rest[j].p);
      for(int x:stock)++counts[rest[j].residue[x]];
      if(j==index)first=std::move(counts);
      else other.push_back(*std::max_element(counts.begin(),counts.end()));
    }
    std::sort(other.begin(),other.end(),std::greater<int>());
    const int cap=std::accumulate(other.begin(),other.begin()+h-1,slots-h);
    const int n=static_cast<int>(stock.size());
    if(n>cap+std::max(other[h-1],*std::max_element(first.begin(),first.end())))return 0;
    const Prime& row=rest[index];
    // Descending residues and absence last: different traversal from the generator.
    for(int r=row.p-1;r>=0;--r){
      if(first[r]<2||cap+first[r]<n)continue;
      std::vector<Need> updated;
      bool allowed=true;
      for(const auto& old:needs){
        Need next{old.minimum,{}};
        for(int x:old.sites)if(row.residue[x]!=r)next.sites.push_back(x);
        if(static_cast<int>(next.sites.size())<next.minimum){allowed=false;break;}
        updated.push_back(std::move(next));
      }
      if(!allowed)continue;
      std::vector<int> nextStock;
      Need own{2,{}};
      for(int x:stock){if(row.residue[x]==r)own.sites.push_back(x);else nextStock.push_back(x);}
      updated.push_back(std::move(own));
      chosen.emplace_back(row.p,r);
      int state=visit(nextStock,index+1,slots-1,h-1,updated);
      if(state!=0)return state;
      chosen.pop_back();
    }
    if(row.p!=23 && cap+other[h-1]>=n)return visit(stock,index+1,slots,h,needs);
    return 0;
  }
  int phase(int a){
    std::vector<int> base(fixed.begin(),fixed.end());
    std::vector<Need> needs(base.size(),Need{2,{}});
    std::vector<int> stock;
    for(int x=1;x<=width;++x){
      unsigned hits=0,last=0;
      for(unsigned i=0;i<base.size();++i)if((a+x)%base[i]==0){++hits;last=i;}
      if(!hits)stock.push_back(x);
      else if(hits==1)needs[last].sites.push_back(x);
    }
    for(const auto& req:needs)if(req.sites.size()<2){nodes=1;return 0;}
    return visit(stock,0,budgetSlots,shortLimit,needs);
  }
};
struct Window {
  int stock=0,start; std::vector<unsigned char> flags;
  struct Row{
    int p,best=0;
    std::vector<int> multiplicity;
    std::array<int,width+1> howMany{};
    explicit Row(int q):p(q),multiplicity(q){howMany[0]=q;}
  };
  std::vector<Row> rows;
  std::array<int,width+1> maxima{};
  Window(int a,int stop):start(a),flags(stop-a+width+1,1){
    for(int p:fixed)for(unsigned j=(p-a%p)%p;j<flags.size();j+=p)flags[j]=0;
    for(const Prime& p:rest)rows.emplace_back(p.p);
    maxima[0]=static_cast<int>(rows.size());
    for(int t=a+1;t<=a+width;++t)change(t,1);
  }
  void change(int n,int delta){if(!flags[n-start])return;
    stock+=delta;
    for(auto& row:rows){const int r=n%row.p,old=row.multiplicity[r],next=old+delta;
      --maxima[row.best];row.multiplicity[r]=next;--row.howMany[old];++row.howMany[next];
      if(next>row.best)row.best=next;else if(!row.howMany[row.best])--row.best;
      ++maxima[row.best];
    }
  }
  bool excluded(int h)const{int t23=rows.front().best,bound=budgetSlots+t23-1,left=h-1;
    for(int j=(width+22)/23;j>=2&&left;--j){int take=std::min(left,maxima[j]-static_cast<int>(j==t23));left-=take;bound+=take*(j-1);}
    return bound<stock;
  }
};
}

#ifndef W388_OMIT_DIRECT_MAIN
int main(int argc,char** argv){
  if(argc!=3)return 2;
  int h=std::stoi(argv[1]);std::uint64_t budget=std::stoull(argv[2]);
  if(h<1||h>36||!budget)return 2;
  Window w(0,period);
  std::uint64_t reps=0,screen=0,states=0,maxNodes=0;
  for(int a=0;a<period;++a){
    if(a<=(period-(a+width+1)%period)%period){
      ++reps;
      if(!w.excluded(h)){++screen; Search search(budget,h); int result=search.phase(a);
        if(result!=0){std::cout<<"U "<<a<<" "<<result<<"\n";continue;}
        states+=search.nodes; maxNodes=std::max(maxNodes,search.nodes);
        if(search.nodes>1)std::cout<<"N "<<a<<" "<<search.nodes<<"\n";
      }
    }
    w.change(a+1,-1);w.change(a+width+1,1);
  }
  std::cout<<"T "<<reps<<" "<<screen<<" "<<states<<" "<<maxNodes<<"\n";
}

#endif

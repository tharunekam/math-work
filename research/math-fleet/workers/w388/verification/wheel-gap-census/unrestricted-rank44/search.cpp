#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
#include <string>
#include <omp.h>

struct Outcome {
  int status = 0; // -1: budget reached, 0: exhaustive exclusion, 1: explicit cover
  std::uint64_t nodes = 0;
  std::vector<std::pair<int, int>> rows;
};

bool prime(int n) {
  if (n < 2) return false;
  for (int p = 2; p*p <= n; ++p) if (n%p == 0) return false;
  return true;
}

class WidthSearch {
  static constexpr int period = 3*5*7*11;
  const int width;
  const std::uint64_t budget;
  std::vector<int> ps;
  std::vector<std::vector<unsigned short>> residues;

  int traverse(const std::vector<int>& s, unsigned i, int count,
               std::vector<std::pair<int,int>>& chosen, Outcome& out) const {
    if (++out.nodes > budget) return -1;
    if (static_cast<int>(s.size()) <= count) {
      out.rows = chosen;
      int p = width;
      for (int x : s) {
        do { ++p; } while (!prime(p));
        out.rows.emplace_back(p,x%p);
      }
      return 1;
    }
    if (count == 0 || i == ps.size()) return 0;
    std::array<int,512> hist{}, first{}, capacity_count{};
    for (unsigned row=i; row<ps.size(); ++row) {
      std::fill_n(hist.begin(),ps[row],0);
      int best = 0;
      for (int x : s) {
        int n = ++hist[residues[row][x]];
        if (n > best) best = n;
      }
      if (row==i) first=hist;
      else ++capacity_count[best];
    }
    int other = count-1, room = count-1, last = 1;
    for (int top=(width+ps[i]-1)/ps[i]; top>=2; --top) {
      int used=std::min(room,capacity_count[top]);
      other+=used*(top-1);
      room-=used;
      if (used<capacity_count[top]) { last=top; break; }
    }
    int stock=static_cast<int>(s.size()), p=ps[i];
    std::vector<int> options;
    for (int r=0;r<p;++r)
      if (first[r]>=2 && first[r]+other>=stock) options.push_back(r);
    std::sort(options.begin(),options.end(),[&](int a,int b) {
      return first[a]!=first[b] ? first[a]>first[b] : a<b;
    });
    for (int r : options) {
      std::vector<int> next;
      next.reserve(s.size()-first[r]);
      for (int x:s) if (residues[i][x]!=r) next.push_back(x);
      chosen.emplace_back(p,r);
      int result=traverse(next,i+1,count-1,chosen,out);
      chosen.pop_back();
      if (result) return result;
    }
    // The independent rank-44 tests at width 307 force both 13 and 17.
    // If either class hit at most one remaining site, an unused prime above
    // the width could replace it while retaining every covered half-index.
    if (p!=13 && p!=17 && other+last>=stock)
      return traverse(s,i+1,count,chosen,out);
    return 0;
  }

public:
  WidthSearch(int w, std::uint64_t limit): width(w),budget(limit) {
    for (int p=13;p<w;p+=2) if (prime(p)) {
      ps.push_back(p);
      std::vector<unsigned short> row(w+1);
      for (int t=1;t<=w;++t) row[t]=t%p;
      residues.push_back(std::move(row));
    }
  }
  Outcome phase(int a) const {
    Outcome out;
    std::vector<int> s;
    std::vector<std::pair<int,int>> chosen;
    for (int p : {3,5,7,11}) chosen.emplace_back(p,(p-a%p)%p);
    for (int j=1;j<=width;++j) if (std::gcd(j+a,period)==1) s.push_back(j);
    out.status=traverse(s,0,39,chosen,out);
    return out;
  }
};

int main(int argc,char** argv) {
  if(argc!=4) return 2;
  const int w=std::atoi(argv[1]);
  const auto budget=std::strtoull(argv[2],nullptr,10);
  if(w<307 || w>320 || budget==0) return 2;
  std::ofstream proof(argv[3]);
  if(!proof) return 2;
  std::ofstream progress(std::string(argv[3])+".partial");
  if(!progress) return 2;
  WidthSearch solver(w,budget);
  constexpr int period=1155;
  std::vector<int> reps;
  for(int a=0;a<period;++a) if(a<=(period-(a+w+1)%period)%period) reps.push_back(a);
  std::atomic<bool> witness{false};
  std::vector<Outcome> outcomes(reps.size());
  #pragma omp parallel for schedule(dynamic,1)
  for(unsigned i=0;i<reps.size();++i) {
    if(witness.load()) { outcomes[i].status=-1; continue; }
    outcomes[i]=solver.phase(reps[i]);
    if(outcomes[i].status==1) witness.store(true);
    #pragma omp critical
    {
      progress << reps[i] << " " << outcomes[i].status << " " << outcomes[i].nodes << std::endl;
    }
  }
  bool complete=true;
  std::uint64_t nodes=0;
  for(unsigned i=0;i<reps.size();++i) {
    const auto& o=outcomes[i];
    nodes+=o.nodes;
    if(o.status<0) complete=false;
    proof<<reps[i]<<" "<<o.status<<" "<<o.nodes<<"\n";
    if(o.status>0) {
      std::vector<bool> cover(w+1);
      std::vector<int> labels;
      for(auto [p,r]:o.rows) {
        if(!prime(p)||p==2||r<0||r>=p) return 3;
        labels.push_back(p);
        for(int n=(r?r:p);n<=w;n+=p) cover[n]=true;
      }
      std::sort(labels.begin(),labels.end());
      if(labels.size()>43||std::adjacent_find(labels.begin(),labels.end())!=labels.end()||
         std::find(cover.begin()+1,cover.end(),false)!=cover.end()) return 3;
      proof<<"ROWS";
      for(auto [p,r]:o.rows) proof<<" "<<p<<":"<<r;
      proof<<"\n";
    }
  }
  if(witness.load()) std::cout<<"WITNESS ";
  else if(complete) std::cout<<"EXCLUDED ";
  else std::cout<<"PARTIAL ";
  std::cout<<w<<" "<<nodes<<" "<<reps.size()<<"\n";
}

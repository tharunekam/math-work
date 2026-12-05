// Exhaust all six-element B3 sets in abelian groups of order 96 whose
// projection on Z/3 has exactly two points in each fiber.
// Translating by a member of the zero fiber makes (0,0) a member.
// Triple sums allow repeated labels. A prefix collision prunes all extensions.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
struct Search {
  int add[96][96]{};
  bool occupied[96]{};
  int value[6]{};
  uint64_t local_counts[7]{};
  vector<array<int,6>> witnesses;
  explicit Search(const vector<int>& factors) {
    for (int x=0; x<96; ++x) {
      for (int y=0; y<96; ++y) {
        int p=1, z=((x/32+y/32)%3)*32;
        for (int n : factors) {
          z+=((x/p%n+y/p%n)%n)*p;
          p*=n;
        }
        add[x][y]=z;
      }
    }
  }
  void descend(int k) {
    ++local_counts[k];
    if (k==6) {
      array<int,6> a{};
      for (int i=0;i<6;++i) a[i]=value[i];
      witnesses.push_back(a);
      return;
    }
    int row=k/2;
    int first=32*row, last=first+31;
    if (k==0) last=0;
    if (k%2) first=value[k-1]+1;
    for (int v=first;v<=last;++v) {
      value[k]=v;
      int inserted[21], used=0;
      bool ok=true;
      for (int i=0;i<=k && ok;++i) {
        for (int j=i;j<=k;++j) {
          int target=add[add[value[i]][value[j]]][v];
          if (occupied[target]) { ok=false; break; }
          occupied[target]=true;
          inserted[used++]=target;
        }
      }
      if (ok) descend(k+1);
      for (int i=0;i<used;++i) occupied[inserted[i]]=false;
    }
  }
};
int main() {
  const vector<vector<int>> groups={{32},{16,2},{8,4},{8,2,2},
    {4,4,2},{4,2,2,2},{2,2,2,2,2}};
  uint64_t total=0;
  for (const auto& factors : groups) {
    Search search(factors);
    search.descend(0);
    cout<<"P=";
    for (size_t i=0;i<factors.size();++i) {
      if(i) cout<<"x";
      cout<<factors[i];
    }
    cout<<" valid_prefixes_k0_through_k6=";
    for (int i=0;i<=6;++i) {
      if(i) cout<<",";
      cout<<search.local_counts[i];
    }
    cout<<"\n";
    for (size_t i=0;i<search.witnesses.size() && i<3;++i) {
      cout<<"witness";
      for (int v : search.witnesses[i]) cout<<" "<<v;
      cout<<"\n";
    }
    total+=search.witnesses.size();
  }
  cout<<"total_normalized_witnesses="<<total<<"\n";
  return 0;
}

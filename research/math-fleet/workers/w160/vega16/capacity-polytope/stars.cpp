// Replay every sharp-pentagon/vertex segment. All arithmetic uses doubled half coordinates.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using V = std::array<int,16>;
using Half = std::pair<V,V>;
using Wide = std::int64_t;
struct Target { V w; int total, mask, pivot; };
struct Base { int index, total; std::vector<Half> degrees; std::vector<V> order; std::vector<int> flat; };
struct Mix { std::array<int,8> data; };
std::vector<std::pair<int,int>> graph;
int mass(const V& x) { return std::accumulate(x.begin(),x.end(),0); }
V neighbors(const V& s) {
  V out{};
  for (auto [i,j] : graph) { out[i]+=s[j]; out[j]+=s[i]; }
  return out;
}
int scalar(const V& x,const V& y) { return std::inner_product(x.begin(),x.end(),y.begin(),0); }
int energy(const Half& h) { return scalar(h.first,neighbors(h.first))+scalar(h.second,neighbors(h.second)); }
int cross(const Half& d,const Half& h) { return scalar(d.first,h.first)+scalar(d.second,h.second); }
Half split(const Target& p,int mask,int pivot) {
  V a{},b{};
  for (int j=0;j<16;++j) if (mask&(1<<j)) a[j]=2*p.w[j];
  if (pivot<0 || pivot>=16 || mask&(1<<pivot)) throw std::runtime_error("invalid pivot");
  a[pivot]=p.total-mass(a);
  if (a[pivot]<0 || a[pivot]>2*p.w[pivot]) throw std::runtime_error("invalid pivot mass");
  for (int j=0;j<16;++j) b[j]=2*p.w[j]-a[j];
  return {a,b};
}
bool fits(const Base& c,const Target& p,const Half& h) {
  for (const auto& d : c.degrees) if (25*cross(d,h)<=8*c.total*p.total) return true;
  return false;
}
std::vector<Half> permitted(const Target& p) {
  std::vector<int> v;
  for (int j=0;j<16;++j) if (p.w[j]) v.push_back(j);
  const unsigned all=(1u<<v.size())-1;
  std::vector<int> sums(all+1),masks(all+1);
  std::vector<Half> out;
  for (unsigned m=0;m<=all;++m) {
    if (m) {
      int j=v[std::countr_zero(m)];
      sums[m]=sums[m&(m-1)]+p.w[j]; masks[m]=masks[m&(m-1)]|(1<<j);
    }
    int gap=p.total-2*sums[m];
    if (gap<0) continue;
    for (unsigned bits=all^m;bits;bits&=bits-1) {
      int j=v[std::countr_zero(bits)];
      if (gap>2*p.w[j]) continue;
      Half h=split(p,masks[m],j);
      if (25*energy(h)<=8*p.total*p.total) out.push_back(h);
    }
  }
  return out;
}
int main() {
  int ec,n,nb,nm;
  if (!(std::cin>>ec>>n>>nb>>nm) || n!=19688 || nb!=102 || nm!=892) return 1;
  for (int k=0;k<ec;++k) { int i,j; std::cin>>i>>j; graph.emplace_back(i,j); }
  std::vector<Target> pts(n);
  for (auto& p : pts) {
    for (auto& x:p.w) std::cin>>x;
    p.total=mass(p.w); std::cin>>p.mask>>p.pivot;
    if (p.total<1 || p.total>180) return 2;
  }
  std::vector<Base> bases;
  for (int z=0;z<nb;++z) {
    int idx; std::array<int,5> groups; std::cin>>idx; for (int& g:groups) std::cin>>g;
    const Target& p=pts.at(idx); Base c{idx,p.total,{},{},{}};
    for (int pivot=0;pivot<5;++pivot) for (int i=0;i<5;++i) for (int j=i+1;j<5;++j) {
      if (pivot==i || pivot==j) continue;
      V a{},b{};
      for (int k=0;k<16;++k) {
        a[k]=((groups[i]|groups[j])>>k&1) ? 2*p.w[k] : ((groups[pivot]>>k&1) ? p.w[k] : 0);
        b[k]=2*p.w[k]-a[k];
      }
      if (mass(a)!=p.total || mass(b)!=p.total) return 3;
      if (25*energy({a,b})==8*p.total*p.total) c.degrees.emplace_back(neighbors(a),neighbors(b));
    }
    if (c.degrees.size()!=10) return 4;
    for (const auto &d:c.degrees) {
      V o{}; std::iota(o.begin(),o.end(),0);
      std::stable_sort(o.begin(),o.end(),[&](int i,int j) {
        return d.first[i]-d.second[i] < d.first[j]-d.second[j];
      });
      c.order.push_back(o);
    }
    int nf; std::cin>>nf;
    c.flat.resize(nf); for (int& t:c.flat) std::cin>>t;
    if (!std::is_sorted(c.flat.begin(),c.flat.end())) return 12;
    bases.push_back(c);
  }
  std::map<std::pair<int,int>,Mix> corrections;
  for (int k=0;k<nm;++k) {
    int i,j; Mix m; std::cin>>i>>j;
    for(int& x:m.data) std::cin>>x;
    if (!corrections.emplace(std::make_pair(i,j),m).second) return 5;
  }
  if (!std::cin) return 6;
  int first=0,second=0,mixed=0,tangentEqual=0,sharpGap=0;
  for (int i=0;i<n;++i) {
    const auto& p=pts[i]; const auto best=split(p,p.mask,p.pivot);
    if (25*energy(best)>8*p.total*p.total) return 7;
    std::vector<Half> alternatives;
    bool ready=false;
    for (const auto& c : bases) {
      Wide greedy=0;
      for (std::size_t j=0;j<c.degrees.size();++j) {
        const auto& d=c.degrees[j];
        greedy+=2*scalar(d.second,p.w);
        int remaining=p.total;
        for (int k:c.order[j]) {
          const int take=std::min(remaining,2*p.w[k]);
          greedy+=take*(d.first[k]-d.second[k]); remaining-=take;
          if (!remaining) break;
        }
      }
      const Wide den=40LL*c.total*p.total;
      const Wide gap=2*den-25*greedy;
      if (gap<0 || (gap==0)!=std::binary_search(c.flat.begin(),c.flat.end(),i)) return 13;
      if (!gap) ++tangentEqual;
      else {
        if (4000*gap<75*den) return 14;
        if (4000*gap==75*den) ++sharpGap;
      }
      if (fits(c,p,best)) { ++first; continue; }
      if (!ready) { alternatives=permitted(p); ready=true; }
      if (std::any_of(alternatives.begin(),alternatives.end(),[&](const Half& h){ return fits(c,p,h); })) {
        ++second; continue;
      }
      auto it=corrections.find({c.index,i});
      if (it==corrections.end()) return 8;
      const auto &v=it->second.data;
      Wide sx=0,sy=0;
      for(int q=0;q<2;++q) {
        const auto h=split(p,v[3*q],v[3*q+1]);
        const auto &d=c.degrees.at(v[3*q+2]);
        const Wide k=v[6+q];
        if (k<=0) return 9;
        sx+=k*(25*energy(h)-8*p.total*p.total);
        sy+=k*(25*cross(d,h)-8*c.total*p.total);
      }
      if (sx>0 || sy>0) return 10;
      corrections.erase(it); ++mixed;
    }
  }
  if (!corrections.empty()) return 11;
  std::cout<<first<<' '<<second<<' '<<mixed<<' '<<tangentEqual<<' '<<sharpGap<<'\n';
}

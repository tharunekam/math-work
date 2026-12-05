#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using std::array;
using std::vector;
using U64 = std::uint64_t;
int main() {
  for (int n=5;n<=8;++n) {
    const int apex=1<<(n-1), limit=2*apex;
    vector<int> triangles, chambers, chosen;
    array<U64,256> triangleBit{}, boundary{};
    for(int t=1;t<apex;++t) if(std::popcount((unsigned)t)==3) {
      triangleBit[t]=U64{1}<<triangles.size();
      triangles.push_back(t);
    }
    for(int t=1;t<apex;++t) if(std::popcount((unsigned)t)==4) {
      chambers.push_back(t);
      for(int b=t;b;b&=b-1) boundary[t]|=triangleBit[t^(b&-b)];
    }
    long long supported=0,minimal=0,success=0,residual=0,five=0,thin=0;
    auto assess=[&](U64 bd){
      vector<int> O=chosen;
      while(bd){int j=std::countr_zero(bd);bd&=bd-1;O.push_back(apex|triangles[j]);}
      array<int,8> deg{};int ground=0;
      for(int t:O){ground|=t;for(int i=0;i<n;++i)deg[i]+=(t>>i)&1;}
      if(ground!=limit-1 || *std::max_element(deg.begin(),deg.begin()+n)>deg[n-1]) return;
      ++supported;
      array<int,256> rows{};
      for(int j=0;j<(int)O.size();++j)
        for(int b=O[j];b;b&=b-1)rows[O[j]^(b&-b)]|=1<<j;
      array<int,15> basis{};int rank=0;
      for(int v:rows){while(v){int j=std::countr_zero((unsigned)v);if(basis[j])v^=basis[j];else{basis[j]=v;++rank;break;}}}
      if(rank!=13) return;
      ++minimal;
      bool ok5=false, okThin=false;
      for(int i=0;i<n;++i){
        int live=0;
        for(int j=0;j<(int)O.size();++j) if(!(O[j]>>i&1))live|=1<<j;
        if(std::popcount((unsigned)live)<=5){ok5=true;continue;}
        array<int,15> parent{},sgn{};
        for(int j=0;j<15;++j){parent[j]=j;sgn[j]=1;}
        auto root=[&](int j){int s=1;while(parent[j]!=j){s*=sgn[j];j=parent[j];}return std::pair<int,int>(j,s);};
        bool good=true;
        for(int t=0;t<limit&&good;++t){
          int q=rows[t]&live, d=std::popcount((unsigned)q);
          if(d>2){good=false; break;}
          if(d!=2)continue;
          int j=std::countr_zero((unsigned)q), k=std::countr_zero((unsigned)(q&(q-1)));
          auto sign=[&](int v){int x=O[v]^t;return std::popcount((unsigned)(O[v]&(x-1)))%2?-1:1;};
          auto a=root(j), b=root(k);int z=-sign(j)*sign(k)*a.second*b.second;
          if(a.first==b.first)good=z==1;
          else {parent[b.first]=a.first;sgn[b.first]=z;}
        }
        if(good)okThin=true;
      }
      five+=ok5;thin+=okThin;
      if(ok5||okThin){++success;return;}
      ++residual;
      if(residual<=5){std::cout<<"unresolved";for(int t:O)std::cout<<" "<<t;std::cout<<"\n";}
    };
    auto choose=[&](auto&& self,int start,int left,U64 bd)->void{
      if(left==0){if(chosen.size()+std::popcount(bd)==14)assess(bd);return;}
      for(int j=start;j+left<=(int)chambers.size();++j){chosen.push_back(chambers[j]);self(self,j+1,left-1,bd^boundary[chambers[j]]);chosen.pop_back();}
    };
    for(int r=0;r<=14-(56+n-1)/n && r<=(int)chambers.size();++r)choose(choose,0,r,0);
    std::cout<<"n "<<n<<" full "<<supported<<" minimal "<<minimal<<" five "<<five<<" thin "<<thin<<" solved "<<success<<" fail "<<residual<<std::endl;
  }
}

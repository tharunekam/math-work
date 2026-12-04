#include <algorithm>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>

using U128 = __uint128_t;
struct Rat { uint32_t a, b; };
static U128 cube(U128 x) { return x*x*x; }
static uint64_t cube_root(U128 n) {
  uint64_t z = static_cast<uint64_t>(cbrtl(static_cast<long double>(n)));
  while (cube(z) > n) --z;
  while (cube(U128(z)+1) <= n) ++z;
  return z;
}
struct Filter {
  int modulus;
  std::vector<uint16_t> code;
  std::vector<std::vector<uint64_t>> allowed;
};
int main(int argc, char**argv) {
  const int H = argc>1 ? std::stoi(argv[1]) : 100;
  const std::string out = argc>2 ? argv[2] : "rational-edges.tsv";
  const int threads = argc>3 ? std::stoi(argv[3]) : 4;
  if (H<2 || H>10000) { std::cerr<<"Require 2<=H<=10000\n"; return 2; }
  omp_set_num_threads(threads);
  auto start=std::chrono::steady_clock::now();
  std::vector<Rat> v;
  for(int a=2;a<=H;++a) for(int b=1;b<a;++b)
    if(std::gcd(a,b)==1) v.push_back({uint32_t(a),uint32_t(b)});
  std::sort(v.begin(),v.end(),[](Rat x,Rat y){return uint64_t(x.a)*y.b<uint64_t(y.a)*x.b;});
  const size_t n=v.size(), words=(n+63)/64;
  const std::vector<int> moduli={7,9,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193};
  std::vector<Filter> filters;
  for(int m:moduli) {
    Filter f; f.modulus=m; f.code.resize(n);
    std::vector<int> inv(m,-1),residue_to_code(m,-1),residues;
    std::vector<bool> iscube(m,false);
    for(int a=0;a<m;++a) iscube[(a*a*a)%m]=true;
    for(int a=0;a<m;++a) if(iscube[a]) {residue_to_code[a]=residues.size();residues.push_back(a);}
    for(int a=1;a<m;++a) for(int b=1;b<m;++b) if((a*b)%m==1) inv[a]=b;
    const int special=residues.size();
    for(size_t j=0;j<n;++j) {
      int b=v[j].b%m;
      if(inv[b]<0) f.code[j]=special;
      else {int r=int(v[j].a%m)*inv[b]%m;f.code[j]=residue_to_code[(r*r*r)%m];}
    }
    f.allowed.assign(special+1,std::vector<uint64_t>(words,0));
    for(int c=0;c<=special;++c) for(size_t j=0;j<n;++j) {
      const int d=f.code[j];
      if(c==special || d==special || iscube[(residues[c]+residues[d]+m-1)%m])
        f.allowed[c][j/64] |= uint64_t(1)<<(j%64);
    }
    filters.push_back(std::move(f));
  }
  std::cerr<<"height="<<H<<" vertices="<<n<<" words="<<words<<" threads="<<threads<<"\n";
  struct Edge {uint32_t i,j;uint64_t z,L;};
  std::vector<std::vector<Edge>> local_edges(threads);
  std::vector<uint64_t> local_candidates(threads,0);
  std::atomic<size_t> finished{0};
  #pragma omp parallel for schedule(dynamic,32)
  for(size_t i=0;i<n;++i) {
    const int tid=omp_get_thread_num();
    std::vector<const uint64_t*> masks;
    for(auto &f:filters) masks.push_back(f.allowed[f.code[i]].data());
    for(size_t w=(i+1)/64;w<words;++w) {
      uint64_t bits=~uint64_t(0);
      if(w==(i+1)/64) bits &= ~uint64_t(0)<<((i+1)%64);
      for(const auto p:masks) {bits &= p[w]; if(!bits)break;}
      while(bits) {
        const unsigned k=__builtin_ctzll(bits); bits &= bits-1;
        const size_t j=64*w+k;if(j>=n)continue;
        ++local_candidates[tid];
        const uint64_t g=std::gcd(v[i].b,v[j].b);
        const uint64_t L=uint64_t(v[i].b)/g*v[j].b;
        const uint64_t A=uint64_t(v[i].a)*(L/v[i].b), B=uint64_t(v[j].a)*(L/v[j].b);
        const U128 N=cube(A)+cube(B)-cube(L);
        const uint64_t z=cube_root(N);
        if(cube(z)==N) local_edges[tid].push_back({uint32_t(i),uint32_t(j),z,L});
      }
    }
    size_t done=++finished;
    if(done%10000==0) {
      #pragma omp critical
      std::cerr<<"finished="<<done<<"/"<<n<<"\n";
    }
  }
  std::vector<Edge> edges;for(auto &es:local_edges)edges.insert(edges.end(),es.begin(),es.end());
  std::sort(edges.begin(),edges.end(),[](Edge x,Edge y){return std::pair{x.i,x.j}<std::pair{y.i,y.j};});
  std::ofstream file(out);file<<"a\tb\tc\td\te\tf\n";
  for(auto e:edges) {
    uint64_t g=std::gcd(e.z,e.L);
    file<<v[e.i].a<<'\t'<<v[e.i].b<<'\t'<<v[e.j].a<<'\t'<<v[e.j].b<<'\t'<<e.z/g<<'\t'<<e.L/g<<'\n';
  }
  const double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
  std::cout<<"{\"height\":"<<H<<",\"vertices\":"<<n<<",\"modular_survivors\":"
           <<std::accumulate(local_candidates.begin(),local_candidates.end(),uint64_t(0))
           <<",\"edges\":"<<edges.size()<<",\"seconds\":"<<seconds<<",\"complete\":true}\n";
}

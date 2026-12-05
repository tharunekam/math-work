#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
using i128 = __int128;
constexpr u64 smallBase = 100000000;
constexpr u64 largeBase = 10000000000000ULL;
constexpr u128 ten20 = u128{10000000000ULL} * 10000000000ULL;
constexpr u128 ten21 = ten20 * 10;

u128 inverse(u128 x, u128 modulus) {
  if (modulus==1) return 0;
  i128 a=x, b=modulus, u=1, v=0;
  while (b) {
    const i128 q=a/b;
    i128 next=a-q*b; a=b; b=next;
    next=u-q*v; u=v; v=next;
  }
  if (a!=1) throw std::runtime_error("nonunit");
  return (u+(i128)modulus)%modulus;
}

u64 power(u64 a, u64 d, u64 m) {
  if(m==1) return 0;
  u64 x=1;
  while (d) {
    if(d&1) x=(u128{x}*a)%m;
    a=(u128{a}*a)%m; d>>=1;
  }
  return x;
}

std::array<unsigned,100000> makeTable() {
  std::array<unsigned,100000> table{};
  for(unsigned n=0;n<table.size();n++){
    unsigned x=n,prev=n%10,place=1;
    for(int k=0;k<4;k++){
      x/=10; const unsigned d=x%10;
      table[n]+=place*(d<prev?prev-d:d-prev); place*=10;prev=d;
    }
  }
  return table;
}

std::vector<u64> smallRepresentatives(u64 p, u64 A) {
  std::set<u64> allowed;
  for(u64 i=0;i<A;i++) allowed.insert(2*i*i%A);
  const u64 step=power(10,p-1,A);
  std::vector<u64> reps;
  while(!allowed.empty()) {
    u64 r=*allowed.begin(); reps.push_back(r);
    while(allowed.erase(r)) r=r*step%A;
  }
  return reps;
}

struct Outcome {u64 checked=0,passed=0,cycles=0,worst=0;};
struct Word {
  u64 low,high;
  explicit Word(u128 x): low(x%smallBase),high(x/smallBase) {}
  void advance(const Word& step, unsigned extra) {
    low+=step.low+extra;
    high+=step.high+(low>=smallBase);
    if(low>=smallBase) low-=smallBase;
    if(high>=largeBase) high-=largeBase;
  }
  u128 edges(const std::array<unsigned,100000>& table) const {
    const u64 a=table[low%100000], b=table[low/10000+10000*(high%10)];
    const u64 c=table[high%100000], d=table[high/10000%100000], e=table[high/100000000];
    return u128{e}*10000000000000000ULL + d*1000000000000ULL + c*100000000 + b*10000 + a;
  }
};

void exact(Outcome& result,u64 m,u64 r,u64 e,u64 bound) {
  u64 x=r,y=e%m;
  unsigned prev=(10-r%10)*(m%10)%10;
  for(u64 k=1;k<=bound;k++) {
    const u64 x10=10*x,y10=10*y;
    const unsigned d=x10/m, out=e==m?9:y10/m;
    if((d<prev?prev-d:d-prev)!=out) {
      result.worst=std::max(result.worst,k);return;
    }
    prev=d;x=x10%m;y=y10%m;
    if(x==r&&y==e%m){
      result.worst=std::max(result.worst,k);
      result.cycles++;std::cout<<"cycle "<<r<<" "<<e<<" "<<k<<"\n";return;
    }
  }
  throw std::runtime_error("period bound exceeded");
}

Outcome check(u64 p,u64 s,bool forward,const std::array<unsigned,100000>& table) {
  const u64 A=s*s,stride=A*p,m=stride*p;
  if(m>1800000000000000000ULL) throw std::runtime_error("outside arithmetic range");
  const auto reps=smallRepresentatives(p,A);
  Outcome result;
  for(auto residue:reps) {
    const u64 h=(residue+A-1)%A*inverse(p%A,A)%A, r0=1+p*h;
    if(r0%p!=1 || r0%A!=residue || r0>=stride) throw std::runtime_error("invalid CRT");
    const u128 inv=inverse(m,ten21);
    Word word(forward?ten21*r0/m:(ten21-r0*inv%ten21)%ten21);
    const Word increment(forward?ten21/p:(ten21-stride*inv%ten21)%ten21);
    u64 remainder=(ten21*r0%m)/stride,stepRemainder=ten21%p;
    for(u64 r=r0;r<m;r+=stride) {
      const u128 product=word.edges(table)*m, rem=product%ten20;
      const u128 error=rem?ten20-rem:0;
      if(error<=m) {
        result.passed++;
        const u64 x=forward?10*r%m:r;
        const u64 y=forward?(product+ten20-1)/ten20:error;
        exact(result,m,x,y,(p-1)*A);
      }
      unsigned carry=0;
      if(forward) {
        remainder+=stepRemainder;
        if(remainder>=p){remainder-=p;carry=1;}
      }
      word.advance(increment,carry);
    }
    result.checked+=p;
  }
  return result;
}

int main() {
  auto table=makeTable();
  for(auto p:{3ULL,56598313ULL}){
    for(auto s: p==3?std::vector<u64>{1}:std::vector<u64>{3,9}) {
      for(bool forward:{false,true}) {
        auto result=check(p,s,forward,table);
        std::cout<<p<<" "<<s<<" "<<(forward?"forward":"backward")<<" representatives "<<result.checked
                 <<" filter "<<result.passed<<" cycles "<<result.cycles<<" max "<<result.worst<<std::endl;
        if(p==3?result.cycles!=3:result.cycles!=0) return 1;
      }
    }
  }
}

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#include <gmpxx.h>

using I = std::int64_t;
using Exps = std::vector<unsigned>;

std::vector<unsigned> primes;
std::vector<std::pair<mpz_class,mpz_class>> bank; // (value, score)
Exps expvec,maxexp;
constexpr unsigned RMAX=16;
unsigned r;
I visited,local_dominated,below_or_equal,banksuccess,missing;
const mpz_class threshold("293388480000");

mpz_class integer_power(unsigned p,unsigned e) {
  mpz_class result;
  mpz_ui_pow_ui(result.get_mpz_t(),p,e);
  return result;
}

mpz_class weigh(const Exps &e) {
  mpz_class n=1;
  for(unsigned i=0;i<e.size();i++) n*=integer_power(primes.at(i),e[i]);
  return n;
}

// Independent four-state recurrence. Bit 1 records a zero selected
// exponent and bit 2 a selected exponent greater than half the total.
mpz_class count_with_states(const Exps &exps) {
  std::array<mpz_class,4> old={1,0,0,0};
  for(auto e:exps) {
    std::array<mpz_class,4> next={0,0,0,0};
    for(unsigned state=0;state<4;state++)
      for(unsigned d=0;d<e;d++)
        next[state|(d==0?1:0)|(2*d>e?2:0)]+=old[state];
    old=std::move(next);
  }
  return old[3];
}

void leaf(I A,I B,I C,I D) {
  ++visited;
  const I target=A-C;
  // Compute the competitor's new product factors by replacement, then apply
  // the no-singleton formula directly without using a difference expansion.
  if(r>1) for(unsigned e:expvec) {
    const I nA=(A/e)*(e+1), nB=(B/(e-1))*e;
    const I nC=(C/(e/2+1))*((e+1)/2+1), nD=(D/(e/2))*((e+1)/2);
    if(nA-nB-nC+nD>=target) {++local_dominated;return;}
  }
  const mpz_class N=weigh(expvec)*primes[r];
  if(N<=threshold) {++below_or_equal;return;}
  for(auto &w:bank) if(w.first<N && w.second>=target) {++banksuccess;return;}
  ++missing;
}

// Smallest exponents first. At coordinate i, allowed exponents run from
// the previously chosen exponent up to the cap specific to p_i.
void recurse(int i,unsigned lower,I A,I B,I C,I D) {
  if(i<0) {leaf(A,B,C,D);return;}
  if(i==0) lower=std::max(lower,3U);
  for(unsigned e=lower;e<=maxexp[i];e++) {
    expvec[i]=e;
    recurse(i-1,e,A*e,B*(e-1),C*(e/2+1),D*(e/2));
  }
}

int main() {
  for(unsigned p=2;primes.size()<150;p++) {
    bool prime=true;
    for(unsigned q=2;q*q<=p;q++) if(p%q==0) {prime=false;break;}
    if(prime)primes.push_back(p);
  }
  std::string line;
  while(std::getline(std::cin,line)) {
    std::istringstream input(line);Exps e;unsigned d;
    while(input>>d) e.push_back(d);
    if(e.empty())continue;
    assert(e.size()>=2 && *std::max_element(e.begin(),e.end())>=3);
    assert(*std::min_element(e.begin(),e.end())>=1);
    bank.emplace_back(weigh(e),count_with_states(e));
  }
  assert(bank.size()==51);
  std::cout << "r,candidate_vectors,improved_by_increment,remaining_at_or_below_B,dominated_by_bank,missing\n";
  for(r=1;r<=RMAX;r++) {
    visited=local_dominated=below_or_equal=banksuccess=missing=0;
    expvec.resize(r);maxexp.resize(r);
    I checkprod=1;
    for(unsigned i=0;i<r;i++) {
      unsigned l=0;I z=1;
      while(z<=primes[r]*primes[r+1]) {l++;z*=primes[i];}
      maxexp[i]=2*l+1;
      checkprod*=maxexp[i];
    }
    assert(checkprod<=1390562093895975LL);
    recurse(r-1,2,1,1,1,1);
    std::cout<<r<<","<<visited<<","<<local_dominated<<","<<below_or_equal<<","<<banksuccess<<","<<missing<<std::endl;
    assert(visited==local_dominated+below_or_equal+banksuccess && missing==0);
  }
}

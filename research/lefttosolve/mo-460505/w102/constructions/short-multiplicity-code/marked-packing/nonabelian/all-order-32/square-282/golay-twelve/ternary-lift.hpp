#ifndef GOLAY_TERNARY_LIFT_HPP
#define GOLAY_TERNARY_LIFT_HPP
#include <array>
#include <cstdint>
#include <vector>
#include <cassert>
struct Equation {
 std::array<uint64_t,2> plus{},minus{};
 void put(int i,int v){ v=(v%3+3)%3; if(v==1)plus[i/64]|=uint64_t(1)<<(i%64);if(v==2)minus[i/64]|=uint64_t(1)<<(i%64);}
 int first() const {for(int n=0;n<2;n++){uint64_t u=plus[n]|minus[n];if(u)return n*64+__builtin_ctzll(u);}return -1;}
 bool positive(int i) const{return (plus[i/64]>>(i%64))&1;}
 void add(const Equation& source,bool invert=false){for(int n=0;n<2;n++){uint64_t p=plus[n],m=minus[n],q=invert?source.minus[n]:source.plus[n],r=invert?source.plus[n]:source.minus[n],zero=~(p|m),otherzero=~(q|r);plus[n]=(p&otherzero)|(zero&q)|(m&r);minus[n]=(m&otherzero)|(zero&r)|(p&q);}}
};
struct TernarySystem {
 std::array<Equation,69> matrix{};std::array<bool,69> used{};std::vector<int> stack;
 int reduce(Equation& r) const {while(true){int i=r.first();if(i<0||i==69||!used[i])return i;r.add(matrix[i],r.positive(i));}}
 bool possible(Equation r) const{return reduce(r)!=69;}
 bool insert(Equation r){int i=reduce(r);if(i<0)return true;if(i==69)return false;if(!r.positive(i))r.plus.swap(r.minus);matrix[i]=r;used[i]=true;stack.push_back(i);return true;}
 void restore(int depth){while((int)stack.size()>depth){used[stack.back()]=false;stack.pop_back();}}
};
#endif

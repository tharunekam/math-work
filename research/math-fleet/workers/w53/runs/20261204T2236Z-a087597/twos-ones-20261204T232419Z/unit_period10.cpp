#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using I = int64_t;
// A rational with denominator q^2 and a cyclic decimal digit walk of step one
// must start at some reduced remainder r/q^2 in one of these prefix intervals.
static constexpr I B=10000000000LL;
std::vector<I> words;
void gen(int n,int d,I w){if(n==10){words.push_back(w);return;}for(int e: {d-1,d+1})if(0<=e&&e<10)gen(n+1,e,10*w+e);}
I ceildiv(__int128 a,I b){return (a+b-1)/b;}
I period(I r,I D){I s=r,n=0;int first=-1,prev=-1;do{I z=10*s;int d=z/D;s=z%D;++n;if(prev>=0&&std::abs(d-prev)!=1)return 0;if(first<0)first=d;prev=d;}while(s!=r);return std::abs(first-prev)==1?n:0;}
int main(int argc,char**argv){int Q=argc>1?std::atoi(argv[1]):20000;assert(Q>=1&&Q<=100000);for(int d=0;d<10;d++)gen(1,d,d);I qs=0,intervals=0,candidates=0,primitive=0,hits=0;for(I q=3;q<=Q;q+=2){if(q%5==0)continue;++qs;I D=q*q;for(I w:words){++intervals;I lo=std::max<I>(1,ceildiv((__int128)w*D,B)),hi=std::min(D,ceildiv((__int128)(w+1)*D,B));for(I r=lo;r<hi;r++){++candidates;if(std::gcd(r,q)!=1)continue;++primitive;I p=period(r,D);if(p){++hits;std::cout<<"hit q="<<q<<" r="<<r<<" period="<<p<<'\n';}}}}std::cout<<"Q="<<Q<<" prefixes="<<words.size()<<" denominators="<<qs<<" intervals="<<intervals<<" candidate_states="<<candidates<<" primitive_states="<<primitive<<" hits="<<hits<<'\n';}

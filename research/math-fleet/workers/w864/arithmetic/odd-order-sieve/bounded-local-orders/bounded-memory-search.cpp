#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#ifndef MAX_REMAINING
#define MAX_REMAINING 38
#endif
static_assert(MAX_REMAINING >= 20 && MAX_REMAINING <= 42);
using Word=std::uint64_t;
using Record=std::pair<Word,Word>;
std::vector<unsigned> order;
std::vector<std::string> decimal_prime;
std::vector<std::vector<unsigned>> small_residue;
Word subsets=0, compatible=0;
unsigned order_bound=0;

Word reduce(const std::string& value,Word m){
    Word x=0;
    for(char c:value)x=(10*x+unsigned(c-'0'))%m;
    return x;
}
Word mul(Word x,Word y,Word m){
    if(m < (Word(1)<<31))return x*y%m;
    return Word((__uint128_t(x)*y)%m);
}
Word inverse(Word x,Word m){
    std::int64_t r=m,s=x,a=0,b=1;
    while(s){auto q=r/s;auto t=r-q*s;r=s;s=t;t=a-q*b;a=b;b=t;}
    if(r!=1)throw std::runtime_error("nonunit inversion");
    return Word((a%std::int64_t(m)+std::int64_t(m))%std::int64_t(m));
}
void verify(Word mask){
    for(Word bits=mask;bits;bits&=bits-1){
        int j=__builtin_ctzll(bits);unsigned e=order[j];unsigned rem=2;
        for(Word selected=mask;selected;selected&=selected-1)rem=rem*small_residue[j][__builtin_ctzll(selected)]%e;
        if(rem!=1)return;
    }
    if(mask){std::cout<<mask<<"\n";compatible++;}
}
std::vector<Record> products(const std::vector<std::pair<int,Word>>& unit,int start,int end,Word start_value,Word modulus,bool invert){
    std::vector<Record> entries{{start_value,0}};
    entries.reserve(Word(1)<<(end-start));
    for(int i=start;i<end;i++){
        const Word v=invert?inverse(unit[i].second,modulus):unit[i].second;
        const auto size=entries.size();
        for(size_t j=0;j<size;j++)entries.emplace_back(mul(entries[j].first,v,modulus),entries[j].second|(Word(1)<<unit[i].first));
    }
    return entries;
}
void finish(Word chosen,int start,Word modulus){
    const int n=order.size();subsets+=Word(1)<<(n-start);
    Word fixed=2;
    for(Word bits=chosen;bits;bits&=bits-1)fixed=mul(fixed,reduce(decimal_prime[__builtin_ctzll(bits)],modulus),modulus);
    if(std::gcd(fixed,modulus)!=1)return;
    std::vector<std::pair<int,Word>> unit;
    for(int i=start;i<n;i++){
        auto r=reduce(decimal_prime[i],modulus);
        if(std::gcd(r,modulus)==1)unit.emplace_back(i,r);
    }
    // Store only units. A discarded factor would make 2M noninvertible modulo the pivot orders.
    int middle=(int)unit.size()/2;
    auto left=products(unit,0,middle,inverse(fixed,modulus),modulus,true);
    auto right=products(unit,middle,unit.size(),1,modulus,false);
    std::sort(left.begin(),left.end());
    std::sort(right.begin(),right.end());
    size_t i=0,j=0;
    while(i<left.size()&&j<right.size()){
        if(left[i].first<right[j].first){i++;continue;}
        if(right[j].first<left[i].first){j++;continue;}
        size_t a=i+1,b=j+1;
        while(a<left.size()&&left[a].first==left[i].first)a++;
        while(b<right.size()&&right[b].first==right[j].first)b++;
        for(size_t x=i;x<a;x++)for(size_t y=j;y<b;y++)verify(chosen|left[x].second|right[y].second);
        i=a;j=b;
    }
}
Word bounded_lcm(Word modulus,Word value){
    const Word gain=value/std::gcd(modulus,value);
    // This filter needs any divisor of the selected orders' lcm.
    // The final verify routine checks every selected order in full.
    return modulus<=((Word(1)<<30)/gain) ? modulus*gain : modulus;
}
void enumerate(Word chosen,int start,int depth,Word modulus){
    // An extra pivot avoids enormous equal-residue buckets when several
    // of the largest primes have the same order. The partition remains exact.
    const int remaining=order.size()-start;
    if(depth>=3 && remaining<=MAX_REMAINING && (remaining<=20 || modulus >= (Word(1)<<(remaining-17)))){
        finish(chosen,start,modulus);return;
    }
    subsets++;verify(chosen);
    for(int i=start;i<(int)order.size();i++)enumerate(chosen|(Word(1)<<i),i+1,depth+1,bounded_lcm(modulus,Word(order[i])));
}
int main(){
    int n;std::cin>>n>>order_bound;if(n<1||n>59||order_bound>300)throw std::runtime_error("unsupported input");
    for(int i=0;i<n;i++){unsigned e;std::string p;std::cin>>e>>p;if(e<=1||e>order_bound)throw std::runtime_error("order range");order.push_back(e);decimal_prime.push_back(p);}
    for(auto e:order){std::vector<unsigned> row;for(const auto& p:decimal_prime)row.push_back(reduce(p,e));small_residue.push_back(row);}
    enumerate(0,0,0,1);
    if(subsets!=(Word(1)<<n))throw std::runtime_error("subset partition mismatch");
    std::cerr<<"checked "<<subsets<<" subsets, "<<compatible<<" passing nonempty products\n";
}

#include <cassert>
#include <cstdio>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
using U=unsigned long long;
int main(){std::vector<U> f{0,1},c{1};for(int i=2;i<=67;i++)f.push_back(f[i-1]+f[i-2]);for(int i=0;i<26;i++)c.push_back((__uint128_t)c[i]*(4*i+2)/(i+2));U lo=50014440988673ULL,n=lo,count=0,occ=0,idx=0;unsigned md=9999,ma=9999;std::vector<U> mins;for(int j=0;j<4;j++){char a[100],b[100];sprintf(a,"s%d/packed.tsv",j);sprintf(b,"s%d/witness.tsv",j);FILE*p=fopen(a,"r"),*w=fopen(b,"r");assert(p&&w);for(int i=0;i<2097152;i++){U n1,n2,q;unsigned d,k,s,t;assert(fscanf(p,"%llu%u%u",&n1,&d,&k)==3);assert(fscanf(w,"%llu%u%u%llu",&n2,&s,&t,&q)==4);assert(n1==n2&&n1==n&&d>0&&k>=d&&s>=2&&s<f.size()&&t>=1&&t<c.size()&&q>=3&&q%2&&q+f[s]+c[t]==n);if(d<md){md=d;mins.clear();}if(d==md)mins.push_back(n);ma=std::min(ma,k);occ+=d;idx+=k;n++;count++;}U extra;assert(fscanf(p,"%llu",&extra)==EOF&&fscanf(w,"%llu",&extra)==EOF);fclose(p);fclose(w);}std::cout<<"count "<<count<<" endpoint "<<n-1<<" min_distinct "<<md<<" min_indexed "<<ma<<" occurrences "<<occ<<" indexed "<<idx<<"\n";for(U x:mins)std::cout<<"min "<<x<<"\n";}

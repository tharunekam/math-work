#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using u64 = std::uint64_t;
constexpr unsigned B = 100000;
struct Word { unsigned suffix_diff, first, last, top_diff; };
std::array<Word, B> words;
std::array<bool, 200000> pass;
std::array<bool, 30030> squares;
unsigned diff(unsigned a, unsigned b) { return a > b ? a - b : b - a; }
void init() {
  for (unsigned i=0; i<B; ++i) {
    char digits[6];
    std::snprintf(digits, sizeof digits, "%05u", i);
    unsigned code=0, top=0, start=0;
    while (start<4 && digits[start]=='0') ++start;
    for (unsigned j=1; j<5; ++j) {
      unsigned d=diff(digits[j-1],digits[j]);
      code=code*10+d;
      if (j>start) top=10*top+d;
    }
    words[i]={code,unsigned(digits[0]-'0'),unsigned(digits[4]-'0'),top};
  }
  std::array<bool,10000> tails{};
  for (u64 i=0; i<20000; ++i) tails[i*(i+1)/2%10000]=true;
  for (u64 i=0; i<200000; ++i) pass[i]=tails[words[i*(i+1)/2%B].suffix_diff];
  for (u64 i=0; i<squares.size(); ++i) squares[i*i%squares.size()]=true;
}
u64 transform(u64 m) {
  unsigned chunks[4]; unsigned count=0;
  while (m>=B) { chunks[count++]=m%B; m/=B; }
  u64 ans=words[m].top_diff;
  unsigned last=words[m].last;
  while(count) {
    auto b=words[chunks[--count]];
    ans=B*ans+10000*diff(last,b.first)+b.suffix_diff; last=b.last;
  }
  return ans;
}
int main(int argc,char**argv) {
  if(argc!=3)return 1;
  u64 lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10);
  if(hi>4000000001ULL||lo>hi)return 1;
  init(); unsigned phase=lo%pass.size();
  for(u64 n=lo;n<hi;++n) {
    u64 m=n*(n+1)/2;
    const bool ok=m<B||pass[phase];
    if(++phase==pass.size())phase=0;
    if(!ok)continue;
    u64 d=transform(m),z=8*d+1;
    if(!squares[z%squares.size()])continue;
    u64 s=static_cast<u64>(std::sqrt(static_cast<long double>(z)));
    while((s+1)*(s+1)<=z)++s;
    while(s*s>z)--s;
    if(s*s==z)std::printf("%llu %llu %llu %llu\n",(unsigned long long)n,(unsigned long long)m,(unsigned long long)((s-1)/2),(unsigned long long)d);
  }
}

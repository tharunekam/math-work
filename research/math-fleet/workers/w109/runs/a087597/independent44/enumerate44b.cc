#include <array>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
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
u128 wide_transform(u128 m) {
  constexpr u64 split = 1000000000000000ULL;
  if (m <= UINT64_MAX) return transform(static_cast<u64>(m));
  u64 high = static_cast<u64>(m / split);
  u64 low = static_cast<u64>(m - u128(high) * split);
  unsigned left = words[low / 10000000000ULL].first;
  unsigned w0 = low / 10000000000ULL;
  unsigned w1 = low / B % B;
  unsigned w2 = low % B;
  u64 tail = (10000ull*diff(high%10, left)+words[w0].suffix_diff);
  tail = tail*B + 10000*diff(words[w0].last, words[w1].first)+words[w1].suffix_diff;
  tail = tail*B + 10000*diff(words[w1].last, words[w2].first)+words[w2].suffix_diff;
  return u128(transform(high))*split + tail;
}
int main(int argc,char**argv) {
  if(argc!=3)return 1;
  u64 lo=std::strtoull(argv[1],nullptr,10),hi=std::strtoull(argv[2],nullptr,10);
  if(hi>44000000001ULL||lo>hi)return 1;
  init(); unsigned phase=lo%pass.size();
  u128 m=u128(lo)*(lo+1)/2;
  for(u64 n=lo;n<hi;m+=++n) {
    const bool ok=m<B||pass[phase];
    if(++phase==pass.size())phase=0;
    if(!ok)continue;
    u128 d=wide_transform(m),z=8*d+1;
    if(!squares[z%squares.size()])continue;
    u64 s=static_cast<u64>(std::sqrt(static_cast<long double>(z)));
    while(u128(s+1)*(s+1)<=z)++s;
    while(u128(s)*s>z)--s;
    if(u128(s)*s==z)std::printf("%llu %llu\n",(unsigned long long)n,(unsigned long long)((s-1)/2));
  }
}

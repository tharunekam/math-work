// Independent six-vertex local optimum. A is the link of the first new vertex,
// B the link of the second, and U their common old neighbours.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>

extern "C" void local_six(unsigned old, int *answer) {
  constexpr int size = 1 << 15;
  constexpr unsigned all = size - 1;
  int pair_id[6][6]{};
  int pair_count = 0;
  for (int i=0; i<6; ++i)
    for (int j=i+1; j<6; ++j)
      pair_id[i][j] = pair_count++;
  std::vector<unsigned> forbidden;
  int t=0;
  for (int i=0; i<6; ++i)
    for (int j=i+1; j<6; ++j)
      for (int k=j+1; k<6; ++k,++t)
        if ((old >> t) & 1u)
          forbidden.push_back((1u<<pair_id[i][j]) | (1u<<pair_id[i][k]) | (1u<<pair_id[j][k]));
  std::array<unsigned char,size> best{};
  std::vector<unsigned> legal;
  for (unsigned b=0;b<size;++b) {
    unsigned conflict=0;
    for (auto f:forbidden) if ((f&b)==f) {conflict=f;break;}
    if (!conflict) {
      best[b]=__builtin_popcount(b);
      legal.push_back(b);
    } else {
      // Any legal subset of b must remove at least one edge of this triangle.
      while (conflict) {
        unsigned bit=conflict & -conflict;
        best[b]=std::max(best[b],best[b^bit]);
        conflict^=bit;
      }
    }
  }
  std::fill(answer,answer+5,0);
  for (unsigned u=0;u<64;++u) {
    unsigned inside=0;
    for (int i=0;i<6;++i)
      for (int j=i+1;j<6;++j)
        if ((u>>i)&(u>>j)&1u) inside|=(1u<<pair_id[i][j]);
    int score=0;
    for(auto a:legal) score=std::max(score,static_cast<int>(best[a]+best[all^(inside&a)]));
    for (int h=0;h<=4;++h) answer[h]=std::max(answer[h],score+h*__builtin_popcount(u));
  }
}

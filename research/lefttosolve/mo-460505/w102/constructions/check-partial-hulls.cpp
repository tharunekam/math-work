// Exhaustive cutoff for a partial translation-invariant Steiner operation on F3^7.
// `defect[r]` is the ternary label x+y+z for every pair difference r, or -1.
// Return 1 when a generated hull contains 28 points, 2 when a noncollinear
// hull is fully determined and has an incompatible size. Store an offending seed.
#include <algorithm>
#include <array>
#include <cstdint>
namespace {
constexpr int n=2187;
short add[n][n], sub[n][n], neg[n];
void init() {
 static bool ready=false;
 if (ready) return;
 for (int x=0;x<n;++x) for (int y=0;y<n;++y) {
  int a=x,b=y,s=0;
  for (int p=1;p<n;p*=3) {s+=((a+b)%3)*p;a/=3;b/=3;}
  add[x][y]=s;
 }
 for (int x=0;x<n;++x) neg[x]=add[x][x];
 for (int x=0;x<n;++x) for(int y=0;y<n;++y) sub[x][y]=add[x][neg[y]];
 ready=true;
}
}
extern "C" int check_partial(const short* defect,int* witness) {
 init(); int tick=0; std::array<int,n> marked{}; std::array<short,28> points{};
 for(int a=1;a<n;++a) for(int b=a+1;b<n;++b) {
  if(defect[a]<0 && defect[b]<0 && defect[sub[a][b]]<0) continue;
  // Root the unordered triangle at each of its vertices. Test the smallest sorted
  // pair to avoid three repetitions, including when an affine triple is fixed.
  const int ba=sub[b][a], ab=neg[ba];
  auto before=[a,b](int x,int y){if(x>y)std::swap(x,y);return x<a||(x==a&&y<b);};
  if(before(neg[a],ba)||before(neg[b],ab))continue;
  ++tick; points[0]=0;points[1]=a;points[2]=b;marked[0]=marked[a]=marked[b]=tick;
  int size=3;bool missing=false;
  for(int i=0;i<size;++i)for(int j=0;j<i;++j){
   int x=points[i],y=points[j],d=defect[sub[x][y]];
   if(d<0){missing=true;continue;}
   int z=sub[d][add[x][y]];
   if(marked[z]==tick)continue;
   marked[z]=tick;points[size++]=z;
   if(size==28){witness[0]=a;witness[1]=b;witness[2]=28;return 1;}
  }
  if(!missing&&size>3&&size<27){witness[0]=a;witness[1]=b;witness[2]=size;return 2;}
 }
 return 0;
}

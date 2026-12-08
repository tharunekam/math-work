#define main base_main
#include "subsets-base.cpp"
#undef main
// Independent reference: ternary enumeration of label usage, explicit
// subsets of occupied intervals; no bitset recurrence or band compression.
void sums(int i,U rem,int t,set<int>& d) {
 if(i==(int)labels.size()){d.insert(t);return;}
 sums(i+1,rem,t,d);
 if(rem&bit(i)){sums(i+1,rem,t+labels[i],d);sums(i+1,rem,t+labels[i]+1,d);}
}
bool reference(const B&b,U rem) {
 set<int>d;sums(0,rem,0,d);
 for(int axis=0;axis<2;axis++)for(int t=0;t<S;t++){
  vector<int> runs;int r=0;
  for(int i=0;i<=S;i++) {if(i<S&&cell(b,axis?t:i,axis?i:t))r++;else if(r){runs.push_back(r);r=0;}}
  // A set of explicit integer sums prevents exponential duplicate work.
  set<int> u{0};for(int v:runs){vector<int> a(u.begin(),u.end());for(int k:a)u.insert(k+v);}
  for(int k:u)if(!d.count(k))return false;
 }
 return true;
}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612081935ULL);int strict=0,yes=0,no=0;
 for(int i=0;i<1000;i++){
  labels.clear();for(int j=0;j<1+(i%8);j++)labels.push_back(1+g()%15);U rem=g()&(bit(labels.size())-1);B b{};
  if(i%2==0){ // true positive boards consisting of disjoint rectangles from remaining labels
   for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;T t{n,20*j,20,w,h};flip(b,t);}
  }else{for(int y=0;y<16;y++)for(int x=0;x<24;x++)if(g()%3==0)b[y][x/64]|=bit(x%64);}
  bool a=reference(b,rem), z=unionSubsetsLine(b,rem);assert(a==z);assert(!z||compressedLine(b,rem));if(i%2==0)assert(z);strict+=compressedLine(b,rem)&&!z;(z?yes:no)++;
 }
 // Strict separation even with every individual horizontal and vertical run attainable.
 labels={2};B b{};for(int y=0;y<2;y++)for(int x:{0,1,4,5})b[y][0]|=bit(x);assert(compressedLine(b,1)&&!unionSubsetsLine(b,1)&&!reference(b,1));
 cout<<"comparisons=1000 positive_controls=500 pass="<<yes<<" fail="<<no<<" strict_random="<<strict<<" explicit_strict=1\n";
}

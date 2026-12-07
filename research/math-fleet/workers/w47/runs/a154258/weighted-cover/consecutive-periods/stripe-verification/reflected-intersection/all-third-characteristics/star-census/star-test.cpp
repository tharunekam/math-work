#define main census_main
#include "star.cpp"
#undef main
#include <array>
#include <cstdlib>
unsigned seed=59721721;
unsigned randomword(){seed=1664525u*seed+1013904223u;return seed;}
Field histogram(const std::vector<U>& a,U generic){Field f;f.p=a.size();std::map<U,U> hist;for(U v:a)if(v>generic)hist[v]++;for(auto z:hist){f.value.push_back(z.first);f.count.push_back(z.second);}f.finish();return f;}
int main(){const U S=32,G=4;unsigned total=0;for(unsigned nt=0;nt<384;nt++){
 std::vector<std::vector<U>> vals(8);std::vector<Field> fs;std::array<U,11> pick{};pick[8]=pick[9]=pick[10]=G;
 for(auto& v:vals){unsigned sz=1+randomword()%3;for(unsigned j=0;j<sz;j++)v.push_back(std::max<U>(G,randomword()%20));fs.push_back(histogram(v,G));}
 auto fast=starCount({fs[5],fs[6],fs[7]},{maxField(fs[1],fs[2]),fs[3],fs[4]},fs[0],S);unsigned brute=0;
 auto forbidden=[](int a,int b){return (a==0&&b>=1&&b<=4)||(a==1&&b==2);};
 auto visit=[&](auto&& self,int n)->void{if(n<8){for(U v:vals[n]){pick[n]=v;self(self,n+1);}return;}total++;
  for(int i=0;i<11;i++)for(int j=i+1;j<11;j++)for(int k=j+1;k<11;k++){if(forbidden(i,j)||forbidden(i,k)||forbidden(j,k))continue;if(pick[i]+pick[j]+pick[k]>=S)return;}brute++;};visit(visit,0);
 if(fast!=brute){std::cerr<<nt<<" disagreement "<<fast<<" "<<brute<<"\n";return 1;}
 }std::cout<<"384 exhaustive exact histograms, "<<total<<" explicit residue tuples pass\n";}

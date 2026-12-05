// Independent exact verifier. First quotient simple graphs Q on the six low
// vertices. For each Q, compute the score as a degree-two polynomial in the
// 20 old triple indicators. Exhaust all tetrahedron-free old families.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using I=long long;
int main(){
 std::array<I,60>w{};for(auto &v:w)if(!(std::cin>>v))return 1;for(int i=36;i<60;i++)if(w[i]<0)return 2;
 std::array<unsigned,20>T{};std::array<unsigned,15>P{};unsigned ti=0,ei=0;
 for(unsigned i=0;i<64;i++){int c=__builtin_popcount(i);if(c==3)T[ti++]=i;if(c==2)P[ei++]=i;}
 int pow[4]={1,5,35,455};
 std::array<unsigned,64> pairid{},trid{};for(int j=0;j<15;j++)pairid[P[j]]=1u<<j;for(int j=0;j<20;j++)trid[T[j]]=1u<<j;
 std::vector<unsigned>obstructions;for(unsigned s=0;s<64;s++)if(__builtin_popcount(s)==4){unsigned bits=0;for(auto t:T)if((s&t)==t)bits|=trid[t];obstructions.push_back(bits);}
 std::vector<bool>free(1<<20,true);for(unsigned f=0;f<(1<<20);f++)for(auto h:obstructions)if((f&h)==h){free[f]=false;break;}
 std::vector<std::array<unsigned,15>> transforms;std::array<int,6>pi={0,1,2,3,4,5};
 do{std::array<unsigned,15>row{};for(int j=0;j<15;j++){unsigned s=0;for(int v=0;v<6;v++)if(P[j]>>v&1)s|=1u<<pi[v];row[j]=pairid[s];}transforms.push_back(row);}while(std::next_permutation(pi.begin(),pi.end()));
 std::vector<bool> crossed(1<<15);I maxAll=-9999999999999LL;uint64_t lowQCases=0,totalLabeled=0,totalAttaining=0;unsigned argQ=0,argF=0,classes=0;std::vector<I>dp(1<<20);
 for(unsigned q=0;q<(1u<<15);q++){if(crossed[q])continue;classes++;unsigned orbit=0;
  for(auto &p:transforms){unsigned next=0;for(unsigned m=q;m;m&=m-1)next|=p[__builtin_ctz(m)];if(!crossed[next]){crossed[next]=true;orbit++;}}
  unsigned allowed=(1u<<20)-1;
  for(int i=0;i<20;i++){unsigned e=0;for(unsigned b:P)if((b&T[i])==b)e|=pairid[b];if((q&e)==e)allowed^=1u<<i;}
  I C=0,A[20]{},B[20][20]{};
  for(int i=0;i<20;i++)for(unsigned r=T[i];r;r&=r-1){
   unsigned root=r&-r,ab=T[i]^root;int qab=(q&pairid[ab])!=0,qrt=0;
   I Qtotal=0,Qdegree=0;
   for(int j=0;j<15;j++)if(q>>j&1){unsigned edge=P[j];int ext=__builtin_popcount(edge&~T[i]);Qtotal+=pow[ext];if(edge&root){Qdegree+=pow[ext];if(ext==0)qrt++;}}
   int flag=3*qab+qrt;
   I prevC=0,prevL[20]{};
   for(int f=0;f<=1;f++){
    int k=flag+f*6;
    I constv=-472*w[k]+(Qtotal-102)*w[12+k]+(Qdegree-90)*w[24+k]+(10-qab)*w[36+k]+(Qdegree-10)*w[48+k];
    if(f==0){C+=constv;prevC=constv;}else A[i]+=constv-prevC;
    for(int j=0;j<20;j++){
     unsigned t=T[j];I l=pow[__builtin_popcount(t&~T[i])]*(w[k]+((t&root)?w[24+k]:0)-((t&ab)==ab?w[36+k]:0));
     if(f==0){A[j]+=l;prevL[j]=l;}else if(i==j)A[i]+=l-prevL[j];else{B[i][j]+=l-prevL[j];B[j][i]+=l-prevL[j];}
    }
   }
  }
  I row[20][2][1024]{};
  for(int i=0;i<20;i++)for(int half=0;half<2;half++)for(int m=1;m<1024;m++)row[i][half][m]=row[i][half][m&(m-1)]+B[i][half*10+__builtin_ctz((unsigned)m)];
  unsigned f=0;I best=-9999999999999LL;uint64_t count=0,cases=0;unsigned arg=0;
  do{
   if(!f)dp[f]=C;else{int bit=__builtin_ctz(f);unsigned rest=f&(f-1);dp[f]=dp[rest]+A[bit]+row[bit][0][rest&1023]+row[bit][1][rest>>10];}
   if(free[f]){cases++;if(dp[f]>best){best=dp[f];arg=f;count=1;}else if(dp[f]==best)count++;}
   f=(f-allowed)&allowed;
  }while(f);
  lowQCases+=cases;totalLabeled+=orbit*cases;
  if(best>maxAll){maxAll=best;argQ=q;argF=arg;totalAttaining=orbit*count;}else if(best==maxAll)totalAttaining+=orbit*count;
  std::cout<<q<<" "<<orbit<<" "<<cases<<" "<<best<<" "<<arg<<" "<<count<<"\n";
 }
 std::cerr<<"graph_types="<<classes<<" cases="<<lowQCases<<" all_labelled="<<totalLabeled<<" maximum="<<maxAll<<" labelled_at_maximum="<<totalAttaining<<" arg_graph="<<argQ<<" arg_triples="<<argF<<"\n";
 return classes!=156||maxAll>=0;
}

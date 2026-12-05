#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using Mask=unsigned;
struct Search {
 int b,d;
 std::uint64_t states=0,finals=0,fullrank=0,link_tests=0;
 std::vector<std::unordered_set<std::string>> seen;
 std::vector<Mask> answer,answer_link;
 std::uint64_t binary_candidates=0,ternary_failures=0;
 explicit Search(int count,int width):b(count),d(width),seen(count+1){}
 static Mask low(Mask x){return x&-x;}
 static int rank(const std::vector<Mask>& words){
   std::array<Mask,16> piv{};int r=0;
   for(Mask a:words)while(a){int j=std::countr_zero(a);if(!piv[j]){piv[j]=a;++r;break;}a^=piv[j];}
   return r;
 }
 std::vector<Mask> facets(const std::string& sig,int count)const{
   std::vector<Mask> out(count);
   for(unsigned v=0;v<sig.size();++v)
     for(int i=0;i<count;++i)if((unsigned char)sig[v]&(1u<<i))out[i]|=1u<<v;
   return out;
 }
 bool test(const std::vector<Mask>& A){
   ++finals;
   std::vector<std::pair<Mask,Mask>> rows;
   for(int i=0;i<b;++i)for(Mask x=A[i];x;x-=low(x)){
     Mask r=A[i]^low(x);
     auto it=std::find_if(rows.begin(),rows.end(),[&](auto a){return a.first==r;});
     if(it==rows.end())rows.emplace_back(r,1u<<i);else it->second|=1u<<i;
   }
   std::vector<Mask> shared,word,L;
   for(auto [r,v]:rows){if(std::has_single_bit(v))L.push_back(r);else{shared.push_back(r);word.push_back(v);}}
   if((int)shared.size()<b||rank(word)<b)return false;
   ++fullrank;
   std::vector<Mask> remain;
   auto iter=[&](auto&& self,unsigned i)->bool {
     if(remain.size()+shared.size()-i<(unsigned)b)return false;
     if(i<shared.size()){
       remain.push_back(word[i]);if(self(self,i+1))return true;remain.pop_back();
       L.push_back(shared[i]);if(self(self,i+1))return true;L.pop_back();return false;
     }
     if(rank(remain)!=b)return false;
     ++link_tests;
     std::vector<Mask> facets;
     for(Mask f:L)for(Mask x=f;x;x-=low(x))facets.push_back(f^low(x));
     std::sort(facets.begin(),facets.end());
     for(unsigned j=0;j<facets.size();){
       unsigned t=j+1;while(t<facets.size()&&facets[t]==facets[j])++t;
       if(t==j+1)return false;j=t;
     }
     ++binary_candidates;
     std::array<std::array<int,8>,8> ternary{};
     int rank3=0;
     for (auto [ridge,support] : rows) {
       if (std::find(L.begin(),L.end(),ridge)!=L.end()) continue;
       std::array<int,8> row{};
       for (int j=0;j<b;j++) if (support&(1u<<j)) {
         Mask vertex=A[j]^ridge;
         row[j]=(std::popcount(A[j]&(vertex-1))%2==0) ? 1 : 2;
       }
       for(int j=0;j<b;j++) if (row[j]) {
         if (!ternary[j][j]) {
           if(row[j]==2)for(int t=j;t<b;t++)row[t]=2*row[t]%3;
           ternary[j]=row;
           ++rank3;
           break;
         }
         int coeff=row[j];
         for(int t=j;t<b;t++)row[t]=(row[t]+6-coeff*ternary[j][t])%3;
       }
     }
     if(rank3!=b){
       ++ternary_failures;
       std::cout<<"profile";
       for(Mask face:A)std::cout<<" "<<face;
       std::cout<<" |";
       for(Mask ridge:L)std::cout<<" "<<ridge;
       std::cout<<"\n";
       return false;
     }
     answer=A;answer_link=L;return true;
   };
   return iter(iter,0);
 }
 bool extend(const std::string& sig,int count){
   const int left=b-count;
   int common=std::count(sig.begin(),sig.end(),(char)((1u<<count)-1));
   if(common>left)return false;
   if(count<b && !seen[count].insert(sig).second)return false;
   ++states;
   auto A=facets(sig,count);
   if(!left)return test(A);
   const Mask active=(1u<<sig.size())-1;
   std::unordered_set<std::string> nextstates;
   for(Mask f:A)for(Mask a=f;a;a-=low(a))
     for(Mask z=(active&~f)|(1u<<sig.size());z;z-=low(z)){
       Mask face=(f^low(a))|low(z);
       if(std::find(A.begin(),A.end(),face)!=A.end())continue;
       std::string next=sig;
       if(face&~active)next.push_back(0);
       for(unsigned v=0;v<next.size();++v)if(face&(1u<<v))
         next[v]=(char)((unsigned char)next[v]|(1u<<count));
       std::sort(next.begin(),next.end());
       if(nextstates.insert(next).second && extend(next,count+1))return true;
     }
   return false;
 }
 int run(){
   if(b<5||b>8||d<2||d>b-2)return 2;
   std::string seed(d-1,(char)7);seed.push_back(1);seed.push_back(2);seed.push_back(4);
   std::sort(seed.begin(),seed.end());
   bool found=extend(seed,3);
   std::cout<<"{\"degree\":"<<b<<",\"rank\":"<<d<<",\"states\":"<<states
     <<",\"finals\":"<<finals<<",\"full_rank\":"<<fullrank<<",\"link_tests\":"<<link_tests
     <<",\"binary_candidates\":"<<binary_candidates<<",\"ternary_failures\":"<<ternary_failures<<",\"state\":\""<<(found?"found":"excluded")<<"\",\"facets\":[";
   for(unsigned i=0;i<answer.size();++i)std::cout<<(i?",":"")<<answer[i];
   std::cout<<"],\"link\":[";
   for(unsigned i=0;i<answer_link.size();++i)std::cout<<(i?",":"")<<answer_link[i];
   std::cout<<"]}\n";return 0;
 }
};
int main(int argc,char**argv){return argc==3?Search(std::atoi(argv[1]),std::atoi(argv[2])).run():2;}

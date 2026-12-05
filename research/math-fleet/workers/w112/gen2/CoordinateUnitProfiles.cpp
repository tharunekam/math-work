#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <map>
#include <random>
#include <string>
#include <unordered_set>
#include <vector>
using Mask=unsigned;
struct Search {
 int b,d;
 std::uint64_t states=0,finals=0,fullrank=0,link_tests=0;
 std::vector<std::unordered_set<std::u16string>> seen;
 std::vector<Mask> answer,answer_link;
 std::uint64_t binary_candidates=0,ternary_failures=0,units=0,nonprimitive=0;
 explicit Search(int count,int width):b(count),d(width),seen(count+1){}
 static Mask low(Mask x){return x&-x;}
 static int rank(const std::vector<Mask>& words){
   std::array<Mask,16> piv{};int r=0;
   for(Mask a:words)while(a){int j=std::countr_zero(a);if(!piv[j]){piv[j]=a;++r;break;}a^=piv[j];}
   return r;
 }
 std::vector<Mask> facets(const std::u16string& sig,int count)const{
   std::vector<Mask> out(count);
   for(unsigned v=0;v<sig.size();++v)
     for(int i=0;i<count;++i)if((unsigned)sig[v]&(1u<<i))out[i]|=1u<<v;
   return out;
 }
 void certificate(const char* kind,const std::vector<Mask>& facets,const std::vector<Mask>& link,
                  const std::vector<Mask>& chosen)const{
   std::cout<<kind;
   for(auto face:facets)std::cout<<" "<<face;
   std::cout<<" |";
   for(auto face:link)std::cout<<" "<<face;
   std::cout<<" |";
   for(auto face:chosen)std::cout<<" "<<face;
   std::cout<<"\n";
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
     std::array<std::array<int,9>,9> ternary{};
     int rank3=0;
     for (auto [ridge,support] : rows) {
       if (std::find(L.begin(),L.end(),ridge)!=L.end()) continue;
       std::array<int,9> row{};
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
     if(rank3!=b){++ternary_failures;certificate("ternary",A,L,{});return false;}
     std::vector<std::array<long long,9>> physical;
     std::vector<Mask> supports,retained;
     for(auto [ridge,support]:rows){
       if(std::find(L.begin(),L.end(),ridge)!=L.end())continue;
       std::array<long long,9> row{};
       for(int j=0;j<b;j++)if(support&(1u<<j)){
         Mask vertex=A[j]^ridge;
         row[j]=std::popcount(A[j]&(vertex-1))%2==0?1:-1;
       }
       physical.push_back(row);supports.push_back(support);retained.push_back(ridge);
     }
     auto determinant=[&](const std::vector<unsigned>& selected){
       std::vector<std::array<long long,9>> mat;
       for(auto j:selected)mat.push_back(physical[j]);
       long long prev=1,sg=1;
       for(int k=0;k+1<b;k++){
         int pivot=k;while(pivot<b && !mat[pivot][k])pivot++;
         if(pivot==b)return 0ll;
         if(pivot!=k){std::swap(mat[k],mat[pivot]);sg=-sg;}
         for(int i=k+1;i<b;i++)for(int j=k+1;j<b;j++)
           mat[i][j]=(mat[k][k]*mat[i][j]-mat[i][k]*mat[k][j])/prev;
         prev=mat[k][k];
       }
       return sg*mat[b-1][b-1];
     };
     auto basis_add=[](std::array<Mask,9>& p,Mask word){
       while(word){int j=std::countr_zero(word);if(!p[j]){p[j]=word;return true;}word^=p[j];}
       return false;
     };
     std::vector<unsigned> selected;
     std::array<Mask,9> binary{};
     for(unsigned j=0;j<supports.size();j++)if(basis_add(binary,supports[j]))selected.push_back(j);
     auto mark_unit=[&](){
       std::vector<Mask> chosen;for(unsigned j:selected)chosen.push_back(retained[j]);
       certificate("unit",A,L,chosen);++units;
     };
     if(std::llabs(determinant(selected))==1){mark_unit();return false;}
     selected.clear();long long divisor=0;
     auto find_basis=[&](auto&& self,unsigned first, std::array<Mask,9> piv)->bool{
       if((int)selected.size()==b){
         long long det=std::llabs(determinant(selected));divisor=std::gcd(divisor,det);
         return det==1;
       }
       for(unsigned j=first;j+((unsigned)b-selected.size())<=supports.size();++j){
         auto trial=piv;
         if(!basis_add(trial,supports[j]))continue;
         selected.push_back(j);
         if(self(self,j+1,trial))return true;
         selected.pop_back();
       }
       return false;
     };
     if(find_basis(find_basis,0,{})){mark_unit();return false;}
     if(divisor!=1){
       // The odd minors alone need not determine the integral gcd. An even
       // minor can avoid an odd prime. Check full rank modulo a divisor first.
       long long prime=2;while(prime*prime<=divisor && divisor%prime)++prime;
       if(divisor%prime)prime=divisor;
       std::array<std::array<long long,9>,9> piv{};
       int rk=0;
       for(auto row:physical){
         for(int j=0;j<b;j++){row[j]=(row[j]%prime+prime)%prime;}
         for(int j=0;j<b;j++)if(row[j]){
           if(!piv[j][j]){piv[j]=row;rk++;break;}
           auto v=row[j],u=piv[j][j];
           for(int t=j;t<b;t++)row[t]=((u*row[t]-v*piv[j][t])%prime+prime)%prime;
         }
       }
       if(rk<b){++nonprimitive;return false;}
     }
     answer=A;answer_link=L;return true;
   };
   return iter(iter,0);
 }
 // Forget the order of the three root facets and of the remaining facets.
 // The induced two vertex-degree statistics and marked intersection sizes
 // canonically partition the facet indices before permuting the tied groups.
 std::u16string canonical(const std::u16string& sig,int count)const{
   auto sets=facets(sig,count);
   std::map<std::vector<int>,std::vector<int>> colors;
   for(int j=0;j<count;j++){
     std::vector<int> vertex_colors,intersections;
     for(unsigned v=0;v<sig.size();v++)if(sets[j]&(1u<<v))
       vertex_colors.push_back(16*std::popcount((unsigned)sig[v]&7u)+std::popcount((unsigned)sig[v]));
     for(int i=0;i<count;i++)if(i!=j)
       intersections.push_back((i<3?0:16)+std::popcount(sets[j]&sets[i]));
     std::sort(vertex_colors.begin(),vertex_colors.end());std::sort(intersections.begin(),intersections.end());
     std::vector<int> key{j<3?0:1};
     key.insert(key.end(),vertex_colors.begin(),vertex_colors.end());
     key.insert(key.end(),intersections.begin(),intersections.end());
     colors[key].push_back(j);
   }
   std::vector<std::vector<int>> groups;for(auto& [color,indices]:colors)groups.push_back(indices);
   std::vector<int> order;std::u16string best;
   auto visit=[&](auto&& self,unsigned i)->void{
     if(i<groups.size()){
       auto &group=groups[i];
       do{
         order.insert(order.end(),group.begin(),group.end());self(self,i+1);
         order.resize(order.size()-group.size());
       }while(std::next_permutation(group.begin(),group.end()));
       return;
     }
     std::u16string candidate=sig;
     for(auto& v:candidate){unsigned val=0;for(int t=0;t<count;t++)val|=((v>>order[t])&1u)<<t;v=(char16_t)val;}
     std::sort(candidate.begin(),candidate.end());
     if(best.empty()||candidate<best)best=candidate;
   };
   visit(visit,0);return best;
 }
 bool extend(const std::u16string& sig,int count){
   const int left=b-count;
   int common=std::count(sig.begin(),sig.end(),(char16_t)((1u<<count)-1));
   if(common>left)return false;
   if(count<b && !seen[count].insert(count>=4?canonical(sig,count):sig).second)return false;
   ++states;
   auto A=facets(sig,count);
   if(!left)return test(A);
   const Mask active=(1u<<sig.size())-1;
   std::unordered_set<std::u16string> nextstates;
   for(Mask f:A)for(Mask a=f;a;a-=low(a))
     for(Mask z=(active&~f)|(1u<<sig.size());z;z-=low(z)){
       Mask face=(f^low(a))|low(z);
       if(std::find(A.begin(),A.end(),face)!=A.end())continue;
       std::u16string next=sig;
       if(face&~active)next.push_back(0);
       for(unsigned v=0;v<next.size();++v)if(face&(1u<<v))
         next[v]=(char16_t)((unsigned)next[v]|(1u<<count));
       std::sort(next.begin(),next.end());
       if(nextstates.insert(next).second && extend(next,count+1))return true;
     }
   return false;
 }
 int run(){
   if(b<5||b>9||d<2||d>b-2)return 2;
   std::u16string seed(d-1,(char16_t)7);seed.push_back(1);seed.push_back(2);seed.push_back(4);
   std::sort(seed.begin(),seed.end());
   bool found=extend(seed,3);
   std::cout<<"{\"degree\":"<<b<<",\"rank\":"<<d<<",\"states\":"<<states
     <<",\"finals\":"<<finals<<",\"full_rank\":"<<fullrank<<",\"link_tests\":"<<link_tests
     <<",\"binary_candidates\":"<<binary_candidates<<",\"ternary_failures\":"<<ternary_failures<<",\"unit_profiles\":"<<units<<",\"nonprimitive\":"<<nonprimitive<<",\"state\":\""<<(found?"found":"excluded")<<"\",\"facets\":[";
   for(unsigned i=0;i<answer.size();++i)std::cout<<(i?",":"")<<answer[i];
   std::cout<<"],\"link\":[";
   for(unsigned i=0;i<answer_link.size();++i)std::cout<<(i?",":"")<<answer_link[i];
   std::cout<<"]}\n";return 0;
 }
};
int main(int argc,char**argv){return argc==3?Search(std::atoi(argv[1]),std::atoi(argv[2])).run():2;}

#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <string>
using I=std::int64_t;

// Group all q for which floor(z/q) is identical, and count the integers
// in that quotient interval by residue without visiting them individually.
I pw(int base,int k){I out=1;while(k-- >0)out*=base;return out;}
I product(I n){I out=1;while(n){out*=n%10;n/=10;}return out;}
int padded(int n,int s){int out=1;while(s-- >0){out*=n%10;n/=10;}return out;}
int main(int argc,char**argv){
 if(argc!=6 && argc!=7)return 2;
 int p=std::stoi(argv[1]),s=std::stoi(argv[2]),mod=pw(10,s);
 I unit=pw(9,p+s);
 std::ifstream budgets(argv[3]),candidates(argv[4]);std::ofstream out(argv[5]),witness;
 if(argc==7)witness.open(argv[6]);
 std::map<int,std::vector<std::pair<I,I>>> splits;int band;I cut,allow;
 while(budgets>>cut>>band>>allow)if(cut>=10000)splits[band].emplace_back(cut,allow);
 std::map<I,std::vector<int>> query;I z;int r;
 while(candidates>>z>>r)query[z].push_back(r);
 std::map<int,std::vector<int>> weights;
 for(const auto &entry:query)for(int a:entry.second)if(!weights.count(a))weights.emplace(a,std::vector<int>(mod));
 // Generate every possible low-digit product, then keep only requested endings.
 std::vector<int> pad(mod);
 for(int a=0;a<mod;a++)pad[a]=padded(a,s);
 for(int q=0;q<mod;q++)for(int a=0;a<mod;a++){
   int res=static_cast<int>(I(q)*a%mod);
   auto it=weights.find(res);
   if(it!=weights.end())it->second[q]=std::max(it->second[q],pad[a]);
 }
 std::map<int,I> caps;
 for(auto &[res,w]:weights){
   if(res%2)caps[res]=std::min(unit*8/9,unit/pw(9,s)*pad[res]);
   else{
     I best=0;
     for(int a=res/2;a<mod;a+=mod/2)best=std::max(best,I(8+(2*a)/mod)*pad[res]+4*pad[a]);
     caps[res]=std::min((unit/81)*(res%4?88:86),unit/pw(9,s+1)*best);
   }
 }
 I attempted=0,left=0;
 for(auto &[v,rows]:query){
   int y=v/pw(10,p-2);
   std::vector<I> delta(mod+1),counts(mod);
   I common=0,l=1;
   std::map<int,bool> active;for(int h:rows)active[h]=true;
   attempted+=active.size();
   for(auto [limit,maximum]:splits[y]){
     for(;l<limit;){
       I quotient=v/l,hi=quotient?std::min(limit-1,v/quotient):limit-1;
       I len=hi-l+1;I w=product(quotient);
       common+=(len/mod)*w;
       int a=l%mod,b=a+(len%mod);
       if(b<=mod){delta[a]+=w;delta[b]-=w;}
       else{delta[a]+=w;delta[mod]-=w;delta[0]+=w;delta[b-mod]-=w;}
       l=hi+1;
     }
     I d=common;
     for(int j=0;j<mod;j++){d+=delta[j];counts[j]=d;}
     for(auto &[res,still]:active)if(still || witness.is_open()){
       const auto &ws=weights.at(res);I sum=0;
       for(int j=0;j<mod;j++)sum+=counts[j]*ws[j];
       I pair=I(product(v))*ws[1]+I(product(v/2))*ws[2];
       I corrected=sum-pair+std::min(pair,caps.at(res));
       if(corrected<=maximum){
         still=false;
         if(witness.is_open())witness<<v<<' '<<res<<' '<<limit<<' '<<sum<<' '<<pair<<' '<<caps.at(res)<<' '<<corrected<<' '<<maximum<<' '<<(maximum-corrected)<<'\n';
       }
     }
   }
   for(auto [res,still]:active)if(still){out<<v<<' '<<res<<'\n';left++;}
 }
 std::cout<<"prefixes "<<query.size()<<" cases "<<attempted<<" unresolved "<<left<<"\n";
}

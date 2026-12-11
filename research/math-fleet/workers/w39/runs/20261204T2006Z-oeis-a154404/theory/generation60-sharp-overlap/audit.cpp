#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <functional>
#include <iostream>
#include <set>
#include <vector>
using V=std::vector<int>;
using Cnt=std::array<int,4>;
void enumerate(std::set<V>&s,V&v,const std::vector<std::array<int,2>>&types,int d,int a,int e,int lo){
 if(int(v.size())==d){V w=v;std::sort(w.begin(),w.end());s.insert(w);return;}
 for(int i=lo;i<int(types.size());i++){auto [u,b]=types[i];if(u>a||b>e)continue;v.push_back(std::min(9,4*u+b));enumerate(s,v,types,d,a-u,e-b,i);v.pop_back();}
}
std::vector<V> profiles(int d,int a,int e){
 std::vector<std::array<int,2>>types;for(int u=0;u<=a;u++)for(int b=0;b<=e;b++)types.push_back({u,b});V w;std::set<V>s;enumerate(s,w,types,d,a,e,0);std::vector<V> r;
 for(const auto&x:s){bool dominated=false;for(const auto&y:s){if(x==y)continue;bool yes=true;for(int i=0;i<d;i++)if(x[i]>y[i]){yes=false;break;}if(yes){dominated=true;break;}}if(!dominated)r.push_back(x);}
 for(const auto&x:s){bool yes=false;for(const auto&y:r){bool le=true;for(int i=0;i<d;i++)if(x[i]>y[i]){le=false;break;}if(le){yes=true;break;}}assert(yes);}
 std::cout<<"profiles "<<d<<' '<<s.size()<<' '<<r.size()<<'\n';return r;
}
int charge(const Cnt&c,int t){return 6*c[1]*std::min(1,t)+3*c[2]*std::min(2,t)+2*c[3]*std::min(3,t);}
int cap(const std::vector<Cnt>&x,int B){V dp(B+1,-100000);dp[0]=0;for(auto&c:x){V next(B+1,-100000);for(int used=0;used<=B;used++)for(int t=0;used+t<=B;t++)next[used+t]=std::max(next[used+t],dp[used]+charge(c,t));dp.swap(next);}return *std::max_element(dp.begin(),dp.end());}
struct Choice{V list;int charge;};
std::vector<Choice> allchoices(const std::vector<Cnt>&lines,int budget,int limit){
 std::vector<Choice> out;V list;
 // No pruning by prospective marginal charge: enumerate every multiset, count the exact charge once.
 std::function<void(int,int)> rec=[&](int first,int n){if(!n){int z=0;for(int i=0,j;i<budget;i=j){j=i+1;while(j<budget&&list[j]==list[i])j++;z+=charge(lines[list[i]],j-i);}if(z>=limit)out.push_back({list,z});return;}for(int i=first;i<int(lines.size());i++){list.push_back(i);rec(i,n-1);list.pop_back();}};rec(0,budget);return out;
}
int verify(const V&a,const V&b,const V&c,const std::vector<Cnt>&ab,const std::vector<Cnt>&ac,int base,int qa,int qb,int qc){
 const int target=204,need=6*(base-target+1)-12;
 auto aa=allchoices(ab,5,need-qb-qc),cc=allchoices(ac,2,need-qa-qc);long long pairs=0;int largest=0;
 int k[6][10][12]{};for(int i=0;i<6;i++)for(int j=0;j<10;j++)for(int l=0;l<12;l++){int s=a[i]+b[j]+c[l];if(s<9)k[i][j][l]=(12-s)/4;}
 for(auto&u:aa){int x[6][10]{};for(int z:u.list)x[z/10][z%10]++;for(auto&v:cc){if(u.charge+v.charge+qc<need)continue;pairs++;int y[6][12]{};for(int z:v.list)y[z/12][z%12]++;
   std::array<int,7> dp;dp.fill(-100000);dp[0]=0;int already=0;
   for(int j=0;j<10;j++)for(int l=0;l<12;l++){Cnt residual{};for(int i=0;i<6;i++)if(k[i][j][l]){int r=k[i][j][l]-x[i][j]-y[i][l];if(r<=0)already++;else residual[r]++;}
    std::array<int,7> next;next.fill(-100000);for(int old=0;old<=6;old++)for(int t=0;t+old<=6;t++){int gain=0;for(int r=1;r<=std::min(3,t);r++)gain+=residual[r];next[old+t]=std::max(next[old+t],dp[old]+gain);}dp=next;
   }
   largest=std::max(largest,already+*std::max_element(dp.begin(),dp.end())+2);
 }}
 int result=std::min(target,base-largest);std::cout<<"conditional base "<<base<<" certified "<<result<<" AB "<<aa.size()<<" AC "<<cc.size()<<" pairs "<<pairs<<'\n';assert(result>=target);return result;
}
int main(){auto a=profiles(6,4,6),b=profiles(10,4,7),c=profiles(12,5,6);assert(a.size()==103&&b.size()==197&&c.size()==183);long long checks=0;int oldbest=720,nearcases=0,conditionals=0;std::ofstream near("audit-near.tsv");
 for(auto&x:a)for(auto&y:b)for(auto&z:c){int g=0;std::array<int,60> ca{};std::array<int,72> cb{};std::array<int,120> cc{};for(int i=0;i<6;i++)for(int j=0;j<10;j++)for(int l=0;l<12;l++){int s=x[i]+y[j]+z[l];if(s>=9)continue;g++;int h=6/((12-s)/4);ca[i*10+j]+=h;cb[i*12+l]+=h;cc[j*12+l]+=h;}int prior=g-(5**std::max_element(ca.begin(),ca.end())+2**std::max_element(cb.begin(),cb.end())+6**std::max_element(cc.begin(),cc.end())+12)/6;oldbest=std::min(oldbest,prior);checks++;if(prior>=204)continue;nearcases++;
  std::vector<Cnt> ab(60),ac(72),bc(120);for(int i=0;i<6;i++)for(int j=0;j<10;j++)for(int l=0;l<12;l++){int s=x[i]+y[j]+z[l];if(s>=9)continue;int h=(12-s)/4;ab[i*10+j][h]++;ac[i*12+l][h]++;bc[j*12+l][h]++;}
  int qa=cap(ab,5),qb=cap(ac,2),qc=cap(bc,6),capped=g-(qa+qb+qc+12)/6;if(capped>=204)continue;conditionals++;near<<prior<<' '<<capped<<' '<<capped;for(auto&v:{x,y,z})for(int t:v)near<<' '<<t;near<<'\n';verify(x,y,z,ab,ac,g,qa,qb,qc);
 }
 assert(checks==3713253&&oldbest==194&&nearcases==6&&conditionals==5);near.close();assert(near.good());std::cout<<"checks "<<checks<<" old "<<oldbest<<" near "<<nearcases<<" conditional "<<conditionals<<" guaranteed 204\n";
}

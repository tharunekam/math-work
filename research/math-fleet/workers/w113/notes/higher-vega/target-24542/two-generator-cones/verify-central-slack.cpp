#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>
using V=std::array<int,12>;
using Edge=std::pair<int,int>;
struct Half { V y{},dy{}; long long diag; };
bool edge(int i,int j) {
 if(i>j)std::swap(i,j);
 if(i==j)return false;
 if(j<8)return j-i>=3&&j-i<=5;
 if(i<8)return j<14&&(j-8)%3==i/3;
 if(j<14)return j-i==1||j-i==5;
 return i<14?(i-8)%2==j-14:(i==14&&j==15);
}
long long sum(const V&v){return std::accumulate(v.begin(),v.end(),0LL);}
Half decode(const V&v,uint16_t code,const std::vector<Edge>&edges) {
 const int M=code/13,p=code%13;assert(M<4096&&!(M>>p&1));Half h{};
 for(int k=0;k<12;++k)if(M>>k&1)h.y[k]=2*v[k];
 if(p<12)h.y[p]=sum(v)-sum(h.y);
 for(int k=0;k<12;++k)assert(0<=h.y[k]&&h.y[k]<=2*v[k]);
 assert(sum(h.y)==sum(v));long long cost=0;
 for(auto [a,b]:edges){cost+=(long long)h.y[a]*h.y[b];h.dy[a]+=h.y[b];h.dy[b]+=h.y[a];}
 h.diag=4*sum(v)*sum(v)-50*cost;assert(h.diag>=0);return h;
}
bool balanced(const V&v,const V&physical){
 std::vector<int> reps,classes(12,-1);std::vector<int> mass;
 for(int j=0;j<12;++j)if(v[j]){int c=0;for(;c<(int)reps.size();++c){bool same=true;for(int k=0;k<12;++k)if(v[k]&&edge(physical[j],physical[k])!=edge(physical[reps[c]],physical[k]))same=false;if(same)break;}
  if(c==(int)reps.size()){reps.push_back(j);mass.push_back(0);}classes[j]=c;mass[c]+=v[j];}
 if(mass.size()!=5||!std::all_of(mass.begin(),mass.end(),[&](int t){return 5*t==sum(v);}))return false;
 std::array<int,5> p{0,1,2,3,4};
 do{bool ok=true;for(int i=0;i<12;++i)if(v[i])for(int j=0;j<i;++j)if(v[j]){const int d=std::abs(p[classes[i]]-p[classes[j]]);
  if((d==1||d==4)!=edge(physical[i],physical[j]))ok=false;}if(ok)return true;
 }while(std::next_permutation(p.begin(),p.end()));return false;
}
uint16_t readCode(std::istream& input) {
 const int low=input.get(),high=input.get();
 assert(low>=0 && high>=0);
 return uint16_t(low+256*high);
}

struct Ratio {
 long long numerator = 10, denominator = 1;
 bool operator<(const Ratio& other) const {
    return (__int128)numerator*other.denominator < (__int128)other.numerator*denominator;
 }
};
Ratio reduced(long long n,long long d){
 assert(n>0 && d>0);
 long long common=std::gcd(n,d);return {n/common,d/common};
}
Ratio minimumCentral(long long d,long long g,long long e,long long S,long long T) {
 assert(S>0&&T>0&&S<=1000&&T<=1000);
 const long long p=d*T*T,q=g*S*T,r=e*S*S, den=S*S*T*T;
 Ratio result=std::min(reduced(4*p+4*q+r,9*den),reduced(p+4*q+4*r,9*den));
 const long long curvature=p-2*q+r, critical=p-q;
 if(curvature>0 && curvature<=3*critical && 3*critical<=2*curvature)
  result=std::min(result,reduced(d*e-g*g,curvature));
 return result;
}
int main(int argc,char**argv){
 assert(argc==3);std::ifstream in(argv[1]);std::ifstream archive(argv[2],std::ios::binary);assert(in&&archive);
 const V sites{1,2,3,4,6,7,8,9,10,11,12,14};std::vector<Edge> edges;
 int n,d;in>>n>>d;assert(d==12);for(int i=0;i<12;i++){int b;in>>b;for(int j=0;j<12;j++){
  assert(bool(b>>j&1)==edge(sites[i],sites[j]));if(j<i&&edge(sites[i],sites[j]))edges.push_back({j,i});}}
 assert(edges.size()==24);std::vector<V> W(n);for(auto &w:W)for(int& x:w){in>>x;assert(in&&x>=0);}
 std::vector<std::unordered_map<uint16_t,Half>> cache(n);std::vector<bool> pent(n);
 for(int i=0;i<n;++i)pent[i]=balanced(W[i],sites);
 auto get=[&](int i,uint16_t code)->const Half&{auto it=cache[i].find(code);
  if(it==cache[i].end())it=cache[i].emplace(code,decode(W[i],code,edges)).first;return it->second;};
 long long strict=0,hull=0;Ratio worst;int wi=-1,wj=-1;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++){std::array<uint16_t,2> code{readCode(archive),readCode(archive)};
  if(code[0]==65535||code[1]==65535){assert(code[0]==65535&&code[1]==65535&&pent[i]&&pent[j]);hull++;continue;}
  const auto& a=get(i,code[0]);const auto& b=get(j,code[1]);
  long long mixed=4*sum(W[i])*sum(W[j]);for(int k=0;k<12;++k)mixed-=25LL*a.y[k]*b.dy[k];
  assert(mixed>0||(mixed==0&&(a.diag>0||b.diag>0))||(mixed<0&&(__int128)mixed*mixed<(__int128)a.diag*b.diag));strict++;const Ratio here=minimumCentral(a.diag,mixed,b.diag,sum(W[i]),sum(W[j]));if(here<worst){worst=here;wi=i;wj=j;}
 }
 assert(archive.peek()==std::ifstream::traits_type::eof());
 std::cout<<"{\"minimum\":["<<worst.numerator<<","<<worst.denominator<<"],\"pair\":["<<wi<<","<<wj<<"]}"<<std::endl;
 std::cout<<"{\"rays\":"<<n<<",\"strict_interiors\":"<<strict<<",\"balanced_hull\":"<<hull<<",\"pairs\":"<<strict+hull<<"}\n";
}

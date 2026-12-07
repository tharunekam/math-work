#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
#include <stdexcept>
#include <gmpxx.h>
using U=unsigned long;
struct Field {
 U p=0, low=0;
 std::vector<U> value, count, prefix;
 void finish(){
  U active=0;for(U m:count) active+=m;
  if(active>p)throw std::runtime_error("overcount");
  low=p-active;U sum=low;for(U m:count){sum+=m;prefix.push_back(sum);}
 }
 U cumulative(U cap) const {auto n=std::upper_bound(value.begin(),value.end(),cap)-value.begin();return n?prefix[n-1]:low;}
};
Field maxField(const Field& a,const Field& b){
 Field f;f.p=a.p*b.p;
 std::vector<U> v=a.value;v.insert(v.end(),b.value.begin(),b.value.end());std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());
 U last=a.low*b.low;
 for(U val:v){U next=a.cumulative(val)*b.cumulative(val);if(next>last){f.value.push_back(val);f.count.push_back(next-last);}last=next;}
 if(last!=f.p)throw std::runtime_error("maximum distribution");f.finish();return f;
}
mpz_class solve(const std::vector<Field>& f,U S){
 const U G=S/8;mpz_class out=1;
 for(const auto& h:f)out*=h.low;
 for(size_t i=0;i<f.size();i++)for(size_t a=0;a<f[i].value.size();a++){
  U x=f[i].value[a];
  if(x+2*G<S){mpz_class v=f[i].count[a];for(size_t l=0;l<f.size();l++)if(i!=l)v*=f[l].low;out+=v;}
  for(size_t j=0;j<f.size();j++)if(j!=i)for(size_t b=0;b<f[j].value.size();b++){
   U y=f[j].value[b];
   if(y>x||(y==x&&i>j))break;
   if(x+y+G>=S)break;
   U upper=S-1-x-y;mpz_class v=f[i].count[a];v*=f[j].count[b];
   for(size_t l=0;l<f.size();l++)if(l!=i&&l!=j){v*=f[l].cumulative(std::min(upper,y-(l<j)));if(v==0)break;}
   out+=v;
  }
 }
 return out;
}

// A is incompatible with each of B,C,D, and B,C are incompatible with each other.
// Fix the two largest outside charges to x,y.  All three singles A,H=max(B,C),D
// must be below S-x-y; the only admissible pair H,D must sum below S-x.
mpz_class namedGraph(const std::vector<Field>& others,const Field& A,const Field& H,const Field& D,U S){
 const U G=S/8;
 std::map<std::pair<U,U>,U> cache;
 auto multiplicity=[&](U x,U y){
  auto id=std::make_pair(x,y);auto existing=cache.find(id);if(existing!=cache.end())return existing->second;
  if(x+y+G>=S)return 0UL;
  U cap=S-1-x-y, paired=S-1-x;
  U combos=H.low*D.cumulative(std::min(cap,paired-G));
  for(size_t i=0;i<H.value.size()&&H.value[i]<=cap;++i)combos+=H.count[i]*D.cumulative(std::min(cap,paired-H.value[i]));
  U total=A.cumulative(cap)*combos;cache[id]=total;return total;
 };
 mpz_class zero=multiplicity(G,G);for(const auto& h:others)zero*=h.low;
 mpz_class out=zero;
 for(size_t i=0;i<others.size();i++)for(size_t a=0;a<others[i].value.size();a++){
  U x=others[i].value[a],m1=multiplicity(x,G);
  if(m1){mpz_class v=others[i].count[a];v*=m1;for(size_t l=0;l<others.size();l++)if(i!=l)v*=others[l].low;out+=v;}
  for(size_t j=0;j<others.size();j++)if(j!=i)for(size_t b=0;b<others[j].value.size();b++){
   U y=others[j].value[b];if(y>x||(y==x&&i>j)||x+y+G>=S)break;
   U named=multiplicity(x,y);if(!named)continue;mpz_class v=named;v*=others[i].count[a];v*=others[j].count[b];
   U upper=S-1-x-y;for(size_t l=0;l<others.size();l++)if(l!=i&&l!=j){v*=others[l].cumulative(std::min(upper,y-(l<j)));if(v==0)break;}
   out+=v;
  }
 }
 return out;
}


// Count all group choices whose three highest charges, pooled with fixed outside
// maxima x and y, remain below S. The third outside charge is handled by the caller.
mpz_class boundedGroup(const std::vector<Field>& group,U x,U y,U S){
 const U G=S/8;
 if(x+y+G>=S)return 0;
 U individual=S-1-x-y, pair=S-1-x;
 mpz_class out=1;for(const auto& h:group)out*=h.low;
 for(size_t i=0;i<group.size();i++)for(size_t a=0;a<group[i].value.size();a++){
  U t=group[i].value[a];if(t>individual)break;
  mpz_class one=group[i].count[a];for(size_t z=0;z<group.size();z++)if(z!=i)one*=group[z].low;out+=one;
  for(size_t j=0;j<group.size();j++)if(j!=i)for(size_t b=0;b<group[j].value.size();b++){
   U u=group[j].value[b];if(u>t||(u==t&&i>j)||t+u>pair||t+u+G>=S)break;
   mpz_class n=group[i].count[a];n*=group[j].count[b];U third=S-1-t-u;
   for(size_t z=0;z<group.size();z++)if(z!=i&&z!=j){n*=group[z].cumulative(std::min(third,u-(z<j)));if(n==0)break;}out+=n;
  }
 }
 return out;
}
mpz_class starCount(const std::vector<Field>& others,const std::vector<Field>& group,const Field& center,U S){
 const U G=S/8;std::map<std::pair<U,U>,mpz_class> cache;
 auto multiplicity=[&](U x,U y)->mpz_class{
  if(x+y+G>=S)return 0;
  auto key=std::make_pair(x,y);auto got=cache.find(key);if(got!=cache.end())return got->second;
  mpz_class m=boundedGroup(group,x,y,S);m*=center.cumulative(S-1-x-y);cache[key]=m;return m;
 };
 mpz_class out=multiplicity(G,G);for(const auto& it:others)out*=it.low;
 for(size_t i=0;i<others.size();i++)for(size_t a=0;a<others[i].value.size();a++){
  U x=others[i].value[a];mpz_class one=multiplicity(x,G);one*=others[i].count[a];
  for(size_t z=0;z<others.size();z++)if(z!=i)one*=others[z].low;out+=one;
  for(size_t j=0;j<others.size();j++)if(j!=i)for(size_t b=0;b<others[j].value.size();b++){
   U y=others[j].value[b];if(y>x||(x==y&&i>j)||x+y+G>=S)break;
   mpz_class n=multiplicity(x,y);n*=others[i].count[a];n*=others[j].count[b];U third=S-1-x-y;
   for(size_t z=0;z<others.size();z++)if(z!=i&&z!=j){n*=others[z].cumulative(std::min(third,y-(z<j)));if(n==0)break;}out+=n;
  }
 }
 return out;
}
int main(){
 int cases;U S;if(!(std::cin>>cases>>S)||cases!=966||S!=(1UL<<60))return 1;
 for(int idx=0;idx<cases;idx++){
  int k,s,num;U delta;mpz_class original;
  if(!(std::cin>>k>>s>>original>>delta>>num)||idx!=k*483+s)return 2;
  std::vector<Field> fs(num);
  for(auto& f:fs){size_t n;std::cin>>f.p>>n;f.count.resize(n);f.value.resize(n);for(size_t b=0;b<n;b++)std::cin>>f.value[b]>>f.count[b];f.finish();}
  mpz_class baseline=solve(fs,S);if(baseline<original){std::cerr<<"baseline mismatch "<<idx<<'\n';return 3;}
  Field a,b,c;std::vector<Field> remainder;for(auto& f:fs){if(f.p==41)a=f;else if(f.p==107)b=f;else if(f.p==2521)c=f;else remainder.push_back(f);}
  if(!a.p||!b.p||!c.p)return 4;
  Field ab=maxField(a,b);auto pair=remainder;pair.push_back(c);pair.push_back(ab);auto clique=remainder;clique.push_back(maxField(ab,c));
  mpz_class two=solve(pair,S),three=solve(clique,S);
  if(two<baseline||three<two)return 5;
  std::vector<Field> reduced; Field deep; int merged=0;
  for(const auto& item:clique){
   if(item.p==1801||item.p==81647||item.p==9721||item.p==77761){deep=merged?maxField(deep,item):item;merged++;}
   else reduced.push_back(item);
  }
  if(merged!=4)return 6;
  reduced.push_back(deep);
  const mpz_class deepCertified=solve(reduced,S);
  if(deepCertified<three)return 7;
  std::vector<Field> ext;Field d181;
  for(const auto& z:reduced)if(z.p==181)d181=z;else if(z.p!=a.p*b.p*c.p)ext.push_back(z);
  if(!d181.p)return 8;
  mpz_class initialGraph=namedGraph(ext,a,maxField(b,c),d181,S);
  std::vector<Field> rest;Field d541;for(const auto& t:ext)if(t.p==541)d541=t;else rest.push_back(t);
  if(!d541.p)return 10;
  mpz_class graphAnswer=namedGraph(rest,maxField(a,maxField(b,c)),d181,d541,S);
  if(graphAnswer<initialGraph)return 11;
  if(graphAnswer<deepCertified)return 9;
  std::cout<<k<<' '<<s<<' '<<delta<<' '<<baseline<<' '<<two<<' '<<three<<' '<<deepCertified<<' '<<initialGraph<<' '<<graphAnswer;
  Field five=maxField(maxField(a,maxField(b,c)),maxField(d181,d541));
  auto compact=rest;compact.push_back(five);auto clique5=solve(compact,S);if(clique5<graphAnswer)return 12;
  std::vector<Field> free,neighbors;neighbors.push_back(maxField(maxField(b,c),maxField(d181,d541)));
  for(const auto& t:rest)if(t.p==241||t.p==271||t.p==811||t.p==2161||t.p==20641)neighbors.push_back(t);else free.push_back(t);
  if(neighbors.size()!=6)return 14;
  auto star=starCount(free,neighbors,a,S);if(star<clique5)return 15;
  std::cout<<' '<<clique5<<' '<<star<<'\n';
  if(idx%100==0)std::cout.flush();
 }
}

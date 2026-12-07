// Five-colour hereditary enumeration, n=4 through 6. Only exact colour equality is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using Word = std::array<unsigned char,15>;
using Key = std::uint64_t;
using Perm = std::array<unsigned char,15>;
using Set = std::unordered_set<Key>;
using Index = std::unordered_map<Key,int>;
struct Record {int id; Word word;};

int edge(int n,int a,int b) {
  if(a>b)std::swap(a,b);
  return a*(2*n-a-1)/2+b-a-1;
}
int edges(int n){return n*(n-1)/2;}
std::vector<Perm> permutations(int n) {
  std::vector<int> s(n);for(int i=0;i<n;i++)s[i]=i;
  std::vector<Perm> out;
  do {
    Perm p{};int k=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)p[k++]=edge(n,s[i],s[j]);
    out.push_back(p);
  }while(std::next_permutation(s.begin(),s.end()));
  return out;
}
Key renamed(const Word& w, const Perm& p,int len) {
  unsigned char h[5]={0,0,0,0,0}, next=1;Key r=0;
  for(int i=0;i<len;i++){auto &v=h[w[p[i]]];if(!v)v=next++;r=8*r+v;}
  return r;
}
// Minimize the restricted-growth code over all permutations of the sites.
// Evaluate prefixes against the previous minimizing word to avoid unnecessary suffix reads.
Key canonical(const Word& w,const std::vector<Perm>& action,int len){
  Word best{};best.fill(8);
  for(const auto& p:action){
    unsigned char h[5]={0,0,0,0,0},next=1;
    bool better=false;Word cur{};
    for(int i=0;i<len;i++){
      auto &v=h[w[p[i]]];if(!v)v=next++;
      cur[i]=v;
      if(!better && v>best[i])break;
      better=better||v<best[i];
      if(i==len-1 && better)best=cur;
    }
  }
  Key k=0;for(int i=0;i<len;i++)k=8*k+best[i];return k;
}
Word deletion(const Word& w,int n,int omit){
  Word r{};int k=0;
  for(int i=0;i<n;i++)if(i!=omit)for(int j=i+1;j<n;j++)if(j!=omit)r[k++]=w[edge(n,i,j)];
  return r;
}
Word extend(const Word& w,int n,int spoke){
  Word r=w;
  for(int i=0;i<n-1;i++){
    for(int j=i+1;j<n-1;j++)r[edge(n,i,j)]=w[edge(n-1,i,j)];
    r[edge(n,i,n-1)]=spoke%5;spoke/=5;
  }return r;
}
Word parse(int n,const std::string& s){
  if((int)s.size()!=edges(n))throw std::runtime_error("word length");
  Word w{};for(int i=0;i<edges(n);i++){if(s[i]<'0'||s[i]>'4')throw std::runtime_error("hue");w[i]=s[i]-'0';}return w;
}
void verify(int n,const std::vector<Record>& old,const std::vector<Record>& keep,const std::vector<Record>& forbidden){
  const auto a=permutations(n),b=permutations(n-1);int l=edges(n),m=edges(n-1);
  Index targets,bad;Set allowed,seen,hit,neg;
  for(const auto& r:old)for(const auto& p:b)allowed.insert(renamed(r.word,p,m));
  for(const auto& r:keep)if(!targets.emplace(canonical(r.word,a,l),r.id).second)throw std::runtime_error("duplicate positive");
  for(const auto& r:forbidden){auto k=canonical(r.word,a,l);if(targets.count(k)||!bad.emplace(k,r.id).second)throw std::runtime_error("duplicate signed");}
  std::uint64_t tries=0,early=0,good=0,rejected=0,previous=0,unknown=0;
  int codes=1;for(int i=1;i<n;i++)codes*=5;
  for(const auto& r:old)for(int s=0;s<codes;s++){
    tries++;
    auto w=extend(r.word,n,s);
    bool ok=true;
    for(int i=0;i<n-1 && ok;i++){auto face=deletion(w,n,i);ok=allowed.count(renamed(face,b.front(),m));}
    if(!ok){early++;continue;}
    // All site orderings are tested when identifying a class. Deduplicating exactly
    // equal/uniformly recoloured rooted words does not discard any distinct class.
    if(!seen.insert(renamed(w,a.front(),l)).second){previous++;continue;}
    auto key=canonical(w,a,l);
    if(targets.count(key)){good++;hit.insert(key);}
    else if(bad.count(key)){rejected++;neg.insert(key);}
    else {unknown++;if(unknown<5){std::cerr<<"uncovered "<<n<<" "<<r.id<<" "<<s<<"\n";}}
  }
  std::cout<<"{\"n\":"<<n<<",\"parents\":"<<old.size()<<",\"rooted_extensions\":"<<tries<<",\"failed_deletion\":"<<early<<",\"duplicate_rooted\":"<<previous<<",\"positive_rooted\":"<<good<<",\"signed_rooted\":"<<rejected<<",\"unknown\":"<<unknown<<",\"positive_distinct\":"<<hit.size()<<",\"signed_distinct\":"<<neg.size()<<"}"<<std::endl;
  if(unknown||hit.size()!=keep.size()||neg.size()!=forbidden.size())throw std::runtime_error("incomplete coverage");
}
int main(){
  std::array<std::vector<Record>,7> kept,forbidden;
  char flag;int n,id;std::string word;
  while(std::cin>>flag>>n>>id>>word){
    if(n<5||n>6||(flag!='K'&&flag!='F'))throw std::runtime_error("invalid input row");
    (flag=='K'?kept:forbidden)[n].push_back({id,parse(n,word)});
  }
  // Every four-site colouring over five colours occurs in this loop. The
  // monochromatic four-site colouring is eliminated by the signed 4-point Gram identity.
  auto a=permutations(4);Set seen;
  for(int i=0;i<15625;i++){
    Word w{};int val=i;for(int j=0;j<6;j++){w[j]=val%5;val/=5;}
    if(std::all_of(w.begin()+1,w.begin()+6,[&](auto v){return v==w[0];}))continue;
    if(seen.insert(canonical(w,a,6)).second)kept[4].push_back({i,w});
  }
  std::cout<<"{\"n\":4,\"all_labelled\":15625,\"monochrome\":5,\"positive_distinct\":"<<kept[4].size()<<"}"<<std::endl;
  verify(5,kept[4],kept[5],forbidden[5]);
  verify(6,kept[5],kept[6],forbidden[6]);
}

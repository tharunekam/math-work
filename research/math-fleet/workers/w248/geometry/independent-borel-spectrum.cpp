#define W248_BOREL_LIBRARY
#include "borel-chart-census.cpp"
#include <unordered_map>
using Key=std::uint64_t;

class FullSpectrum {
 const int n,cut;
 Oracle oracle;
 std::vector<int> units,inverse,positive,rotated;
 std::vector<std::uint64_t> profile;
 std::unordered_map<Key,int> tail;
 std::set<int> seen;
 std::uint64_t pairs=0;
 unsigned charts=0;
 int mod(int x)const{x%=n;return x<0?x+n:x;}
 Key encode(int a,int b,int c,int d)const{return ((Key(a)*n+b)*n+c)*n+d;}
 Key key(int a,int b,int c,int d)const{return std::min(encode(a,b,c,d),encode(mod(-a),mod(-b),mod(-c),mod(-d)));}
 std::array<Key,3> neighbors(Key k)const {
  int d=k%n;k/=n;int c=k%n;k/=n;int b=k%n,a=k/n;
  return {key(a,mod(a+b),c,mod(c+d)),key(a,mod(b-a),c,mod(d-c)),key(b,mod(-a),d,mod(-c))};
 }
 void insert(Key k){if(!tail.emplace(k,0).second)throw std::runtime_error("repeated tail member");}
 void visit(const Mat& A){
  const auto [a,b,c,d]=A;const int id=oracle.line(a,c),other=oracle.line(a,-c);
  if(seen.count(id))return;if(seen.count(other))throw std::runtime_error("repeated line orbit");
  seen.insert(id);seen.insert(other);const int orbit=id==other?1:2;
  std::vector<std::uint8_t> out;const auto info=oracle.counts(A,nullptr,nullptr,&out);pairs+=info[0];charts++;
  if(A==Mat{1,0,0,1})for(int k=0;k<n;k++)if(out[k]<=cut)positive[k]=out[k];
  if(a==0&&c==1&&d==0&&mod(b)==n-1)for(int k=0;k<n;k++)if(out[k]<=cut)rotated[k]=out[k];
  std::size_t i=0;
  for(int u:units){
   const int v=mod(a*inverse[u]),w=mod(c*inverse[u]);int y=mod(b*u),t=mod(d*u);
   for(int k=0;k<n;k++,i++){
    if(out[i]<=cut)profile[out[i]]+=orbit;else{
     insert(key(v,y,w,t));if(orbit==2)insert(key(v,mod(-y),mod(-w),t));
    }
    y+=a;if(y>=n)y-=n;t+=c;if(t>=n)t-=n;
   }
  }
 }
 template<typename T> static void printArray(const T& vec){std::cout<<"[";for(std::size_t i=0;i<vec.size();i++){if(i)std::cout<<",";std::cout<<vec[i];}std::cout<<"]";}
public:
 FullSpectrum(int level,int threshold):n(level),cut(threshold),oracle(n,cut),inverse(n),positive(n,-1),rotated(n,-1),profile(cut+1){
  for(int u=1;u<n;u++)if(std::gcd(u,n)==1){
   int a=u,b=n,k=1,l=0;while(b){const int r=a/b,aa=a-r*b,kk=k-r*l;a=b;b=aa;k=l;l=kk;}
   inverse[u]=mod(k);if(u<=n-u)units.push_back(u);
  }
 }
 void solve(){
  std::vector<Mat> queue={{1,0,0,1}};std::set<int> generated={oracle.line(1,0)};
  for(std::size_t i=0;i<queue.size();i++){
   const auto [a,b,c,d]=queue[i];visit(queue[i]);
   for(Mat v:{Mat{-c,-d,a,b},Mat{a+c,b+d,c,d},Mat{a-c,b-d,c,d}}){
    for(int& y:v)y=mod(y);if(generated.insert(oracle.line(v[0],v[2])).second)queue.push_back(v);
   }
  }
  if(generated!=seen)throw std::runtime_error("missed projective direction");
  const std::uint64_t expected=std::uint64_t(seen.size())*units.size()*n;
  if(std::accumulate(profile.begin(),profile.end(),std::uint64_t(0))+tail.size()!=expected)throw std::runtime_error("high/low partition");
  std::vector<Key> front;
  for(auto& [k,h]:tail){const auto near=neighbors(k);if(std::any_of(near.begin(),near.end(),[&](Key x){return !tail.count(x);})){h=cut+1;front.push_back(k);}}
  const auto first=front.size();for(int h=cut+1;!front.empty();h++){
   profile.push_back(front.size());std::vector<Key> next;
   for(Key k:front)for(Key x:neighbors(k)){const auto it=tail.find(x);if(it!=tail.end()&&it->second==0){it->second=h+1;next.push_back(x);}}
   front=std::move(next);
  }
  if(std::accumulate(profile.begin(),profile.end(),std::uint64_t(0))!=expected)throw std::runtime_error("unreachable tail");
  std::vector<std::uint64_t> signedH=profile;for(auto& v:signedH)v*=2;
  for(int k=0;k<n;k++){
   if(positive[k]<0)positive[k]=tail.at(key(1,k,0,1));
   if(rotated[k]<0)rotated[k]=tail.at(key(0,n-1,1,k));
   if(positive[k]<0||rotated[k]<0)throw std::runtime_error("pure height missing");
   --signedH[positive[k]];const int h=rotated[k]+1;if(h>=int(signedH.size()))signedH.resize(h+1);++signedH[h];
  }
  while(signedH.back()==0)signedH.pop_back();
  if(signedH.front()!=1||std::accumulate(signedH.begin(),signedH.end(),std::uint64_t(0))!=2*expected)throw std::runtime_error("signed total");
  std::cout<<"{\"n\":"<<n<<",\"M\":"<<cut<<",\"charts\":"<<charts<<",\"enumeratedHalfwordPairs\":"<<pairs<<",\"group\":"<<2*expected<<",\"tail\":"<<tail.size()<<",\"firstTail\":"<<first<<",\"projective\":";
  printArray(profile);std::cout<<",\"signed\":";printArray(signedH);std::cout<<",\"translation\":";printArray(positive);std::cout<<",\"rotated\":";printArray(rotated);std::cout<<"}\n";
 }
};
int main(int argc,char** argv){
 if(argc!=3){std::cerr<<"usage: spectrum modulus cutoff\n";return 2;}
 int n=std::stoi(argv[1]),M=std::stoi(argv[2]);if(n<3||n>1200||M<0||M>50){std::cerr<<"outside verified numeric bounds\n";return 2;}
 FullSpectrum(n,M).solve();
}

// Verify completeness of a finite colour-pattern catalogue by its total orbit size.
// Colours are anonymous, vertices are labelled. Each graph has n!/|Aut| labelled
// words. Extending one fixed spelling of each parent counts all labelled words
// once after weighting by the parent's orbit size. No geometry is used.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Key = std::uint64_t;
using Word = std::array<unsigned char,21>;
using Perm = std::array<unsigned char,21>;
using Matrix = std::array<std::array<unsigned char,7>,7>;
static int edge[8][7][7], ne[8];
static std::vector<Perm> perms[8];
static std::vector<Key> table[8];
static std::vector<Word> kept[8];
static void require(bool b, const char* what){if(!b) throw std::runtime_error(what);}

static void prepare(int n){
  int k=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)edge[n][i][j]=edge[n][j][i]=k++;
  ne[n]=k;
  std::array<int,7> p{};std::iota(p.begin(),p.end(),0);
  do{
    Perm perm{};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
      perm[edge[n][i][j]]=edge[n][p[i]][p[j]];
    perms[n].push_back(perm);
  }while(std::next_permutation(p.begin(),p.begin()+n));
}

static Key spelling(const Word& w,const Perm& p,int e){
  unsigned char names[6]={6,6,6,6,6,6}, used=0;
  Key key=0;
  for(int i=0;i<e;i++){
    auto& name=names[w[p[i]]];
    if(name==6)name=used++;
    key=6*key+name;
  }
  return key;
}

struct Orbit{Key canonical;unsigned int size;};
static Orbit orbit(const Word& w,int n){
  // Branch pruning compares against the current minimum in base six.
  // All words at this fixed n have equal length, including their leading zero.
  Word best{};best.fill(7);
  unsigned int stabilizer=0;
  for(const auto& p:perms[n]){
    unsigned char names[6]={6,6,6,6,6,6},used=0;
    bool less=false,greater=false;
    for(int i=0;i<ne[n];i++){
      auto& name=names[w[p[i]]];if(name==6)name=used++;
      if(!less && name>best[i]){greater=true;break;}
      if(name<best[i])less=true;
      if(less)best[i]=name;
    }
    if(greater)continue;
    if(less)stabilizer=0;
    ++stabilizer;
  }
  require(stabilizer && perms[n].size()%stabilizer==0,"orbit/stabilizer");
  Key key=0;for(int i=0;i<ne[n];i++)key=6*key+best[i];
  return {key,static_cast<unsigned int>(perms[n].size()/stabilizer)};
}

static void build(int n){
  std::vector<Key>& t=table[n];
  t.reserve(kept[n].size()*perms[n].size());
  for(const auto& w:kept[n])for(const auto& p:perms[n])t.push_back(spelling(w,p,ne[n]));
  std::sort(t.begin(),t.end());t.erase(std::unique(t.begin(),t.end()),t.end());
}

// Check the anonymous word on the subset whose vertices occur in the mask.
static bool member(const Matrix& M,unsigned int mask,int n,int size){
  unsigned char names[6]={6,6,6,6,6,6},used=0; Key key=0;
  for(int i=0;i<n;i++)if(mask&(1u<<i))for(int j=i+1;j<n;j++)if(mask&(1u<<j)){
    auto& name=names[M[i][j]];if(name==6)name=used++;
    key=6*key+name;
  }
  return std::binary_search(table[size].begin(),table[size].end(),key);
}

static Matrix matrix(const Word& w,int n){
  Matrix M{};
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)M[i][j]=M[j][i]=w[edge[n][i][j]];
  return M;
}

static Key extensions(const Word& w,int n){
  const int m=n-1; Matrix M=matrix(w,m);
  int used=0;for(int i=0;i<ne[m];i++)used=std::max(used,1+int(w[i]));
  std::array<std::vector<unsigned int>,7> completed;
  for(int j=0;j<m;j++){
    const int size=std::min(j+2,m);
    if(size<4)continue;
    for(unsigned int prefix=0;prefix<(1u<<j);prefix++)
      if(__builtin_popcount(prefix)==size-2)
        completed[j].push_back(prefix|(1u<<j)|(1u<<m));
  }
  auto recurse=[&](auto&& self,int j,int colours)->Key{
    if(j>=m)return 1;
    if(j<0 || j>=6 || m>=7)throw std::runtime_error("extension index");
    Key sum=0;
    for(int c=0;c<std::min(colours+1,6);c++){
      M[j][m]=M[m][j]=c;
      bool valid=true;
      for(auto mask:completed[j])
        if(!member(M,mask,n,std::min(j+2,m))){valid=false;break;}
      if(valid)sum+=self(self,j+1,std::max(colours,c+1));
    }
    return sum;
  };
  return recurse(recurse,0,used);
}

int main(int argc,char**argv){
  require(argc==2,"give target size");const int n=std::atoi(argv[1]);require(n>=5 && n<=7,"target");
  for(int s=4;s<=n;s++)prepare(s);
  std::string kind,s;int size;bool started=false;Key known=0,possible=0;
  std::unordered_set<Key> seen;std::size_t retained=0,forbidden=0;
  while(std::cin>>kind>>size>>s){
    require(4<=size && size<=n && static_cast<int>(s.size())==ne[size],"input length");
    Word w{};int next=0;
    for(int i=0;i<ne[size];i++){
      int c=s[i]-'0';require(0<=c && c<=5,"palette");w[i]=c;
      // Inputs may use an arbitrary ordering of colours. Normalize before growth.
    }
    unsigned char names[6]={6,6,6,6,6,6};
    for(int i=0;i<ne[size];i++){auto& name=names[w[i]];if(name==6)name=next++;w[i]=name;}
    if(kind=="T"){require(!started && size<n,"table order");kept[size].push_back(w);continue;}
    if(!started){
      started=true;
      for(int t=4;t<n;t++){
        if(t>4)for(const auto& q:kept[t]){
          const auto M=matrix(q,t);
          for(int d=0;d<t;d++)
            require(member(M,((1u<<t)-1)^(1u<<d),t,t-1),"nonhereditary parent catalogue");
        }
        build(t);
      }
      // Count feasible labelled candidates from a distinguished last vertex.
      std::unordered_set<Key> parents;
      for(const auto& q:kept[n-1]){
        auto O=orbit(q,n-1);
        require(parents.insert(O.canonical).second,"duplicate parent");
        possible+=Key(O.size)*extensions(q,n);
      }
    }
    require(size==n && (kind=="K"||kind=="C"),"candidate tag");
    const Matrix M=matrix(w,n);
    for(int d=0;d<n;d++)
      require(member(M,((1u<<n)-1)^(1u<<d),n,n-1),"noncandidate in catalogue");
    const auto O=orbit(w,n);
    require(seen.insert(O.canonical).second,"duplicate orbit among survivors or exclusions");
    known+=O.size;
    if(kind=="K")++retained;else ++forbidden;
  }
  require(started && known==possible,"catalogue fails labelled coverage");
  std::cout<<"{\"order\":"<<n<<",\"labelledFeasible\":"<<possible
    <<",\"labelledAccounted\":"<<known<<",\"orbits\":"<<seen.size()
    <<",\"kept\":"<<retained<<",\"excluded\":"<<forbidden<<",\"labelledTables\":[";
  for(int i=4;i<n;i++){if(i>4)std::cout<<',';std::cout<<table[i].size();}
  std::cout<<"]}\n";
}

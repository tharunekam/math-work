#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Key = std::uint64_t;
using Matrix = std::array<std::array<unsigned,7>,7>;
using Order = std::array<unsigned,7>;
using Pattern = std::vector<unsigned>;
constexpr unsigned hues = 6;
#ifndef TARGET_SITES
#define TARGET_SITES 6
#endif
constexpr unsigned target = TARGET_SITES;
static_assert(target==6||target==7);

std::vector<Pattern> read_rows(const std::string& path, unsigned n) {
  std::ifstream in(path);
  if (!in) throw std::runtime_error("cannot read "+path);
  std::vector<Pattern> rows;
  for(std::string line; std::getline(in,line);){
    if(line.size()!=n*(n-1)/2) throw std::runtime_error("invalid row width");
    Pattern row;
    for(char c:line){if(c<'0'||c>='0'+hues)throw std::runtime_error("invalid hue");row.push_back(c-'0');}
    rows.push_back(row);
  }
  return rows;
}

Matrix matrix(const Pattern& row,unsigned n){
  Matrix a{}; unsigned p=0;
  for(unsigned i=0;i<n;i++)for(unsigned j=i+1;j<n;j++)a[i][j]=a[j][i]=row.at(p++);
  return a;
}

// The first observed hue is named zero. The order of the individual vertices
// remains significant, including when restricting to a six-point deletion.
Key key(const Matrix& a,const Order& order,unsigned n){
  std::array<unsigned,hues> hue; hue.fill(hues);
  unsigned used=0;Key value=0;
  for(unsigned i=0;i<n;i++)for(unsigned j=i+1;j<n;j++){
    const unsigned c=a[order[i]][order[j]];if(hue[c]==hues)hue[c]=used++;
    value=value*8+hue[c];
  }
  return value;
}

constexpr Order identity={0,1,2,3,4,5,6};
using Catalogue=std::unordered_set<Key>;
struct Origin {int family=0;unsigned id=0;Order order=identity;};
struct Leaf {unsigned parent;unsigned spokes;Key word;};

void find_leaf(const Matrix& a,const Catalogue& valid, const std::array<Order,7>& deletions,
    unsigned parent,unsigned spokes,std::vector<Leaf>& leaves,std::unordered_map<Key,Origin>& owners){
  // The last site deletes to the original parent. The preceding deletion is
  // tested as soon as all but the final spoke are known.
  for(unsigned x=0;x<target-2;x++)if(!valid.count(key(a,deletions[x],target-1)))return;
  const auto id=key(a,identity,target);
  leaves.push_back({parent,spokes,id});owners.try_emplace(id);
}

void extend(Matrix& a,const Catalogue& valid,const std::array<Order,7>& deletions,
    unsigned parent,unsigned index,unsigned used,unsigned spokeCode,
    std::vector<Leaf>& leaves,std::unordered_map<Key,Origin>& owners,std::uint64_t& lastEdges){
  if(index==target-2 && !valid.count(key(a,deletions[target-2],target-1)))return;
  if(index==target-1){lastEdges++;find_leaf(a,valid,deletions,parent,spokeCode,leaves,owners);return;}
  for(unsigned c=0;c<std::min(hues,used+1);c++){
    a[index][target-1]=a[target-1][index]=c;
    extend(a,valid,deletions,parent,index+1,std::max(used,c+1),spokeCode*8+c,leaves,owners,lastEdges);
  }
}

std::size_t match(const std::vector<Pattern>& rows,int kind,std::unordered_map<Key,Origin>& owners){
  std::size_t total=0;
  for(std::size_t id=0;id<rows.size();id++){
    Matrix a=matrix(rows[id],target);Order perm=identity;std::size_t hit=0;
    do{
      auto it=owners.find(key(a,perm,target));if(it==owners.end())continue;
      auto& o=it->second;
      if(!o.family){o={kind,static_cast<unsigned>(id),perm};total++;}
      else if(o.family!=kind||o.id!=id)throw std::runtime_error("duplicate positive/negative orbit");
      hit++;
    }while(std::next_permutation(perm.begin(),perm.begin()+target));
    if(!hit)throw std::runtime_error("unattained orbit "+std::to_string(id));
  }
  return total;
}

int main(int argc,char** argv){
  if(argc!=5){std::cerr<<"usage: lower-seven six.tsv seven.tsv discarded-seven.tsv output-directory\n";return 2;}
  const auto six=read_rows(argv[1],target-1),seven=read_rows(argv[2],target),negative=read_rows(argv[3],target);
  if((target==7&&(six.size()!=20229||seven.size()!=4667||negative.size()!=10065)) ||
     (target==6&&(six.size()!=922||seven.size()!=20229||negative.size()!=517001)))throw std::runtime_error("missing primary input");
  Catalogue valid; valid.reserve(target==7?15000000:120000);
  for(const auto& word:six){
    Matrix a=matrix(word,target-1);Order perm=identity;do{valid.insert(key(a,perm,target-1));}
    while(std::next_permutation(perm.begin(),perm.begin()+target-1));
  }
  if(target==7 && valid.size()!=13785184)throw std::runtime_error("unexpected normalized six-site orbit mass");
  std::array<Order,7> deletions{};
  for(unsigned x=0;x<target;x++){unsigned c=0;for(unsigned i=0;i<target;i++)if(x!=i)deletions[x][c++]=i;}
  std::unordered_map<Key,Origin> owners;std::vector<Leaf> leaves;std::uint64_t lastEdges=0;
  for(unsigned i=0;i<six.size();i++){
    Matrix a=matrix(six[i],target-1);const unsigned old=*std::max_element(six[i].begin(),six[i].end())+1;
    for(unsigned c=0;c<old;c++)if(std::find(six[i].begin(),six[i].end(),c)==six[i].end())throw std::runtime_error("hole in prescribed hue names");
    extend(a,valid,deletions,i,0,old,0,leaves,owners,lastEdges);
    if(i%2000==0)std::cerr<<i<<" parents recovered, "<<leaves.size()<<" surviving rows\n";
  }
  auto positives=match(seven,1,owners),negatives=match(negative,2,owners);
  if(positives+negatives!=owners.size())throw std::runtime_error("a surviving rooted word lacks a target");
  const std::string folder=argv[4];std::ofstream out(folder+"/lower-stage-witnesses.tsv");
  out<<"parent\tspokes_octal_base8_value\tnormalized_target_key\tfamily\tprimary_row\tvertex_order\n";
  for(const auto& row:leaves){const auto& witness=owners.at(row.word);
    out<<row.parent<<'\t'<<row.spokes<<'\t'<<row.word<<'\t'<<witness.family<<'\t'<<witness.id<<'\t';
    for(unsigned i=0;i<target;i++)out<<witness.order[i];out<<'\n';
  }
  std::ofstream receipt(folder+"/lower-stage-receipt.json");
  receipt<<"{\"target\":"<<target<<",\"positive_parents\":"<<six.size()<<",\"labelled_positive_parents\":"<<valid.size()
    <<",\"final_edges\":"<<lastEdges<<",\"rooted_survivors\":"<<leaves.size()
    <<",\"unique_fixed_order_survivors\":"<<owners.size()<<",\"fixed_order_positive\":"<<positives
    <<",\"fixed_order_signed_exclusions\":"<<negatives<<",\"positive_target\":"<<seven.size()
    <<",\"negative_target\":"<<negative.size()<<",\"uncovered\":0}\n";
  if(!out||!receipt)throw std::runtime_error("unable to preserve output");
}

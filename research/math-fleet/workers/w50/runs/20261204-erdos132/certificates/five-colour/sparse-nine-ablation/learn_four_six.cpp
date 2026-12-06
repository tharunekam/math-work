// Enumerate nine-site, five-colour counterexample candidates rooted at a
// six-site four-colour template. The fifth colour occurs at most three times.
// This is exploratory integer enumeration. No Lean theorem depends on this binary.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using Word = std::uint64_t;
using Matrix = std::array<std::array<int,9>,9>;
using Sites = std::array<int,9>;
using Sets = std::array<std::unordered_set<Word>,8>;

struct Search {
  Matrix edges{};
  Sets kept;
  std::unordered_set<Word> sevenObstructions;
  std::vector<Matrix> roots;
  std::array<std::array<std::vector<Sites>,8>,9> subsets;
  std::array<unsigned long long,10> completed{},visited{};
  std::array<int,5> mass{};
  std::unordered_set<Word> usedSix;
  std::size_t bad=0;
  std::array<std::ofstream,10> survivors;
  std::array<unsigned long long,10> viable{};
  bool viableMass(int remaining) const {
    if(mass[4]>3)return false;
    for(int rare=0;rare<4;rare++) {
      int need=std::max(0,1-mass[4]);
      for(int c=0;c<4;c++)need+=std::max(0,(c==rare?1:10)-mass[c]);
      if(need<=remaining)return true;
    }
    return false;
  }
  void dump(int n) {
    if(!survivors[n].is_open())return;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)survivors[n]<<edges[i][j];
    survivors[n]<<'\n';
  }
  int method;
  std::unordered_set<Word> cutsSix;
  std::vector<std::array<int,15>> representatives;
  std::size_t limit;
  bool learn = true;

  static std::pair<Word,int> encode(const Matrix& e, const Sites& s, int n) {
    int map[5]={-1,-1,-1,-1,-1};
    int used=0;
    Word w=0;
    for (int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
      int& col=map[e[s[i]][s[j]]];
      if(col<0)col=used++;
      w=(w<<3)|unsigned(col);
    }
    return {w,used};
  }
  void load(const char* path) {
    std::ifstream in(path);
    if(!in)throw std::runtime_error("missing selected catalogue");
    int s;std::string word;
    while(in>>s>>word) {
      bool explicitlyForbidden = s < 0;
      if(explicitlyForbidden)s = -s;
      Matrix e{};
      int p=0,largest=0;
      for(int i=0;i<s;i++)for(int j=i+1;j<s;j++) {
        int c=word.at(p++)-'0';e[i][j]=e[j][i]=c;largest=std::max(largest,c);
      }
      if(s>7||s<4)throw std::runtime_error("input supports only sizes four through seven");
      if(s==6&&largest<4)roots.push_back(e);
      if(s==7&&largest==4&&!explicitlyForbidden)continue;
      Sites sites{};std::iota(sites.begin(),sites.end(),0);
      do {
        Word code=encode(e,sites,s).first;
        if(explicitlyForbidden)sevenObstructions.insert(code);else kept[s].insert(code);
      }
      while(std::next_permutation(sites.begin(),sites.begin()+s));
    }
    if(roots.size()!=111)throw std::runtime_error("wrong count of previously classified six-site roots");
    for(int j=0;j<9;j++)for(int s=4;s<=7;s++) {
      for(int mask=0;mask<(1<<j);mask++) if(__builtin_popcount(unsigned(mask))==s-2) {
        Sites sites{};int q=0;
        for(int i=0;i<j;i++) if(mask&(1<<i))sites[q++]=i;
        sites[q++]=j;
        subsets[j][s].push_back(sites);
      }
    }
  }
  bool survives(int v,int j) {
    // First discharge every obstruction of at most four colours (and every
    // five-colour five-site obstruction). Only then use a five-colour six-site row.
    Word pending=0;
    bool needs=false;
    for(int s=4;s<=std::min(j+2,7);s++) {
      for(Sites subset:subsets[j][s]){
        subset[s-1]=v;
        auto [word,cols]=encode(edges,subset,s);
        if(method==4 || method==5 || method==6){
          if(method==6 && s==6){if(cutsSix.count(word))return false;continue;}
          if(s>=6 && (method==4 || s==7 || cols==5))continue;
          if(s==5 && cols==5){
            bool overlap=false;
            for(int a=0;a<5;a++)for(int b=a+1;b<5;b++){
              int ca=-1,cb=-1;bool agree=true;
              for(int z=0;z<5;z++)if(z!=a&&z!=b){
                int x=edges[subset[a]][subset[z]],y=edges[subset[b]][subset[z]];
                if(ca<0){ca=x;cb=y;}else if(x!=ca||y!=cb)agree=false;
              }
              if(agree)overlap=true;
            }
            if(overlap)return false;
            continue;
          }
        }
        if(s==4){if(cols==1)return false;continue;}
        if(s==7&&cols==5){if(method!=0&&sevenObstructions.count(word))return false;continue;}
        if(kept[s].count(word))continue;
        if(s==6&&cols==5){
          if(method==2&&cutsSix.count(word))return false;
          pending=word;needs=true;continue;
        }
        return false;
      }
    }
    if(needs&&method==1){usedSix.insert(pending);return false;}
    return true;
  }
  bool eliminateTerminal() {
    for(int mask=0;mask<(1<<9);mask++)if(__builtin_popcount(unsigned(mask))==6) {
      Sites sub{};int q=0;
      for(int i=0;i<9;i++)if(mask&(1<<i))sub[q++]=i;
      auto [code,k]=encode(edges,sub,6);
      if((method==6 ? k>4 : k!=5)||kept[6].count(code))continue;
      if(cutsSix.count(code))return true;
      std::array<int,15> rep{};
      Word tmp=code;
      for(int t=14;t>=0;t--){rep[t]=tmp%8;tmp>>=3;}
      if(!learn)continue;
      representatives.push_back(rep);
      do{cutsSix.insert(encode(edges,sub,6).first);}
      while(std::next_permutation(sub.begin(),sub.begin()+6));
      return true;
    }
    return false;
  }
  void walk(int v,int j) {
    if(bad>=limit)return;
    if(v==9) {
      int heavy=0;
      for(int c=0;c<4;c++)if(mass[c]>=10)++heavy;
      if(heavy>=3&&*std::min_element(mass.begin(),mass.end())>0) {
        if((method!=2&&method!=6)||!eliminateTerminal())++bad;
      }
      return;
    }
    if(j==v) {
      ++completed[v+1];
      int size=v+1, remaining=36-size*(size-1)/2;
      if(viableMass(remaining)){++viable[size];dump(size);walk(v+1,0);}
      return;
    }
    ++visited[v];
    int done=v*(v-1)/2+j,remaining=36-done;
    int shortfall[4];
    for(int i=0;i<4;i++)shortfall[i]=std::max(0,10-mass[i]);
    std::sort(shortfall,shortfall+4);
    if(shortfall[0]+shortfall[1]+shortfall[2]>remaining||!viableMass(remaining))return;
    for(int c=0;c<5;c++) {
      if(c==4&&mass[c]>=3)continue;
      edges[j][v]=edges[v][j]=c;++mass[c];
      if(survives(v,j))walk(v,j+1);
      --mass[c];
    }
  }
  void installCuts(const char* path) {
    std::ifstream in(path);
    if(!in)throw std::runtime_error("missing fixed exclusions");
    std::string word;
    while(in>>word) {
      if(word.size()!=15)throw std::runtime_error("invalid six-site word");
      Matrix e{};int k=0;
      for(int i=0;i<6;i++)for(int j=i+1;j<6;j++) {
        if(word[k]<'0'||word[k]>'3')throw std::runtime_error("invalid four-colour label");
        e[i][j]=e[j][i]=word[k++]-'0';
      }
      Sites sub{};std::iota(sub.begin(),sub.end(),0);
      do{cutsSix.insert(encode(e,sub,6).first);}
      while(std::next_permutation(sub.begin(),sub.begin()+6));
    }
    learn=false;
  }
  void run(int first,int end) {
    for(int id=first;id<end&&id<int(roots.size());id++){
      edges=roots[id];mass.fill(0);
      for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)++mass[edges[i][j]];
      walk(6,0);
      if(id%10==9)std::cerr<<"Completed through root "<<id<<" with "<<bad<<" unmatched profiles and "<<representatives.size()<<" selected six-site obstructions"<<std::endl;
      if(bad>=limit)break;
    }
    std::cout << "bad " << bad << " distinct_six_cut_words " << usedSix.size()
              << " selected_six_models "<<representatives.size()<<" completed "<<completed[7]<<' '<<completed[8]<<' '<<completed[9]
              << " viable "<<viable[7]<<' '<<viable[8]<<' '<<viable[9]<<" visited "<<visited[6]<<' '<<visited[7]<<' '<<visited[8]<<'\n';
  }
};

int main(int argc,char** argv) {
  if(argc!=7&&argc!=8)return 2;
  Search s;
  s.method=std::stoi(argv[2]);
  s.limit=std::stoull(argv[5]);
  if(argc==8&&s.method!=7)for(int i=7;i<=9;i++)s.survivors[i].open(std::string(argv[7])+std::to_string(i)+".txt");
  s.load(argv[1]);
  if(s.method==7){if(argc!=8)return 2;s.method=6;s.installCuts(argv[7]);}
  s.run(std::stoi(argv[3]),std::stoi(argv[4]));
  std::vector<Word> cuts(s.usedSix.begin(),s.usedSix.end());
  std::sort(cuts.begin(),cuts.end());
  std::ofstream out(argv[6]);
  for(Word w:cuts)out<<w<<'\n';
  for(auto const& row:s.representatives){for(int c:row)out<<c;out<<'\n';}
}

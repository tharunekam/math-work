// Exhaustive audit of the short dual-cycle cases for s=k+2 marks.
// Compile with g++ -O2 -std=c++17 cycle.cpp and pass k, cycle length.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <exception>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using Word=uint64_t;
int k,s,L,b,full,core;
vector<int> types, faces,extra;
array<int,15> degrees{};
long long structures=0,coned=0,physical=0,failures=0;
int largest=1,maxRank=0;
int pop(Word w){return __builtin_popcountll(w);}
int first(Word w){return __builtin_ctzll(w);}
bool contains(int x,int f){return (x&f)==f;}
bool forbidden(int x){for(int f:faces)if(contains(x,f))return true;return false;}
bool hasConeLink(){
  for(int i=0;i<s;i++){
    if(degrees[i]<k-1)return true; // Its facet adds no cochain of degree k-2.
    int bi=1<<i;
    for(int j=0;j<s;j++)if(i!=j){
      int bj=1<<j;
      bool cone=true;
      for(int f:faces)if((f&bj) && !forbidden((f^bj)|bi)){cone=false;break;}
      if(cone)return true;
    }
  }
  return false;
}
long long powerMod(long long x,int exponent,int prime){
  long long y=1;
  while(exponent){
    if(exponent&1)y=y*x%prime;
    x=x*x%prime;
    exponent>>=1;
  }
  return y;
}
int determinantMod(vector<vector<int>> a,int prime){
  long long det=1;
  for(int i=0;i<int(a.size());i++){
    int p=i;
    while(p<int(a.size())&&!a[p][i])p++;
    if(p==int(a.size()))return 0;
    if(p!=i){swap(a[p],a[i]);det=(prime-det)%prime;}
    int pivot=a[i][i];det=det*pivot%prime;
    long long inv=powerMod(pivot,prime-2,prime);
    for(int r=i+1;r<int(a.size());r++)if(a[r][i]){
      long long coeff=a[r][i]*inv%prime;
      for(int c=i;c<int(a.size());c++){
        long long u=(a[r][c]-coeff*a[i][c])%prime;
        a[r][c]=int(u<0?u+prime:u);
      }
    }
  }
  return int(det);
}
bool physicalRank(){
  // Ground vertices are witnesses for the minimal nonfaces.
  if(faces.size()>=63)throw overflow_error("ground size");
  map<Word,int> rowIds,colIds;
  for(int i=0;i<s;i++){
    Word u=0;
    for(size_t j=0;j<faces.size();j++)if(!(faces[j]&(1<<i)))u|=Word(1)<<j;
    if(pop(u)<k-1)continue;
    for(Word a=u;a;a=(a-1)&u){
      if(pop(a)==k-1 && !colIds.count(a))colIds[a]=colIds.size();
      if(pop(a)==k-2 && !rowIds.count(a))rowIds[a]=rowIds.size();
    }
  }
  vector<vector<int>> z(rowIds.size(),vector<int>(colIds.size()));
  for(auto [u,j]:colIds){
    int sign=1;
    for(Word a=u;a;a&=a-1){
      z[rowIds.at(u^(Word(1)<<first(a)))][j]=sign;
      sign=-sign;
    }
  }
  const auto original=z;
  vector<int> selectedRows,selectedCols;
  int rank=0;
  while(true){
    int nr=z.size(),nc=colIds.size(),nonzero=0;
    vector<int> rows(nr),cols(nc);
    for(int i=0;i<nr;i++)for(int j=0;j<nc;j++)if(z[i][j]){rows[i]++;cols[j]++;nonzero++;}
    if(nonzero==0){
      maxRank=max(maxRank,rank);
      if(rank>50 || k>10)throw overflow_error("Hadamard audit range");
      sort(selectedRows.begin(),selectedRows.end());sort(selectedCols.begin(),selectedCols.end());
      int expected=0;
      for(int prime:{1000000007,1000000009,998244353}){
        vector<vector<int>> a(rank,vector<int>(rank));
        for(int i=0;i<rank;i++)for(int j=0;j<rank;j++)
          a[i][j]=(original[selectedRows[i]][selectedCols[j]]+prime)%prime;
        int d=determinantMod(a,prime);int sign=d==1?1:(d==prime-1?-1:0);
        if(!sign||(expected&&sign!=expected))throw logic_error("original minor fails determinant audit");
        expected=sign;
      }
      return true;
    }
    int score=1000000,pr=-1,pc=-1;
    for(int i=0;i<nr;i++)for(int j=0;j<nc;j++)if(abs(z[i][j])==1){
      int cost=(rows[i]-1)*(cols[j]-1);
      if(cost<score){score=cost;pr=i;pc=j;}
    }
    if(pr<0)return false;
    selectedRows.push_back(pr);selectedCols.push_back(pc);
    int pivot=z[pr][pc];
    for(int i=0;i<nr;i++)if(i!=pr && z[i][pc]){
      int a=z[i][pc]*pivot;
      for(int j=0;j<nc;j++){
        long long x=z[i][j]-static_cast<long long>(a)*z[pr][j];
        if(abs(x)>1000000)throw overflow_error("Schur entry");
        z[i][j]=x;largest=max(largest,abs(z[i][j]));
      }
    }
    fill(z[pr].begin(),z[pr].end(),0);rank++;
  }
}
void classify(){
  structures++;
  if(hasConeLink()){coned++;return;}
  physical++;
  if(!physicalRank()){
    if(failures<4){cerr<<"unresolved";for(int f:faces)cerr<<" "<<f;cerr<<"\n";}
    failures++;
  }
}
void extend(int at){
  classify();
  for(int n=at;n<int(extra.size());n++){
    int f=extra[n];bool allowed=true;
    for(int i=0;i<s;i++)if(!(f&(1<<i))&&degrees[i]==k){allowed=false;break;}
    if(!allowed)continue;
    for(int g:faces)if(contains(f,g)||contains(g,f)){allowed=false;break;}
    if(!allowed)continue;
    faces.push_back(f);for(int i=0;i<s;i++)if(!(f&(1<<i)))degrees[i]++;
    extend(n+1);
    for(int i=0;i<s;i++)if(!(f&(1<<i)))degrees[i]--;faces.pop_back();
  }
}
void generate(int v,int minType){
  if(v<s){
    for(int a=minType;a<int(types.size());a++){
      faces.push_back((1<<v)|types[a]);generate(v+1,a);faces.pop_back();
    }
    return;
  }
  degrees.fill(0);extra.clear();
  for(int f:faces)for(int i=0;i<s;i++)if(!(f&(1<<i)))degrees[i]++;
  for(int f=1;f<=full;f++)if((pop(f)==2||pop(f)==3) && (f&~core)){
    bool ok=true;for(int g:faces)if(contains(f,g)||contains(g,f)){ok=false;break;}
    if(ok)extra.push_back(f);
  }
  extend(0);
}
int main(int argc,char** argv){
  if(argc!=3)return 2;
  k=atoi(argv[1]);L=atoi(argv[2]);s=k+2;b=s-L;
  if(k<5||k>10||(L!=3&&L!=4))return 2;
  full=(1<<s)-1;core=(1<<L)-1;
  for(int i=0;i<L;i++)types.push_back(1<<i);
  for(int i=0;i<L;i++)types.push_back((1<<i)|(1<<((i+1)%L)));
  if(L==3)faces.push_back(core);
  else{faces.push_back(5);faces.push_back(10);}
  generate(L,0);
  cout<<"k "<<k<<" L "<<L<<" structures "<<structures<<" cone_or_low_facet "<<coned
    <<" exact_physical "<<physical<<" max_rank "<<maxRank<<" max_abs_entry "<<largest
    <<" unresolved "<<failures<<"\n";
  return failures!=0;
}

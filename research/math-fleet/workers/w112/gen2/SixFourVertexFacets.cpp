// Finite signed-boundary audit for six facets with at most four vertices each.
// Compile with g++ -O2 -std=c++17 six.cpp; no external dependencies.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>

#include <iostream>
#include <map>
#include <unordered_set>
#include <vector>
using namespace std;
using Word = uint64_t;
const int labels=6;
Word comparable[64], incident[labels];
vector<array<int,64>> permutations;
unordered_set<Word> checked;
long long eligible=0, representatives=0, failures=0, visited=0;
long long rankhist[32]={};
int maximum=0, largestEntry=1;
// Each triangle column has Euclidean norm sqrt(3); at most 24 columns.
// Every minor is bounded by 3^12, so Bareiss intermediate products fit int64_t.
using Big=int64_t;
int pop(Word m){ return __builtin_popcountll(m); }
int first(Word m){ return __builtin_ctzll(m); }
vector<int> members(Word x){
  vector<int> list;
  while(x){list.push_back(first(x));x&=x-1;} return list;
}
Big determinant(vector<vector<Big>> a){
  const int n=a.size();
  if(n==0)return 1;
  Big divisor=1,sign=1;
  for(int p=0;p<n-1;p++){
    int q=p;while(q<n && a[q][p]==0)++q;
    if(q==n)return 0;
    if(q!=p){swap(a[p],a[q]);sign=-sign;}
    for(int i=p+1;i<n;i++)for(int j=p+1;j<n;j++){
      Big z=a[p][p]*a[i][j]-a[i][p]*a[p][j];
      if(z%divisor!=0)throw logic_error("nonexact Bareiss division");
      a[i][j]=z/divisor;
    }
    divisor=a[p][p];
  }
  return sign*a[n-1][n-1];
}
void checkNerve(Word facets,int covered){
  ++visited;
  if(covered!=63) return;
  for(int i=0;i<labels;i++) if(pop(facets&incident[i])>4) return;
  ++eligible;
  if(checked.count(facets)) return;
  ++representatives;
  vector<int> support=members(facets);
  for(const auto &perm:permutations){
    Word other=0;
    for(int f:support) other|=Word(1)<<perm[f];
    checked.insert(other);
  }
  // The vertices of the canonical realization are maximal nerve faces.
  vector<Word> top(labels,0);
  for(size_t v=0;v<support.size();v++){
    for(int i=0;i<labels;i++) if(support[v]&(1<<i)) top[i]|=Word(1)<<v;
  }
  map<Word,int> edges,triangles;
  for(Word f:top){
    for(Word s=f;s;s=(s-1)&f){
      if(pop(s)==2 && !edges.count(s)) edges[s]=edges.size();
      if(pop(s)==3 && !triangles.count(s)) triangles[s]=triangles.size();
    }
  }
  vector<vector<int>> matrix(edges.size(),vector<int>(triangles.size(),0));
  for(auto [s,j]:triangles){
    int sign=1;
    for(int v:members(s)){matrix[edges.at(s^(Word(1)<<v))][j]=sign;sign=-sign;}
  }
  const auto original=matrix;
  vector<int> selectedRows,selectedCols;
  int rank=0;
  while(true){
    size_t nr=edges.size(),nc=triangles.size();
    vector<int> rn(nr,0),cn(nc,0);
    int remaining=0;
    for(size_t i=0;i<nr;i++)for(size_t j=0;j<nc;j++)if(matrix[i][j]){rn[i]++;cn[j]++;remaining++;}
    if(!remaining)break;
    int cost=100000,pi=-1,pj=-1;
    for(size_t i=0;i<nr;i++)for(size_t j=0;j<nc;j++)if(abs(matrix[i][j])==1){
      int score=(rn[i]-1)*(cn[j]-1);
      if(score<cost){pi=i;pj=j;cost=score;}
    }
    if(pi<0){++failures;cerr<<"unresolved nerve "<<facets<<" after rank "<<rank<<"\n";return;}
    selectedRows.push_back(pi);selectedCols.push_back(pj);
    int pivot=matrix[pi][pj];
    // Schur elimination gives the determinant of the next physical minor
    // as the determinant already selected times the new integer pivot.
    for(size_t i=0;i<nr;i++)if(int(i)!=pi && matrix[i][pj]){
      int a=matrix[i][pj]*pivot;
      for(size_t j=0;j<nc;j++){
        long long next=matrix[i][j]-static_cast<long long>(a)*matrix[pi][j];
        if(abs(next)>1000000)throw overflow_error("elimination bound exceeded");
        matrix[i][j]=int(next);
        largestEntry=max(largestEntry,abs(matrix[i][j]));
      }
    }
    fill(matrix[pi].begin(),matrix[pi].end(),0);
    ++rank;
  }
  vector<vector<Big>> square(rank,vector<Big>(rank));
  for(int i=0;i<rank;i++)for(int j=0;j<rank;j++)
    square[i][j]=original[selectedRows[i]][selectedCols[j]];
  Big d=determinant(square);
  if(d!=1 && d!=-1)throw logic_error("physical minor is not a unit");
  maximum=max(maximum,rank);rankhist[rank]++;
}
void enumerate(Word candidates,Word facets,int covered){
  checkNerve(facets,covered);
  while(candidates){
    int f=first(candidates);Word bit=Word(1)<<f;candidates^=bit;
    enumerate(candidates&~comparable[f],facets|bit,covered|f);
  }
}
int main(){
  for(int f=0;f<64;f++){
    for(int g=0;g<64;g++)if((f&g)==f||(f&g)==g)comparable[f]|=Word(1)<<g;
    for(int i=0;i<labels;i++)if(f&(1<<i))incident[i]|=Word(1)<<f;
  }
  array<int,6> p={0,1,2,3,4,5};
  do{
    array<int,64> perm{};
    for(int f=0;f<64;f++)for(int i=0;i<6;i++)if(f&(1<<i))perm[f]|=1<<p[i];
    permutations.push_back(perm);
  }while(next_permutation(p.begin(),p.end()));
  enumerate(~Word(1),0,0);
  cout<<"antichains "<<visited<<"\neligible labeled "<<eligible<<"\n";
  cout<<"eligible isomorphism classes "<<representatives<<"\nunresolved "<<failures<<"\n";
  cout<<"maximum rank "<<maximum<<"\nrepresentatives by rank";
  for(int i=0;i<=maximum;i++) cout<<" "<<rankhist[i];
  cout<<"\n";
  cout<<"maximum absolute Schur entry "<<largestEntry<<"\n";
  return failures!=0;
}

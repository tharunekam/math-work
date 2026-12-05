// Exact incidences for trace-one D and E=5D in consecutive 63-type windows.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Row { int r; int n=0; array<pair<int,int>,8> edges{}; };
struct Clause {int r; int demand; int local; vector<pair<int,int>> vertices;};
void arr(const auto& xs){cout<<"[";bool f=true;for(auto x:xs){if(!f)cout<<",";cout<<x;f=false;}cout<<"]";}
int main(){
 const array<int,4> qs{32,128,512,2048}, polys{0x409,0x402b,0x40027,0x400003};
 cout<<"[\n";
 for(int h=0;h<4;h++){
  int q=qs[h],V=q*q-1,pol=polys[h];
  vector<int> power(V),D,E;vector<bool> seen(V+1);
  int z=1;
  for(int i=0;i<V;i++){
    assert(!seen[z]);seen[z]=true;power[i]=z;z<<=1;if(z&q*q)z^=pol;
  }
  assert(z==1);
  for(int i=0;i<V;i++)if((power[i]^power[(long long)q*i%V])==1)D.push_back(i);
  assert((int)D.size()==q);
  for(int d:D)E.push_back(5*d%V);
  sort(E.begin(),E.end());assert(unique(E.begin(),E.end())==E.end());
  vector<uint8_t> c(V),ends(V);
  array<const vector<int>*,2> pools{&D,&E};
  for(int a:D)for(int b:E)c[(a-b+V)%V]++;
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int a:*pools[i])for(int b:*pools[j])
    if(b>a)ends[b-a]|=1<<(2*i+j);
  assert(*max_element(c.begin(),c.end())==3);
  vector<int> index(V/2+1,-1),labels=D;labels.insert(labels.end(),E.begin(),E.end());
  vector<Row> rows;
  for(int r=1;r<=V/2;r++)if(r%(q+1)!=0 && c[r]==3 && c[V-r]==3){
    index[r]=rows.size();rows.push_back(Row{r});
  }
  for(int i=0;i<2*q;i++)for(int j=i+1;j<2*q;j++){
    int d=abs(labels[i]-labels[j]),r=min(d,V-d),k=index[r];
    if(k<0)continue;
    Row& row=rows[k];assert(row.n<8);row.edges[row.n++]={i,j};
  }
  for(const auto& r:rows)assert(r.n==8);
  if(h)cout<<",\n";
  cout<<"{\"q\":"<<q<<",\"polynomial\":"<<pol<<",\"period\":"<<V<<",\"saturated_sign_pairs\":"<<rows.size()<<",\"cases\":[";
  for(int type=0;type<4;type++){
    int f=1<<type;vector<int> histogram(3),score(2*q),selected;vector<Clause> clauses;
    int demand=0;
    for(auto& row:rows){
      int r=row.r,b=2-!!(ends[r]&f)-!!(ends[V-r]&f);histogram[b]++;
      if(type==0||type==3)assert(b==1); // unique orientation of a same-pool difference
      if(!b)continue;
      demand+=b;
      vector<int> vertices;
      for(auto [x,y]:row.edges){vertices.push_back(x);vertices.push_back(y);}
      sort(vertices.begin(),vertices.end());
      Clause clause{r,b,b,{}};
      for(size_t i=0;i<vertices.size();){
        size_t j=i+1;while(j<vertices.size()&&vertices[j]==vertices[i])j++;
        int cap=min(b,(int)(j-i));clause.vertices.push_back({vertices[i],cap});
        score[vertices[i]]+=cap;
        if(cap==2)clause.local=1;
        i=j;
      }
      clauses.push_back(clause);
    }
    // Each incident omitted label removes at most min(b,incidence multiplicity)
    // towards the requirement at one residue. Sum scores to bound k omissions.
    vector<int> sortedScore=score;sort(sortedScore.rbegin(),sortedScore.rend());
    int k=0,acc=0;while(acc<demand)acc+=sortedScore[k++];
    int greedy=0;
    for(int trial=0;trial<3;trial++){
      vector<int> ix(clauses.size());iota(ix.begin(),ix.end(),0);
      if(trial){
        auto cost=[&](const Clause& a){
          int s=0;for(auto [v,cap]:a.vertices)s+=(trial==1?1:score[v]);
          return (long long)s*10000/a.local;
        };
        sort(ix.begin(),ix.end(),[&](int i,int j){
          auto a=cost(clauses[i]),b=cost(clauses[j]);return a<b||(a==b&&i<j);});
      }
      vector<bool> taken(2*q);vector<int> chosen;int valid=0;
      for(int j:ix){
        auto& a=clauses[j];bool clean=true;
        for(auto [v,cap]:a.vertices)if(taken[v]){clean=false;break;}
        if(!clean)continue;
        for(auto [v,cap]:a.vertices)taken[v]=true;
        valid+=a.local;chosen.push_back(a.r);
      }
      if(valid>greedy){greedy=valid;selected=chosen;}
    }
    int m=max(k,greedy);
    if(type)cout<<",";
    cout<<"{\"endpoints\":\""<<(type/2?'E':'D')<<(type%2?'E':'D')<<"\",\"missing_extreme_histogram\":";arr(histogram);
    cout<<",\"total_pair_deficit\":"<<demand<<",\"max_label_score\":"<<sortedScore[0]<<",\"top_k_bound\":"<<k
        <<",\"top_previous_score\":"<<(k?acc-sortedScore[k-1]:0)<<",\"top_k_score\":"<<acc<<",\"disjoint_clause_bound\":"<<greedy
        <<",\"disjoint_residues\":";arr(selected);
    cout<<",\"missing_labels_at_least\":"<<m<<",\"one_use_mark_cap\":"<<2*q-m<<"}";
  }
  cout<<"]}"<<flush;
 }
 cout<<"\n]\n";
}

// Compute the maximum number of repeated-colour directions for each ordinary
// 3-graph. Input lines are lexicographic triple bitstrings, one per graph.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
struct Solver {
  int n, full;
  vector<vector<unsigned>> conflicts;
  vector<vector<int>> choices, maxima;
  vector<int> order, selection, witness;
  int best=0, edges=0;
  uint64_t nodes=0;
  Solver(int n,const string &bits): n(n),full((1<<n)-1),
    conflicts(n,vector<unsigned>(n)),choices(n),maxima(n,vector<int>(1<<n)),
    order(n),selection(n),witness(n) {
    if(bits.size()!=size_t(n*(n-1)*(n-2)/6)) throw runtime_error("input triple count");
    int t=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++) {
      char ch=bits[t++];if(ch!='0'&&ch!='1')throw runtime_error("bad bit");
      if(ch=='0')continue;
      edges++;
      for(auto a:{i,j,k})for(auto b:{i,j,k})if(a!=b)conflicts[a][b]|=1u<<(i+j+k-a-b);
    }
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
      for(int k=j+1;k<n;k++)if(conflicts[i][j]>>k&1)
        if(conflicts[i][j]&conflicts[i][k]&conflicts[j][k])throw runtime_error("tetrahedron");
    iota(order.begin(),order.end(),0);
    for(int i=0;i<n;i++){
      vector<bool> independent(1<<n,false);independent[0]=true;choices[i].push_back(0);
      for(int s=1;s<=full;s++){
        int j=countr_zero(unsigned(s)), rest=s&(s-1);
        independent[s]=j!=i&&independent[rest]&&!(conflicts[i][j]&rest);
        if(independent[s])choices[i].push_back(s);
        maxima[i][s]=(j==i)?maxima[i][rest]:max(maxima[i][rest],1+maxima[i][rest&~conflicts[i][j]]);
      }
      stable_sort(choices[i].begin(),choices[i].end(),[](int a,int b){return popcount(unsigned(a))>popcount(unsigned(b));});
    }
    stable_sort(order.begin(),order.end(),[this](int a,int b){return choices[a].size()<choices[b].size();});
  }
  void search(int depth,int score,vector<int> &available) {
    nodes++;if(depth==n){if(score>best){best=score;witness=selection;}return;}
    int remaining=0;
    for(int a=depth+1;a<n;a++){int j=order[a];remaining+=maxima[j][available[j]];}
    int i=order[depth];
    if(score+remaining+maxima[i][available[i]]<=best)return;
    for(int row:choices[i]){
      int num=popcount(unsigned(row));if(score+remaining+num<=best)break;
      if(row&~available[i])continue;
      vector<int> child=available;
      for(unsigned t=row;t;t&=t-1)child[countr_zero(t)]&=~(1<<i);
      selection[i]=row;search(depth+1,score+num,child);
    }
  }
  void verify() const {
    int total=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(witness[i]>>j&1) {
      if(i==j || (witness[j]>>i&1) || (conflicts[i][j]&witness[i]))
        throw runtime_error("invalid directed witness");
      total++;
    }
    if(total!=best) throw runtime_error("witness size mismatch");
  }
};
int main(int argc,char **argv){
  if(argc!=2 && argc!=3) return 2;
  int scoreThreshold=argc==3?stoi(argv[2]):0;
  if(scoreThreshold<0)return 2;
  int n=stoi(argv[1]);if(n<3||n>16)return 2;
  string bits;int row=0;
  while(cin>>bits){
    Solver s(n,bits);vector<int> avail(n,(1<<n)-1);
    if(scoreThreshold)s.best=max(0,scoreThreshold-2*s.edges-1);
    s.search(0,0,avail);
    if(scoreThreshold && 2*s.edges+s.best<scoreThreshold){
      cout<<row++<<" "<<s.edges<<" -1 "<<s.nodes<<"\n";
      continue;
    }
    s.verify();
    cout<<row++<<" "<<s.edges<<" "<<s.best<<" "<<s.nodes;
    for(int r:s.witness)cout<<" "<<r;
    cout<<"\n";
  }
  return row?0:2;
}

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;

struct Propagator {
  vector<vector<int>> db, watches;
  vector<int> units, value, queue, hints;
  int n;
  static int key(int x) { return 2*abs(x)+(x<0); }
  Propagator(int n, vector<vector<int>> d) : db(move(d)), watches(2*n+2), value(n+1), n(n) {
    for (int i=0;i<(int)db.size();++i) {
      if(db[i].size()==1) units.push_back(i);
      else { watches[key(db[i][0])].push_back(i);watches[key(db[i][1])].push_back(i); }
    }
  }
  int val(int l) {return l>0?value[l]:-value[-l];}
  bool force(int l,int reason) {
    int v=val(l);
    if(v==1)return true;
    if(reason>=0)hints.push_back(reason+1);
    if(v==-1)return false;
    value[abs(l)]=l>0?1:-1;
    queue.push_back(l);return true;
  }
  bool conflict(const vector<int> &clause) {
    fill(value.begin(),value.end(),0);queue.clear();hints.clear();
    for(int x:clause) if(!force(-x,-1)) return true;
    for(int i:units) if(!force(db[i][0],i))return true;
    for(unsigned q=0;q<queue.size();++q) {
      int bad=-queue[q];auto &ws=watches[key(bad)];unsigned j=0;
      while(j<ws.size()) {
        int i=ws[j];auto &c=db[i];
        if(c[0]==bad)swap(c[0],c[1]);
        if(c[1]!=bad)abort();
        int o=c[0];
        if(val(o)==1){++j;continue;}
        unsigned t=2;
        while(t<c.size() && val(c[t])==-1)++t;
        if(t<c.size()){
          swap(c[1],c[t]);watches[key(c[1])].push_back(i);
          ws[j]=ws.back();ws.pop_back();continue;
        }
        if(!force(o,i))return true;
        ++j;
      }
    }
    return false;
  }
};
int main(int argc,char**argv) {
  if(argc!=5)return 2;
  ifstream in(argv[1]), candidates(argv[2]);
  ofstream rows(argv[3]), proof(argv[4]);
  string tag,fmt;int n,m;in>>tag>>fmt>>n>>m;vector<vector<int>> db;
  for(int i=0;i<m;++i){vector<int> c;int x;while(in>>x && x)c.push_back(x);db.push_back(move(c));}
  Propagator p(n,move(db));int added=0, tests=0;string line;
  while(getline(candidates,line)) {
    stringstream ss(line);vector<int> c;int x;
    while(ss>>x && x) c.push_back(x);
    ++tests;if(!p.conflict(c))continue;
    proof << m+(++added) << ' ';
    for(int v:c){rows<<v<<' ';proof<<v<<' ';}
    rows<<"0\n";proof<<"0 ";
    for(int i:p.hints)proof<<i<<' ';
    proof<<"0\n";
  }
  cout<<"candidates="<<tests<<" independent-base-RUP="<<added<<"\n";
}

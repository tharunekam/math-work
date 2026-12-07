#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

using namespace std;

int main(int argc,char **argv) {
  const int limit=stoi(argv[1]);
  const vector<int> primes={3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83};
  string line;
  while(getline(cin,line)){
    istringstream ss(line);string a,b,c;ss>>a>>b>>c;unsigned seed;vector<int> marks;while(ss>>seed)marks.push_back(seed);
    vector<vector<bool>> masks;for(int p:primes){
      vector<bool> sq(p),good(p);for(int k=0;k<p;k++)sq[k*k%p]=true;
      int cm=0,bm=0,am=0;for(char ch:a)am=(10*am+(ch-48))%p;for(char ch:c)cm=(10*cm+(ch-48))%p;for(char ch:b)bm=(10*bm+(ch-48))%p;
      for(int x=0;x<p;x++)good[x]=sq[(long long)(1+am*x)*(1+bm*x)*(1+cm*x)%p];
      masks.push_back(good);
    }
    vector<int> wheel={0};int m=1;
    for(int i=0;i<6;i++){int p=primes[i];vector<int>w;
      for(auto x:wheel)for(int v=x;v<m*p;v+=m)if(masks[i][v%p])w.push_back(v);
      wheel.swap(w);m*=p;
    }
    for(int r:wheel)for(int x=r?r:m;x<=limit;x+=m){
      unsigned i=6;while(i<masks.size()&&masks[i][x%primes[i]])i++;
      if(i<masks.size())continue;
      marks.push_back(x);
    }
    sort(marks.begin(),marks.end());marks.erase(unique(marks.begin(),marks.end()),marks.end());
    cout<<a<<" "<<b<<" "<<c;for(int x:marks)cout<<" "<<x;cout<<"\n";
  }
}

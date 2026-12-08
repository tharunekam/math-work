#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
  int r=stoi(argv[1]);string g;uint64_t raw=0,budget=0,hard=0;
  while(getline(cin,g)){
    if(g.empty())continue;
    int n=g[0]-63;
    assert(n==13+r && g.size()==1+(n*(n-1)/2+5)/6);
    vector<int>blocks(r);int bit=0;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++,bit++){
      if(!(((g[1+bit/6]-63)>>(5-bit%6))&1))continue;
      assert(i<13&&j>=13);blocks[j-13]|=1<<i;
    }
    int used=0,loss=0;for(int b:blocks){int s=__builtin_popcount((unsigned)b);assert(3<=s&&s<=5);used|=b;loss+=s*(s-1)/2-1;}
    assert(used==8191);raw++;if(loss>23)continue;budget++;
    vector<int>adj(r);
    for(int i=0;i<r;i++)for(int j=0;j<i;j++)if(blocks[i]&blocks[j]){
      assert(__builtin_popcount((unsigned)(blocks[i]&blocks[j]))==1);adj[i]|=1<<j;adj[j]|=1<<i;
    }
    array<int,5> classes{},witness{};
    auto search=[&](auto&&self,int uncolored,int colors)->bool{
      if(!uncolored){witness=classes;return true;}
      int best=-1,choices=0,maxScore=-1;
      for(int t=uncolored;t;t&=t-1){
        int i=__builtin_ctz((unsigned)t),available=0;
        for(int c=0;c<min(5,colors+1);c++)if(!(classes[c]&adj[i]))available|=1<<c;
        if(!available)return false;
        int score=32*(5-__builtin_popcount((unsigned)available))+__builtin_popcount((unsigned)(adj[i]&uncolored));
        if(score>maxScore){maxScore=score;best=i;choices=available;}
      }
      int member=1<<best;
      for(int s=choices;s;s&=s-1){int c=__builtin_ctz((unsigned)s);classes[c]|=member;
        bool yes=self(self,uncolored^member,max(colors,c+1));classes[c]^=member;
        if(yes)return true;
      }
      return false;
    };
    if(search(search,(1<<r)-1,0)){
      int coverage=0;for(int members:witness){assert(!(coverage&members));coverage|=members;
        for(int t=members;t;t&=t-1)assert(!(members&adj[__builtin_ctz((unsigned)t)]));}
      assert(coverage==(1<<r)-1);continue;
    }
    hard++;sort(blocks.begin(),blocks.end());for(int j=0;j<r;j++)cout<<(j?",":"")<<blocks[j];cout<<"\n";
  }
  cerr<<"rank="<<r<<" generated="<<raw<<" within_loss="<<budget<<" hard="<<hard<<"\n";
}

#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
using namespace std;
// Coordinates -40..80 (121 bits) for a red subset in [0,40].
using U=unsigned __int128;
int bound=32, maxred=8;
vector<int> red={0};
long long nodes=0, motifs=0;
U bit(int x){return U(1)<<(x+40);}
void rec(int start,U blue) {
  ++nodes;
  if(red.size()>=5){
    for(int d=1;d<=3*bound/16;d++){
      U b2=blue&(blue>>d);
      U b4=b2&(b2>>(2*d));
      U b8=b4&(b4>>(4*d));
      U b16=b8&(b8>>(8*d));
      U eq=b16&(blue>>(16*d));
      if(eq){
        auto lo=(unsigned long long)eq;
        int a=(lo?__builtin_ctzll(lo):64+__builtin_ctzll((unsigned long long)(eq>>64)))-40;
        for(int x:red)cout<<x<<' ';
        cout<<"| "<<a<<' '<<d<<'\n';++motifs;return;
      }
    }
  }
  if((int)red.size()==maxred)return;
  for(int x=start;x<=bound;x++){
    if(blue&bit(x))continue;
    U b=blue;
    for(int y:red){
      b|=bit(2*x-y)|bit(2*y-x);
      if(!((x+y)&1))b|=bit((x+y)/2);
    }
    red.push_back(x);rec(x+1,b);red.pop_back();
  }
}
int main(int argc,char**argv){if(argc>1)bound=atoi(argv[1]);if(argc>2)maxred=atoi(argv[2]);if(bound>40)return 2;rec(1,0);cerr<<nodes<<" nodes "<<motifs<<" conflicts\n";}

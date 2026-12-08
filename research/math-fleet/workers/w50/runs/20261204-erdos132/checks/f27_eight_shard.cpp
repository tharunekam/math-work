// Reuse the immutable seven-palette implementation, with a separate sharded entry point.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main seven_replay_main
#include "f27_seven_verified.cpp"
#undef main
#pragma GCC diagnostic pop
#include <stdexcept>
#include <string>
int main(int argc,char **argv){
  if(argc!=4){cerr<<"usage: f27_eight_shard FORM LO HI\n";return 2;}
  int form=stoi(argv[1]),lo=stoi(argv[2]),hi=stoi(argv[3]);
  if(form<0||form>1||lo<0||hi<=lo)return 2;
  for(int a=0;a<q;a++)for(int b=0;b<q;b++){M[a][b]=mul(a,b);S[a][b]=sub(a,b);}
  genPalettes(0,1,8);long long fullWeight=0;for(auto r:reps)fullWeight+=r.weight;
  assert(fullWeight==1562275);if(hi>int(reps.size()))return 2;
  for(int a=0;a<N;a++){int x=a/q,y=a%q;norm[a]=form?S[M[x][x]][M[2][M[y][y]]]:M[x][y];}
  for(int a=0;a<N;a++)for(int b=0;b<N;b++){int d=norm[q*S[a/q][b/q]+S[a%q][b%q]];diff[a][b]=d;layers[a][d].set(b);}
  long long weight=0,greedyNodes=0,largeReps=0,largeWeight=0,totalTested=0,totalBad=0;
  int maxN=0,minRareAll=q;map<int,long long> hist;
  cout<<"form "<<form<<" interval "<<lo<<":"<<hi<<" totalReps "<<reps.size()<<" totalWeight "<<fullWeight<<endl;
  for(int i=lo;i<hi;i++){
    auto r=reps[i];weight+=r.weight;Bits V;
    for(int d=1;d<q;d++)if(has(r.m,d))V.merge(layers[0][d]);
    for(int a=0;a<N;a++)if((V.a[a/64]>>(a%64))&1){adj[a]=Bits{};for(int d=1;d<q;d++)if(has(r.m,d))adj[a].merge(layers[a][d]);adj[a]=adj[a]&V;}
    best=0;nodes=0;path.clear();witness.clear();search(V);int n=best+1;maxN=max(maxN,n);greedyNodes+=nodes;hist[n]+=r.weight;
    for(int a:witness){assert(has(r.m,diff[0][a]));for(int b:witness)if(a!=b)assert(has(r.m,diff[a][b]));}
    if(n>=11){++largeReps;largeWeight+=r.weight;tested=bad=0;minRare=q;badWitness.clear();rarity(V,r.m);totalTested+=tested;totalBad+=bad;minRareAll=min(minRareAll,minRare);cout<<"large "<<i<<" mask "<<r.m<<" weight "<<r.weight<<" max "<<n<<" tested "<<tested<<" bad "<<bad<<" minRare "<<minRare;if(bad){cout<<" witness 0";for(int v:badWitness)cout<<","<<v;}cout<<endl;}
  }
  cout<<"COMPLETE weight "<<weight<<" nodes "<<greedyNodes<<" max "<<maxN<<" largeReps "<<largeReps<<" largeWeight "<<largeWeight<<" tested "<<totalTested<<" bad "<<totalBad<<" minRare "<<minRareAll<<" hist";
  for(auto [n,c]:hist)cout<<" "<<n<<":"<<c;cout<<endl;
  return 0;
}

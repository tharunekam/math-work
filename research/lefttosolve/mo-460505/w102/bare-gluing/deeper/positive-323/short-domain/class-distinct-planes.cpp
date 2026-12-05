// A nonvector plane cannot meet a distinct geometry plane in four points
// or three points known to be noncollinear. Apply this to forced memberships.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int V=2187,F=3481,M=V*F;
static int16_t add[V][V],negp[V],repr[V];
static int D[V],ns[V];
template<class T> vector<T> load(const char*file,int n){
 ifstream in(file,ios::binary);vector<T> out(n);in.read((char*)out.data(),sizeof(T)*n);
 if(!in||in.get()!=EOF)throw runtime_error("invalid binary size");return out;
}
int main(int argc,char**argv){
 if(argc!=7){cerr<<"class-distinct-planes groups statuses mask geometry subsets proof\n";return 2;}
 for(int u=0;u<V;u++)for(int v=0;v<V;v++){int a=u,b=v,z=0;for(int p=1;p<V;p*=3){z+=p*((a%3+b%3)%3);a/=3;b/=3;}add[u][v]=z;}
 for(int x=0;x<V;x++){negp[x]=add[x][x];repr[x]=min(x,(int)negp[x]);}
 auto key=load<int32_t>(argv[1],M);auto raw=load<uint8_t>(argv[2],M);auto mask=load<uint8_t>(argv[3],(V*V+7)/8);
 ifstream native(argv[4]);for(int&d:D)native>>d;for(int&k:ns)native>>k;if(!native)throw runtime_error("incomplete native geometry");
 auto nonlinear=[&](int x,int y,int z){int t=add[x][add[y][z]];
  for(int d:{repr[add[x][negp[y]]],repr[add[x][negp[z]]],repr[add[y][negp[z]]]}){int i=d*V+t;
   if((D[d]>=0&&D[d]!=t)||(t==0&&ns[d])||((mask[i/8]>>(i%8))&1))return true;
  }return false;};
 ifstream file(argv[5]);int n;file>>n;if(n!=9477)throw runtime_error("invalid subsets");
 vector<vector<int16_t>> subsets(n),covers(V);
 for(int i=0;i<n;i++){int a,t,s,count;file>>a>>t>>s>>count;for(int j=0;j<count;j++){int x;file>>x;subsets[i].push_back(x);covers[x].push_back(i);}}
 if(!file)throw runtime_error("truncated subsets");
 ofstream log(argv[6]);vector<uint8_t> state(M);
 for(int i=0;i<M;i++)state[key[i]]=raw[i];
 vector<int> stamps(n,-1);vector<array<uint16_t,4>> dynamic(n);
 vector<uint8_t> dynamic_count(n);int tick=0,new_false=0,direct=0;
 for(int f=0;f<F;f++){
  // The independent point-completion project owns conditional trials on registry row 2.
  if(f==2)continue;
  int row=f*V;vector<int> fixed;vector<pair<int,int>> unknown;
  for(int x=0;x<V;x++){int c=key[row+x];if(state[c]==1)fixed.push_back(x);else if(!state[c])unknown.push_back({c,x});}
  vector<int> nfixed(n,0),active;vector<array<uint16_t,4>> base(n);
  for(int x:fixed)for(int s:covers[x]){
   if(!nfixed[s])active.push_back(s);if(nfixed[s]<4)base[s][nfixed[s]]=x;++nfixed[s];
  }
  for(int s:active)if(nfixed[s]>=4&&nfixed[s]!=(int)fixed.size())throw runtime_error("contradictory initial fragment");
  auto report=[&](int c,int s,int count,const array<uint16_t,4>&w){
   if(state[c])return false;state[c]=2;++new_false;log<<c<<" "<<f<<" "<<s<<" "<<count;
   for(int j=0;j<count;j++)log<<" "<<w[j];log<<"\n";return true;
  };
  for(int s:active){
   if(nfixed[s]<2||nfixed[s]==(int)fixed.size())continue;
   for(int h:subsets[s]){
    int c=key[row+h];if(state[c])continue;
    auto w=base[s];int k=nfixed[s];w[k++]=h;
    if(k==4||(k==3&&nonlinear(w[0],w[1],w[2])))direct+=report(c,s,k,w);
   }
  }
  sort(unknown.begin(),unknown.end());
  for(size_t i=0;i<unknown.size();){
   size_t j=i+1;while(j<unknown.size()&&unknown[j].first==unknown[i].first)j++;
   int c=unknown[i].first;size_t start=i;i=j;if(state[c]||j-start<2)continue;
   ++tick;bool done=false;
   for(size_t k=start;k<j&&!done;k++){int h=unknown[k].second;
    for(int s:covers[h]){
     if(nfixed[s]==(int)fixed.size())continue;
     if(stamps[s]!=tick){stamps[s]=tick;dynamic[s]=base[s];dynamic_count[s]=nfixed[s];}
     auto&w=dynamic[s];int count=dynamic_count[s];w[count++]=h;dynamic_count[s]=count;
     if(count==4||(count==3&&nonlinear(w[0],w[1],w[2]))){report(c,s,count,w);done=true;break;}
    }
   }
  }
 }
 ofstream out(string(argv[6])+".bin",ios::binary);long long outside=0;
 for(int c:key){out.put(state[c]);outside+=state[c]==2;}
 cerr<<"newly false classes "<<new_false<<" single-point witnesses "<<direct<<" outside "<<outside<<"\n";
}

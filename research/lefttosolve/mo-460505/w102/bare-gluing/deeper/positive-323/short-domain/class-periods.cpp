// Conditional periods of nonvector planes. The independently running P1 point
// enumeration owns registry row 2, which this generator omits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int V=2187,F=3481,M=V*F;
static int16_t A[V][V],minusv[V],repr[V];static int D[V],NS[V];
int add(int x,int y){return A[x][y];}int sub(int x,int y){return A[x][minusv[y]];}
template<class T> vector<T> load(const char*path,int n){vector<T> v(n);ifstream in(path,ios::binary);in.read((char*)v.data(),sizeof(T)*n);if(!in||in.get()!=EOF)throw runtime_error("bad input");return v;}
int main(int argc,char**argv){
 if(argc!=6){cerr<<"class-periods groups memberships mask geometry.txt output.txt\n";return 2;}
 for(int x=0;x<V;x++)for(int y=0;y<V;y++){int k=1,a=x,b=y,z=0;while(k<V){z+=k*((a%3+b%3)%3);a/=3;b/=3;k*=3;}A[x][y]=z;}
 for(int x=0;x<V;x++){minusv[x]=add(x,x);repr[x]=min(x,(int)minusv[x]);}
 auto keys=load<int32_t>(argv[1],M);auto before=load<uint8_t>(argv[2],M);
 auto mask=load<uint8_t>(argv[3],(V*V+7)/8);
 ifstream dat(argv[4]);for(int&i:D)dat>>i;for(int&i:NS)dat>>i;if(!dat)throw runtime_error("wrong geometry");
 ofstream log(argv[5]);vector<uint8_t> state(M);
 for(int id=0;id<M;id++)state[keys[id]]=before[id];
 auto nonlinear=[&](int x,int y,int z){
  int t=add(x,add(y,z));for(int r:{repr[sub(x,y)],repr[sub(x,z)],repr[sub(y,z)]}){
   int pos=r*V+t;if((D[r]>=0&&D[r]!=t)||(!t&&NS[r])||((mask[pos/8]>>(pos%8))&1))return true;
  }return false;
 };
 struct Period{int r,len;array<int,4> shared;};
 uint32_t tick=0,last[V]={};uint8_t n[V]={};int16_t quart[V][4];vector<int> seen;long long examined=0,exclusions=0,period_hypotheses=0;
 for(int f=0;f<F;f++){
  if(f==2)continue;
  int row=f*V;vector<int> required;vector<pair<int,int>> others;
  for(int x=0;x<V;x++){int k=keys[row+x];if(state[k]==1)required.push_back(x);else if(!state[k])others.push_back({k,x});}
  sort(others.begin(),others.end());
  for(size_t i=0;i<others.size();){
   size_t j=i+1;while(j<others.size()&&others[j].first==others[i].first)j++;
   int c=others[i].first;vector<int> H=required;for(size_t a=i;a<j;a++)H.push_back(others[a].second);i=j;
   if(state[c])continue;
   ++examined;int witness=-1;char cause=0;vector<Period> history;
   if(H.size()>27)throw runtime_error("capacity already enforced");
   while(!cause){
    ++tick;seen.clear();
    for(size_t a=1;a<H.size();a++)for(size_t b=0;b<a;b++){
     int x=H[a],y=H[b],s=sub(x,y),r=repr[s];
     if(last[r]!=tick){last[r]=tick;n[r]=0;seen.push_back(r);}
     if(n[r]<4)quart[r][n[r]++]=s==r?x:y;
    }
    bool grew=false;
    for(int r:seen){
     if(n[r]<3||(n[r]==3&&!nonlinear(quart[r][0],quart[r][1],quart[r][2])))continue;
     if(!history.empty()&&history[0].r==r)continue;
     Period p{};p.r=r;p.len=n[r];for(int k=0;k<p.len;k++)p.shared[k]=quart[r][k];
     history.push_back(p);++period_hypotheses;
     if(NS[r]){cause='N';break;}
     if(history.size()>=2){cause='I';break;}
     size_t oldsize=H.size();
     for(size_t k=0;k<oldsize&&!cause;k++)for(int s:{r,int(minusv[r])}){
      int z=add(H[k],s);if(find(H.begin(),H.end(),z)!=H.end())continue;
      H.push_back(z);if(state[keys[row+z]]==2){cause='E';witness=z;break;}
      if(H.size()>=28){cause='O';break;}
     }
     grew=H.size()!=oldsize;if(grew||cause)break;
    }
    if(!grew&&!cause)break;
   }
   if(cause){state[c]=2;++exclusions;log<<c<<" "<<f<<" "<<cause<<" "<<witness<<" "<<history.size();
    for(const auto&p:history){log<<" "<<p.r<<" "<<p.len;for(int k=0;k<p.len;k++)log<<" "<<p.shared[k];}log<<"\n";}
  }
 }
 ofstream out(string(argv[5])+".bin",ios::binary);long long outside=0;
 for(int c:keys){out.put(state[c]);outside+=(state[c]==2);}
 cerr<<"tested "<<examined<<" conditional memberships; "<<period_hypotheses<<" period events, "<<exclusions<<" false classes, "<<outside<<" outside cells\n";
}

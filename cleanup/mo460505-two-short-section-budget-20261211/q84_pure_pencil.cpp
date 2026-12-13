#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using Mask=__uint128_t; using Vec=array<int,5>;
int pop(Mask a){return __builtin_popcountll((uint64_t)a)+__builtin_popcountll((uint64_t)(a>>64));}
Mask bit(int i){return Mask(1)<<i;}
int dot(Vec a,Vec b){int s=0;for(int i=0;i<5;i++)s+=a[i]*b[i];return s%3;}
Vec norm(Vec a){for(int x:a)if(x){if(x==2)for(int &v:a)v=v*2%3;break;}return a;}
int main(){vector<Vec> V;for(int n=1;n<243;n++){int k=n;Vec a{};for(int i=0;i<5;i++){a[i]=k%3;k/=3;}if(norm(a)==a)V.push_back(a);}assert(V.size()==121);
 int z=find(V.begin(),V.end(),Vec{1,0,0,0,0})-V.begin();
 vector<Mask> hp(121);for(int i=0;i<121;i++)for(int j=0;j<121;j++)if(!dot(V[i],V[j]))hp[i]|=bit(j);
 for(int type=3;type<=4;type++){
  vector<Vec> dirs={{0,1,0,0,0},{0,0,1,0,0},type==3?Vec{0,1,1,0,0}:Vec{0,0,0,1,0}};
  Mask nine=0,sbase=0;vector<int> rays;for(Vec d:dirs)for(int a=0;a<3;a++){d[0]=a;auto p=norm(d);int i=find(V.begin(),V.end(),p)-V.begin();assert(i<121);nine|=bit(i);sbase^=hp[i];rays.push_back(i);}assert(pop(nine)==9);
  vector<int> candidates;for(int i=0;i<121;i++)if(!(nine&bit(i)))candidates.push_back(i);
  long long all=0, size=0, hits=0, named=0, hist=0;map<pair<int,int>,long long> slices;
  for(int i=0;i<(int)candidates.size();i++)for(int j=i+1;j<(int)candidates.size();j++)for(int k=j+1;k<(int)candidates.size();k++)for(int l=k+1;l<(int)candidates.size();l++){
   all++;Mask s=sbase^hp[candidates[i]]^hp[candidates[j]]^hp[candidates[k]]^hp[candidates[l]];if(pop(s)!=60)continue;size++;bool in=(candidates[i]==z||candidates[j]==z||candidates[k]==z||candidates[l]==z);int sl=pop(s&hp[z]);slices[{in,sl}]++;if(!((in&&sl==24)||(!in&&(sl==15||sl==21))))continue;hits++;
   bool ok=true;int singles=0;for(int t=0;t<9;t++){int k=pop(s&hp[rays[t]]);if(k!=18&&k!=24){ok=false;break;}singles+=(k==18);}if(!ok||singles!=6)continue;
   for(int t:{candidates[i],candidates[j],candidates[k],candidates[l]})if(pop(s&hp[t])!=24)ok=false;if(!ok)continue;named++;
   array<int,7> h{};for(int t=0;t<121;t++){int a=pop(s&hp[t])-15;if(a<0||a%3||a/3>6){ok=false;break;}h[a/3]++;}if(ok&&h==array<int,7>{24,6,84,7,0,0,0})hist++;
  }
  cout<<"rank="<<type<<" total="<<all<<" size60="<<size<<" hits="<<hits<<" named="<<named<<" hist="<<hist<<" slices:";for(auto [x,y]:slices)cout<<" "<<x.first<<","<<x.second<<":"<<y;cout<<"\n";
 }
}

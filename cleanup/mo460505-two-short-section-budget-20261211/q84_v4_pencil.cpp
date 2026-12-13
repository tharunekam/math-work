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
 int p=find(V.begin(),V.end(),Vec{1,0,0,0,0})-V.begin(),z=find(V.begin(),V.end(),Vec{0,1,0,0,0})-V.begin();
 vector<Mask> hp(121);for(int i=0;i<121;i++)for(int j=0;j<121;j++)if(!dot(V[i],V[j]))hp[i]|=bit(j);
 for(int type=3;type<=4;type++){
  vector<Vec> dirs={{0,1,0,0,0},{0,0,1,0,0},type==3?Vec{0,1,1,0,0}:Vec{0,0,0,1,0}};
  Mask nine=0,sbase=0;vector<int> rays;for(Vec d:dirs)for(int a=0;a<3;a++){d[0]=a;int i=find(V.begin(),V.end(),norm(d))-V.begin();assert(i<121);nine|=bit(i);if(i!=z){sbase^=hp[i];rays.push_back(i);}}assert(pop(nine)==9&&rays.size()==8);
  vector<int> C;for(int i=0;i<121;i++)if(!(nine&bit(i)))C.push_back(i);
  long long all=0,size=0,center=0,zpass=0,named=0,hist=0;
  for(int i=0;i<(int)C.size();i++)for(int j=i+1;j<(int)C.size();j++)for(int k=j+1;k<(int)C.size();k++)for(int l=k+1;l<(int)C.size();l++){
   Mask base=sbase^hp[C[i]]^hp[C[j]]^hp[C[k]]^hp[C[l]];
   for(int m=l+1;m<(int)C.size();m++){
    all++;Mask s=base^hp[C[m]];if(pop(s)!=60)continue;size++;bool in=(C[i]==p||C[j]==p||C[k]==p||C[l]==p||C[m]==p);int sl=pop(s&hp[p]);if(!((in&&sl==24)||(!in&&(sl==15||sl==21))))continue;center++;
    if(pop(s&hp[z])!=27)continue;zpass++;
    bool ok=true;for(int t:rays)if(pop(s&hp[t])!=18){ok=false;break;}if(!ok)continue;
    for(int t:{C[i],C[j],C[k],C[l],C[m]})if(pop(s&hp[t])!=24)ok=false;if(!ok)continue;named++;
    array<int,7> h{};for(int t=0;t<121;t++){int a=pop(s&hp[t])-15;if(a<0||a%3||a/3>6){ok=false;break;}h[a/3]++;}if(ok&&h==array<int,7>{23,8,84,5,1,0,0})hist++;
   }
  }
  cout<<"rank="<<type<<" total="<<all<<" size60="<<size<<" center="<<center<<" zpass="<<zpass<<" named="<<named<<" hist="<<hist<<"\n";
 }
}

// Group all printed cone presentations by actual ground isomorphism.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using Faces=vector<int>;
struct Shape{
 vector<vector<int>> groups;
 vector<vector<int>> signature;
 Faces faces;
 Shape(Faces rows):faces(move(rows)){
  sort(faces.begin(),faces.end());
  array<int,9> d{};int both[9][9]{};
  for(int r:faces)for(int i=0;i<9;i++)if(r>>i&1){
   d[i]++;for(int j=0;j<9;j++)if(r>>j&1)both[i][j]++;
  }
  map<vector<int>,vector<int>> group;
  for(int i=0;i<9;i++)if(d[i]){
   vector<int> k;
   for(int j=0;j<9;j++)if(j!=i&&d[j])k.push_back(100*d[j]+both[i][j]);
   sort(k.begin(),k.end());k.insert(k.begin(),d[i]);group[k].push_back(i);
  }
  for(auto&[k,g]:group){auto s=k;s.push_back(int(g.size()));signature.push_back(s);groups.push_back(g);}
 }
 bool isomorphic(const Shape& ref) const{
  if(signature!=ref.signature)return false;
  array<int,9> labels{};
  auto enter=[&](auto self,int group)->bool{
   if(group==(int)groups.size()){
    for(int r:faces){int t=0;for(unsigned i=r;i;i&=i-1)t|=labels[countr_zero(i)];
     if(!binary_search(ref.faces.begin(),ref.faces.end(),t))return false;}
    return true;
   }
   auto map=ref.groups[group];
   do{
    for(int k=0;k<(int)map.size();k++)labels[groups[group][k]]=1<<map[k];
    if(self(self,group+1))return true;
   }while(next_permutation(map.begin(),map.end()));
   return false;
  };
  return enter(enter,0);
 }
};
int main(){
 map<vector<vector<int>>,vector<pair<Shape,long long>>> types;
 string line;
 while(getline(cin,line)){
  istringstream in(line);string tag;int w,g,t;in>>tag>>w>>g;
  if(tag!="unsigned"||!(in>>t))continue;
  Faces q; array<bool,256> odd{};
  do{q.push_back(t);for(unsigned j=t;j;j&=j-1)odd[t^(j&-j)]=!odd[t^(j&-j)];}while(in>>t);
  for(int r=0;r<256;r++)if(odd[r])q.push_back(256+r);
  if((int)q.size()!=w) return 2;
  Shape f(q);auto& ts=types[f.signature];bool found=false;
  for(auto&[ref,count]:ts)if(f.isomorphic(ref)){count++;found=true;break;}
  if(!found)ts.emplace_back(f,1);
 }
 for(auto& [_,ts]:types)for(auto&[f,count]:ts){cout<<count;for(int r:f.faces)cout<<" "<<r;cout<<"\n";}
}

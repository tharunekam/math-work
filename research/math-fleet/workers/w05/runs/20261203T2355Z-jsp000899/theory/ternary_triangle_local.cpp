#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;using V=array<int,8>;using T=array<int,3>;
const int N=18;int vals[8]={0,1,0,0,2,0,0,1},ids[10]={0,0,0,1,2,3,4,5,6,7};
int color(int k){k=abs(k)%N;return ids[min(k,N-k)];}
struct Constraint{T id;T pwr;};vector<Constraint> tests;vector<char> sq;int currentMod;
int pow3(int k){int x=1;while(k--)x*=3;return x;}
bool pass(const V&u){for(auto f:tests){
 int a=u[f.id[0]]*f.pwr[0]%currentMod,b=u[f.id[1]]*f.pwr[1]%currentMod,c=u[f.id[2]]*f.pwr[2]%currentMod;
 int h=(2*(a*b+b*c+c*a)-a*a-b*b-c*c)%currentMod;if(h<0)h+=currentMod;
 if(!sq[h])return false;
 }return true;}
void lift(const V&src,V&v,int k,int step,vector<V>&out){
 if(k==8){if(pass(v))out.push_back(v);return;}
 for(int j=0;j<3;++j){v[k]=src[k]+j*step;lift(src,v,k+1,step,out);}
}
int main(int argc,char**argv){
 int limit=atoi(argv[1]);set<T> distinct;
 for(int i=1;i<N;++i)for(int j=i+1;j<N;++j){T ar{color(i),color(j),color(j-i)};sort(ar.begin(),ar.end());distinct.insert(ar);}
 for(auto ar:distinct){int m=min({vals[ar[0]],vals[ar[1]],vals[ar[2]]});T s;for(int i=0;i<3;++i)s[i]=pow3(vals[ar[i]]-m);tests.push_back({ar,s});}
 cout<<"triangle types "<<tests.size()<<"\n";vector<V> points{{1,1,1,1,1,1,1,1}};
 for(int k=2;k<=limit;++k){
   currentMod=pow3(k);sq.assign(currentMod,0);for(int j=0;j<currentMod;++j)sq[3*j*j%currentMod]=1;
   vector<V> next;V v{};v[0]=1;for(auto&p:points)lift(p,v,1,currentMod/3,next);
   points.swap(next);cout<<"precision "<<currentMod<<" residue assignments "<<points.size()<<endl;
   if(points.empty())break;
 }
}

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
constexpr int P3[]={1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441,1594323};
struct Vec{unsigned one=0,two=0;};
Vec convert(int number,int n){Vec v;for(int j=0;j<n;j++,number/=3){if(number%3==1)v.one|=1u<<j;if(number%3==2)v.two|=1u<<j;}return v;}
Vec dual(Vec v,int n,int sign){if(sign){unsigned bit=1u<<(n-1),s=(v.one^v.two)&bit;v.one^=s;v.two^=s;}return v;}
int dot(Vec v,Vec w){return (__builtin_popcount((v.one&w.one)|(v.two&w.two))+2*__builtin_popcount((v.one&w.two)|(v.two&w.one)))%3;}
struct Model{
 int row,word,s,rank,neg,w,rad,dim; vector<array<int,4>> blocks;array<int,18> fixed{};array<Vec,18> column{};bool covered[18][18]{};
};
struct Add {
 int n=729;vector<unsigned short>plus,canon,opp;
 Add():plus(n*n),canon(n),opp(n){
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)plus[a*n+b]=(a%3+b%3)%3+3*plus[(a/3)*n+b/3];
  for(int a=0;a<n;a++){opp[a]=plus[a*n+a];canon[a]=min<unsigned short>(a,opp[a]);}
 }
 int add(int x,int y)const{return canon[plus[x*n+y]];}
};
#include "signed-edge-conflicts.hpp"
int check(const Model& M,array<int,18>& x,const Add& group){
 array<unsigned char,6561> mark{},owner{};
 for(int i=0;i<18;i++){x[i]=group.canon[x[i]];if(!x[i]||mark[x[i]])return 0;mark[x[i]]=1;}
 for(int i=0;i<18;i++)for(int j=0;j<i;j++)
  if(mark[group.add(x[i],x[j])]||mark[group.add(x[i],group.opp[x[j]])])return 1;
 for(int b=0;b<M.s;b++){const auto& q=M.blocks[b];
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)
   for(int t:{group.add(x[q[i]],x[q[j]]),group.add(x[q[i]],group.opp[x[q[j]]])}){
    if(owner[t]&&owner[t]!=1+b)return 2;owner[t]=1+b;
   }
 }
 for(int i=0;i<5;i++){int missed=0;
  for(int j=0;j<18;j++)if(i!=j&&!M.covered[i][j]){
   if(owner[group.add(x[i],x[j])]||owner[group.add(x[i],group.opp[x[j]])]){
    if(++missed>2)return 3;
   }
  }
 }
 // All rank-six realizations have their weight-twelve pivot in this six-flat.
 // Cover each possible z by a known signed secant or a known point/ordinary secant.
 array<bool,729>forbidden{};
 for(int y:x)forbidden[y]=1;
 for(int i=0;i<18;i++)for(int j=0;j<i;j++){forbidden[group.add(x[i],x[j])]=1;forbidden[group.add(x[i],group.opp[x[j]])]=1;}
 for(int q=1;q<729;q++)if(owner[q])for(int y:x){forbidden[group.add(y,q)]=1;forbidden[group.add(y,group.opp[q])]=1;}
 for(int z=1;z<729;z++)if(group.canon[z]==z&&!forbidden[z]){
  auto blocked=owner;blocked[z]=1;
  for(int y:x){blocked[group.add(z,y)]=1;blocked[group.add(z,group.opp[y])]=1;}
  Conflicts test(M,x,group,blocked);if(test.run())return 4;
 }
 return 3;
}
struct StreamingSpace{
 int rank,sgn,w,root=0,first,stop;vector<int> piv,basis;vector<Vec> vectorTable,dualTable;
 vector<vector<int>> options;const vector<Model>&models;Add group;
 using Evaluation=array<uint8_t,18>;
 vector<vector<Evaluation>> evaluations;vector<array<uint64_t,5>> totals;
 StreamingSpace(const vector<Model>&m,int a,int b):rank(m[0].rank),sgn(m[0].neg),w(m[0].w),first(a),stop(b),basis(w),models(m),totals(m.size()){
  for(int i=0;i<P3[rank];i++){auto v=convert(i,rank);vectorTable.push_back(v);dualTable.push_back(dual(v,rank,sgn));}
  evaluations.resize(m.size());
  for(size_t j=0;j<models.size();j++){
   auto &M=models[j];if(M.rank!=rank||M.neg!=sgn||M.w!=w||M.dim!=6)throw logic_error("mixed polar spaces");
   auto &e=evaluations[j];e.resize(P3[rank]);
   for(int i=0;i<P3[rank];i++)for(int k=0;k<18;k++)e[i][k]=dot(vectorTable[i],M.column[k]);
  }
 }
 void consume(){
  for(size_t j=0;j<models.size();j++){const auto&M=models[j];auto x=M.fixed;
   for(int i=0;i<w;i++)for(int k=0;k<18;k++)x[k]+=P3[M.rad+i]*evaluations[j][basis[i]][k];
   int flag=check(M,x,group);totals[j][flag]++;
   if(flag==4){cout<<"W "<<root<<' '<<j;for(int y:x)cout<<' '<<y;cout<<endl;}
  }
 }
 void fill(int h){
  if(h<0){consume();return;}
  for(int v:options[h]){
   bool ok=true;for(int j=h+1;j<w;j++)if(dot(vectorTable[v],dualTable[basis[j]])){ok=false;break;}
   if(ok){basis[h]=v;fill(h-1);}
  }
 }
 void cell(){
  options.assign(w,{});
  for(int i=0;i<w;i++){
   int p=piv[i];vector<int>t{P3[p]};
   for(int j=p+1;j<rank;j++)if(!binary_search(piv.begin(),piv.end(),j)){
    int n=t.size();for(int k=0;k<n;k++){t.push_back(t[k]+P3[j]);t.push_back(t[k]+2*P3[j]);}}
   for(int v:t)if(!dot(vectorTable[v],dualTable[v]))options[i].push_back(v);
   if(options[i].empty())return;
  }
  for(int last:options.back()){
   if(root>=first&&root<stop){
    auto prev=totals;basis[w-1]=last;fill(w-2);
    cout<<"R "<<root<<' '<<last;for(size_t j=0;j<models.size();j++)for(int k=0;k<5;k++)cout<<' '<<totals[j][k]-prev[j][k];cout<<endl;
   }
   root++;
  }
 }
 void walk(int s){
  if(int(piv.size())==w){cell();return;}
  for(int p=s;p<=rank-w+int(piv.size());p++){piv.push_back(p);walk(p+1);piv.pop_back();}
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream ins(argv[1]);vector<Model>models;
 for(;;){Model M;if(!(ins>>M.row>>M.word>>M.s>>M.rank>>M.neg>>M.w>>M.rad>>M.dim))break;
  M.blocks.resize(M.s);for(auto&q:M.blocks){for(int&v:q)ins>>v;for(int i:q)for(int j:q)M.covered[i][j]=true;}
  for(int j=0;j<M.rad+M.rank;j++)for(int i=0;i<18;i++){int t;ins>>t;if(j<M.rad)M.fixed[i]+=P3[j]*t;else if(t==1)M.column[i].one|=1u<<(j-M.rad);else if(t==2)M.column[i].two|=1u<<(j-M.rad);}
  models.push_back(M);
 }
 if(models.empty())return 3;StreamingSpace G(models,stoi(argv[2]),stoi(argv[3]));G.walk(0);
 cout<<"T "<<G.root<<' '<<models.size();for(const auto&cs:G.totals)for(auto n:cs)cout<<' '<<n;cout<<endl;
}

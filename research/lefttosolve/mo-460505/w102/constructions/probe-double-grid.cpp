// Local completion forced by two productive rectangles in one trivial-stabilizer grid.
// Six ternary coordinates suffice after normalizing the first two additional defects.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int V=729;
short plus3[V][V], minus3[V][V], opposite[V], dir[V];
void prepare(){
 for(int a=0;a<V;++a) for(int b=0;b<V;++b){
  int x=a,y=b,v=0;
  for(int p=1;p<V;p*=3){v+=(x%3+y%3)%3*p;x/=3;y/=3;}
  plus3[a][b]=v;
 }
 for(int a=0;a<V;++a){opposite[a]=plus3[a][a];dir[a]=min(a,int(opposite[a]));}
 for(int a=0;a<V;++a)for(int b=0;b<V;++b)minus3[a][b]=plus3[a][opposite[b]];
}
struct State{
 array<int,V> defect{}; vector<int> points;set<int> shorts, long_holes;int error=0;
 State(){defect.fill(-1);}
 bool install(int r,int value){
  r=dir[r];
  if(r==0){error=1;return false;}
  if(value==0){
   if(defect[r]>=0){if(defect[r])error=1;return false;}
   if(long_holes.count(r)){error=1;return false;}
   for(int p:shorts){if(shorts.count(dir[plus3[p][r]])||shorts.count(dir[minus3[p][r]])){error=2;return false;}}
   shorts.insert(r);defect[r]=0;return true;
  }
  if(dir[value]==r||shorts.count(dir[value])){error=1;return false;}
  array<int,3> arms{r,dir[plus3[r][value]],dir[minus3[r][value]]};
  for(int a:arms)if(defect[a]!=-1&&defect[a]!=value){error=1;return false;}
  if(defect[r]==value)return false;
  if(long_holes.count(dir[value])){error=3;return false;}
  long_holes.insert(dir[value]);
  for(int a:arms)defect[a]=value;
  return true;
 }
 bool addpoint(int p){if(find(points.begin(),points.end(),p)!=points.end())return false;points.push_back(p);if(points.size()>27)error=4;return true;}
 void close(){
  bool changed=true;
  while(changed&&!error){
   changed=false;
   vector<int> seen=points;
   // A coset of a known long support G lies in a single host coset. If it contains
   // three selected points they must be the prescribed long orbit, since every
   // direction of G is non-short and its hole belongs to a different support.
   set<int> verified;
   for(int a=1;a<V;++a)if(defect[a]>0 && !verified.count(defect[a])){
     int v=defect[a];verified.insert(v);
     set<int> G{a,dir[v],dir[plus3[a][v]],dir[minus3[a][v]]};
     for(int x:seen){vector<int> in;
       for(int y:seen)if(x==y || G.count(dir[minus3[x][y]]))in.push_back(y);
       if(in.size()>3 || (in.size()==3 && plus3[plus3[in[0]][in[1]]][in[2]]!=v)){
         error=7;return;
       }
     }
   }
   map<int,vector<int>> lower;
   for(size_t i=0;i<seen.size();++i)for(size_t j=i+1;j<seen.size();++j){
     int x=seen[i],y=seen[j],diff=minus3[y][x],r=dir[diff];
     lower[r].push_back(diff==r?x:y);
     if(lower[r].size()>3){error=5;return;}
     int ordinary=opposite[plus3[x][y]];
     if(find(seen.begin(),seen.end(),ordinary)!=seen.end())changed|=install(r,0);
     if(defect[r]>=0)changed|=addpoint(plus3[ordinary][defect[r]]);
     if(error)return;
   }
   for(const auto& [r,base]:lower)if(base.size()==3){
     // Q ∩ (Q−r) has exactly these three points, which are a geometric line.
     int v=plus3[plus3[base[0]][base[1]]][base[2]];
     changed|=install(minus3[base[0]][base[1]],v);
     if(error)return;
   }
  }
 }
};
int main(){
 prepare();int p=1,q=3,r=9,s=27,alpha=plus3[p][r],beta=plus3[q][s];
 int d=plus3[alpha][beta],e=minus3[alpha][beta];map<int,int> errors;map<pair<int,int>,int> surviving;
 vector<pair<int,int>> good;
 for(int c=1;c<=81;++c){
  vector<int> choices;
  if(c==81){for(int f=1;f<243;++f)choices.push_back(f);choices.push_back(243);}
  else{for(int f=1;f<=81;++f)choices.push_back(f);}
  for(int f:choices){
   State t;
   for(int a:{0,p,q})for(int b:{0,r,s})t.addpoint(plus3[a][b]);
   t.addpoint(opposite[alpha]);t.addpoint(opposite[beta]);
   for(int x:array<int,4>{alpha,beta,minus3[p][r],minus3[q][s]})t.install(x,0);
   t.install(p,plus3[p][q]);t.install(r,plus3[r][s]);t.install(d,c);t.install(e,f);
   // The four row/column families in the two grids belong to distinct vector hosts.
   set<int> supports;
   for(auto [x,v]:vector<pair<int,int>>{{p,plus3[p][q]},{r,plus3[r][s]},{d,c},{e,f}}){
     for(int y:{dir[x],dir[v],dir[plus3[x][v]],dir[minus3[x][v]]})if(!supports.insert(y).second)t.error=6;
   }
   if(!t.error)t.close();
   ++errors[t.error];
   if(!t.error){surviving[{(int)t.points.size(),(int)t.shorts.size()}]++;good.push_back({c,f});}
  }
 }
 for(auto [e,v]:errors)cout<<"status "<<e<<" "<<v<<'\n';
 for(auto [x,n]:surviving)cout<<"surviving_size_shorts "<<x.first<<' '<<x.second<<' '<<n<<'\n';
 for(auto [c,f]:good)cout<<"defects "<<c<<' '<<f<<'\n';
}

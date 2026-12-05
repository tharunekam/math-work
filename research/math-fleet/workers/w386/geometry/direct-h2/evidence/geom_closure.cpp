#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using C=std::vector<int>;
static int slot(int l){return 2*abs(l)+(l<0);}
struct Engine{
  std::vector<C> rows,occ;C units;int nbase,vars; std::vector<char> mask;
  std::vector<signed char> value;C assigned;std::vector<int> reason;
  std::uint64_t visits=0;int queue=0, conflict=0;
  Engine(int v,int n):occ(2*v+2),nbase(n),vars(v),value(v+1),reason(v+1){rows.emplace_back();}
  void add(C row){int i=rows.size();if(i<=nbase&&(mask.empty()||mask[i])){for(int l:row)occ[slot(l)].push_back(i);if(row.size()==1)units.push_back(i);}rows.push_back(row);}
  void assign(int l,int why){int k=abs(l);value[k]=(l>0?1:-1);assigned.push_back(l);reason[k]=why;}
  int examine(int id){
    visits++;int free=0,last=0;
    for(int l:rows[id]){int a=value[abs(l)]*(l>0?1:-1);if(a>0)return 0;if(a==0){last=l;if(++free==2)return 2;}}
    if(!free){conflict=id;return -1;}assign(last,id);return 1;
  }
  void close(){while(!conflict&&queue<(int)assigned.size()){int z=assigned[queue++];for(int i:occ[slot(-z)]){if(examine(i)<0)break;}}}
  void reset(){for(int l:assigned)value[abs(l)]=0;assigned.clear();queue=0;conflict=0;visits=0;}
  std::vector<int> used()const{
    C hints;std::vector<char> need(vars+1);for(int l:rows[conflict])need[abs(l)]=1;
    for(auto it=assigned.rbegin();it!=assigned.rend();++it){
      int k=abs(*it);int id=reason[k];if(!need[k]||id==0)continue;
      hints.push_back(id);for(int l:rows[id])if(abs(l)!=k)need[abs(l)]=1;
    }
    std::reverse(hints.begin(),hints.end());hints.push_back(conflict);return hints;
  }
  bool solve(const C&c,const C&learned){
    reset();for(int l:c)assign(-l,0);
    for(int i:units)if(examine(i)<0)break;
    close();for(int i:learned){if(conflict)break;int k=examine(i);if(k==2)return false;if(k==1)close();}
    return conflict!=0;
  }
};
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;
 std::ifstream in(argv[1]),trace(argv[2]);std::ofstream out(argv[3]),cost(argv[4]);std::string line,a,b;int v,n;std::getline(in,line);std::istringstream head(line);head>>a>>b>>v>>n;
 Engine e(v,n);if(argc==6){std::ifstream keep(argv[5]);e.mask.assign(n+1,false);int id;while(keep>>id)e.mask[id]=true;}while(std::getline(in,line)){std::istringstream s(line);C c;int l;while(s>>l&&l)c.push_back(l);e.add(c);}
 std::uint64_t oldHints=0,newHints=0,oldL=0,newL=0,visits=0;int solved=0,rawLast=n;
 while(std::getline(trace,line)){
  std::istringstream s(line);int id,l;s>>id;C c,orig,learn;
  while(s>>l&&l)c.push_back(l);
  while(s>>l&&l){orig.push_back(l);if(l>n)learn.push_back(l);}
  if(id<=rawLast)return 3;while((int)e.rows.size()<id)e.rows.emplace_back();rawLast=id;
  if(!e.solve(c,learn)){std::cerr<<"missing conflict at "<<id<<"\n";return 4;}
  auto used=e.used();C small;for(int j:used)if(j>n)small.push_back(j);
  if(!e.solve(c,small)){std::cerr<<"minimized failure "<<id<<"\n";return 5;}
  oldHints+=orig.size();newHints+=used.size();oldL+=learn.size();newL+=small.size();visits+=e.visits;
  out<<id;for(int k:c)out<<' '<<k;out<<" 0";for(int k:used)out<<' '<<k;out<<" 0\n";
  cost<<id<<' '<<learn.size()<<' '<<small.size()<<' '<<orig.size()<<' '<<used.size()<<' '<<e.visits<<"\n";
  e.add(c);solved++;
 }
 std::cout<<solved<<" rows; "<<oldL<<" -> "<<newL<<" explicit learned references, "<<oldHints<<" -> "<<newHints<<" reconstructed total hints; "<<visits<<" incidence visits\n";
}

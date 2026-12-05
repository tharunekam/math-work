// Replay a supplied DPLL tree using only original red-3 and blue-17 progression clauses.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
struct Node {std::vector<int> forced;int split=0;int positive=-1;int negative=-1;};
struct Board {std::array<signed char,279> color{};};
struct Row {int size=0;std::array<int,17> lits{};};
std::vector<Row> rows;
std::array<std::vector<int>,558> occurrence;
std::uint64_t cases=0,probes=0,walks=0,forced=0,conflicts=0,rowvisits=0;
int key(int l){return 2*std::abs(l)+(l<0);}
void make_rows(){
 for(int n:{3,17})for(int d=1;(n-1)*d<278;d++)for(int a=0;a+(n-1)*d<278;a++){
  Row r;r.size=n;int id=rows.size();
  for(int j=0;j<n;j++){int l=(1+a+j*d)*(n==3?-1:1);r.lits[j]=l;occurrence[key(l)].push_back(id);}
  rows.push_back(r);
 }
 if(rows.size()!=21460)throw std::runtime_error("original row count");
}
bool assign(Board& b,int l,std::vector<int>& q){
 int k=std::abs(l),v=l>0?1:-1;
 if(k<1||k>278)throw std::runtime_error("point outside 278");
 if(b.color[k]==-v)return false;
 if(!b.color[k]){b.color[k]=v;q.push_back(l);}
 return true;
}
bool propagate(Board& b,std::vector<int>& pending){
 for(std::size_t i=0;i<pending.size();i++)for(int id:occurrence[key(-pending[i])]){
  rowvisits++;const auto& r=rows[id];int missing=0,unit=0;bool sat=false;
  for(int j=0;j<r.size;j++){int l=r.lits[j];int v=b.color[std::abs(l)]*(l>0?1:-1);if(v>0){sat=true;break;}if(!v){missing++;unit=l;if(missing>1)break;}}
  if(sat||missing>1)continue;
  if(!missing){conflicts++;return false;}if(!assign(b,unit,pending))throw std::runtime_error("unit inconsistency");
 }
 return true;
}
bool with(Board& b,int l){std::vector<int> work;work.reserve(140);return assign(b,l,work)&&propagate(b,work);}
int read_tree(std::istream& in,std::vector<Node>& tree,int depth=0){
 if(depth>139)throw std::runtime_error("tree is too deep");int n=-1,s=-1;if(!(in>>n)||n<0||n>278)throw std::runtime_error("invalid forced steps");
 int id=tree.size();tree.emplace_back();for(int i=0;i<n;i++){int l=0;in>>l;if(l==0||std::abs(l)>278)throw std::runtime_error("invalid literal");tree[id].forced.push_back(l);}
 if(!(in>>s)||s<0||s>278)throw std::runtime_error("invalid split");tree[id].split=s;
 if(s){int p=read_tree(in,tree,depth+1),m=read_tree(in,tree,depth+1);tree[id].positive=p;tree[id].negative=m;}return id;
}
bool verify(Board b,const std::vector<Node>& tree,int id){
 walks++;const auto& t=tree[id];
 for(int l:t.forced){
  int v=b.color[std::abs(l)]*(l>0?1:-1);if(v==1)continue;if(v==-1)return false;
  Board other=b;probes++;if(with(other,-l))return false;
  forced++;if(!with(b,l))return true;
 }
 if(!t.split)return false;int x=t.split;
 if(b.color[x]>0)return verify(b,tree,t.positive);if(b.color[x]<0)return verify(b,tree,t.negative);
 Board right=b;return (!with(b,x)||verify(b,tree,t.positive))&&(!with(right,-x)||verify(right,tree,t.negative));
}
int main(int argc,char**argv){
 if(argc!=2)return 2;make_rows();std::ifstream in(argv[1]);int total=0;if(!(in>>total)||total!=7256)return 3;
 for(int i=0;i<total;i++){int id=-1;in>>id;if(id!=i)return 4;std::array<bool,139> red{};int prev=-1;
  for(int j=0;j<12;j++){int p=-1;in>>p;if(p<=prev||p>138)return 5;red[p]=true;prev=p;}
  std::vector<Node> tree;read_tree(in,tree);Board b;std::vector<int> init;
  for(int k=0;k<139;k++)assign(b,(2*k+1)*(red[k]?1:-1),init);
  if(propagate(b,init)&&!verify(b,tree,0)){std::cerr<<"failed case "<<i<<'\n';return 6;}
  cases++;if(cases%500==0||cases==7256)std::cout<<"verified="<<cases<<" tree_nodes="<<walks<<" failed_literals="<<forced<<" conflicts="<<conflicts<<" visited_rows="<<rowvisits<<std::endl;
 }
 int tail;if(in>>tail)return 7;
 return 0;
}

// Independent replay of every labeled output and compact witness storage.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
static void demand(bool b){if(!b){std::cerr<<"verification failed\n";std::exit(3);}}
static void binary(std::ostream& f,unsigned x,int bytes){
 for(int i=0;i<bytes;i++)f.put(char((x>>(8*i))&255));
}
static std::vector<std::string> readrows(const std::string& file){
 std::ifstream f(file);demand(f.good());
 std::vector<std::string> x;std::string s;while(f>>s)x.push_back(s);return x;
}
int main(int argc,char**argv){
 demand(argc==7);const int n=std::stoi(argv[1]),target=std::stoi(argv[2]);const std::string prefix=argv[6];
 auto parents=readrows(argv[3]),children=readrows(argv[4]);
 int table[20][20][20]={};int ord=0;
 for(int i=0;i<=n;i++)for(int j=i+1;j<=n;j++)for(int k=j+1;k<=n;k++){
  std::array<int,3> t{i,j,k};do{table[t[0]][t[1]][t[2]]=ord;}while(std::next_permutation(t.begin(),t.end()));ord++;
 }
 auto pack=[](const std::string& s){std::string b((s.size()+7)/8,'\0');for(unsigned i=0;i<s.size();i++){
  demand(s[i]=='0'||s[i]=='1');if(s[i]=='1')b[i/8]=char((unsigned char)b[i/8]|(1u<<(i%8)));
 }return b;};std::map<std::string,unsigned> idx;std::ofstream roster(prefix+".masks",std::ios::binary);
 for(unsigned i=0;i<children.size();i++){
  auto &s=children[i];demand(int(s.size())==ord&&std::count(s.begin(),s.end(),'1')==target&&idx.emplace(s,i).second);
  for(int a=0;a<=n;a++)for(int b=a+1;b<=n;b++)for(int c=b+1;c<=n;c++)for(int d=c+1;d<=n;d++){
    demand(!(s[table[a][b][c]]=='1'&&s[table[a][b][d]]=='1'&&s[table[a][c][d]]=='1'&&s[table[b][c][d]]=='1'));
  }roster<<pack(s);
 }
 std::ifstream f(argv[5]);std::ofstream w(prefix+".witness",std::ios::binary);demand(f.good()&&w.good());unsigned row;unsigned long long visits=0;std::set<unsigned> seen;
 std::string link,child,perm;
 while(f>>row>>link>>child>>perm){
  demand(row<parents.size()&&int(perm.size())==n+1&&int(link.size())==n*(n-1)/2);
  const auto &parent=parents[row];demand(int(parent.size())==n*(n-1)*(n-2)/6);
  const auto it=idx.find(child);demand(it!=idx.end());seen.insert(it->second);
  std::array<unsigned,20> pi{};unsigned used=0;std::string map((n+2)/2,'\0');
  for(int a=0;a<=n;a++){
    const auto p=std::string("0123456789abcdef").find(perm[a]);
    demand(p<=unsigned(n)&&!(used&(1u<<p)));pi[a]=unsigned(p);used|=1u<<p;
    map[a/2]=char((unsigned char)map[a/2]|(p<<(4*(a%2))));
  }
  int old=0,pj=0;for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
   for(int c=b+1;c<n;c++)demand(parent[old++]==child[table[pi[a]][pi[b]][pi[c]]]);
   demand(link[pj++]==child[table[pi[a]][pi[b]][pi[n]]]);
  }
  binary(w,row,4);w<<pack(link);binary(w,it->second,4);w<<map;visits++;
 }
 demand(f.eof()&&seen.size()==children.size());w.close();roster.close();demand(w.good()&&roster.good());
 std::cout<<"{\"old_order\":"<<n<<",\"size\":"<<target<<",\"source_rows\":"<<parents.size()<<",\"all_checked_fourset_free_children\":"<<children.size()<<",\"exact_labelled_reconstructions\":"<<visits<<"}\n";
}

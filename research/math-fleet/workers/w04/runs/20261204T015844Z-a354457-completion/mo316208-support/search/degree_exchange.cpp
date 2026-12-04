// Exact row exchanges. A linear hash indexes potential matches; the physical
// high and low port masks, divergence, and common-pool parity certify every hit.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Mask=array<U,3>;
struct Row{Mask o{},i{};U lo=0,li=0,hash=0;int balance=0,type=0;};
struct Pair{int a,b;};
vector<Row> rows;vector<int> core;
Mask allout{},allin{};
U salt[192], unit;long long pairs_total=0,checks=0;int tested=0;
auto deadline=chrono::steady_clock::now();
int pc(U x){return __builtin_popcountll(x);}
void put(Mask&m,int v){m[v/64]|=1ULL<<(v%64);}
bool fits(const Row&a,const Row&b){if((a.lo&b.lo)||(a.li&b.li))return false;for(int k=0;k<3;k++)if((a.o[k]&b.o[k])||(a.i[k]&b.i[k]))return false;return true;}
Row combine(Row a,const Row&b){for(int k=0;k<3;k++){a.o[k]|=b.o[k];a.i[k]|=b.i[k];}a.lo|=b.lo;a.li|=b.li;a.hash+=b.hash;a.balance+=b.balance;return a;}
vector<int> bits(Mask m){vector<int> out;for(int k=0;k<3;k++)while(m[k]){int b=__builtin_ctzll(m[k]);m[k]&=m[k]-1;out.push_back(64*k+b);}return out;}
bool test(const Row&hold,const vector<int>&kept, const vector<int>&adds,ofstream&out){
 Row s=hold;
 for(int id:adds)if(id>=0){if(!fits(s,rows[id]))return false;s=combine(s,rows[id]);}
 if(s.balance!=1)return false;
 Mask o{},i{},extra{};
 for(int k=0;k<3;k++){o[k]=allout[k]&~s.o[k];i[k]=allin[k]&~s.i[k];if(i[k]&~o[k])return false;extra[k]=o[k]&~i[k];}
 if(bits(i).size()%2||bits(extra).size()!=1)return false;
 out<<"{\"score_with_digons\":100,\"rows\":[";bool first=true;
 for(int id:kept){out<<(first?"":",")<<id;first=false;}
 for(int id:adds)if(id>=0){out<<(first?"":",")<<id;first=false;}out<<"]}\n";out.flush();return true;
}
bool run(vector<int>kept,ofstream&out){
 Row hold;for(int j:kept)hold=combine(hold,rows[j]);
 vector<int>pool;
 for(int j=0;j<(int)rows.size();j++)if(rows[j].type!=1&&fits(hold,rows[j]))pool.push_back(j);
 Mask o{},i{},inonly{};for(int k=0;k<3;k++){o[k]=allout[k]&~hold.o[k];i[k]=allin[k]&~hold.i[k];inonly[k]=i[k]&~o[k];}
 vector<int> sinks=bits(o),triggers=bits(inonly);
 vector<int>pivot=pool;
 if(!triggers.empty()){int bc=pool.size()+1;for(int t:triggers){vector<int>a;for(int id:pool)if(rows[id].i[t/64]&(1ULL<<(t%64)))a.push_back(id);if(a.size()<bc){bc=a.size();pivot.swap(a);}}}
 U target=unit*(1-hold.balance);for(int t:sinks)target+=salt[t];for(int t:bits(i))target-=salt[t];
 ++tested;
 unordered_multimap<U,Pair> idx;idx.reserve((pool.size()*pool.size())/2+pool.size()+1);
 idx.emplace(0,Pair{-1,-1});
 for(int a=0;a<pool.size();a++){int j=pool[a];idx.emplace(rows[j].hash,Pair{j,-1});for(int b=0;b<a;b++){int l=pool[b];if(fits(rows[j],rows[l])){idx.emplace(rows[j].hash+rows[l].hash,Pair{j,l});pairs_total++;}}}
 auto attempt=[&](int a,int b,U h){for(int sink:sinks){auto range=idx.equal_range(target-salt[sink]-h);for(auto it=range.first;it!=range.second;++it){++checks;if(test(hold,kept,{a,b,it->second.a,it->second.b},out))return true;}}return false;};
 if(attempt(-1,-1,0))return true;
 for(int j:pivot){if(attempt(j,-1,rows[j].hash))return true;for(int l:pool)if(j!=l&&fits(rows[j],rows[l])&&attempt(j,l,rows[j].hash+rows[l].hash))return true;}
 return false;
}
bool release(int at,int n,vector<int> kept,ofstream& out){
 if(chrono::steady_clock::now()>=deadline)return false;
 if(!n){for(int j=at;j<core.size();j++)kept.push_back(core[j]);return run(kept,out);}
 for(int j=at;j<=int(core.size())-n;j++){if(rows[core[j]].type!=1&&release(j+1,n-1,kept,out))return true;kept.push_back(core[j]);}
 return false;
}
int main(int argc,char**argv){if(argc<6)return 2;ifstream f(argv[1]);ofstream out(argv[2]);deadline=chrono::steady_clock::now()+chrono::seconds(stoi(argv[3]));int maxrelease=stoi(argv[4]),n,v;
 mt19937_64 rng(51993);for(auto&x:salt)x=rng();unit=rng();
 f>>n;while(n--){f>>v;put(allout,v);}f>>n;while(n--){f>>v;put(allin,v);}int nr;f>>nr;while(nr--){Row r;int len;f>>r.type>>len;while(len--){int a,b;f>>a>>b;if(a>=0){put(r.o,a);r.hash+=salt[a];}else{r.lo|=1ULL<<-a;r.balance--;}if(b>=0){put(r.i,b);r.hash-=salt[b];}else{r.li|=1ULL<<-b;r.balance++;}}r.hash+=unit*r.balance;rows.push_back(r);}
 for(int j=5;j<argc;j++)core.push_back(stoi(argv[j]));
 for(int rel=0;rel<=maxrelease;rel++){bool found=release(0,rel,{},out);cout<<"released "<<rel<<" neighborhoods "<<tested<<" disjoint_pairs "<<pairs_total<<" hash_hits "<<checks<<" found "<<found<<endl;if(found)return 0;if(chrono::steady_clock::now()>=deadline)break;}
}

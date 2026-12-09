#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <unordered_set>
using namespace std;using M=uint64_t; const M ALL=(1ULL<<40)-1;
int neg(int a){int b=0,p=1;while(p<81){b+=(3-a%3)%3*p;a/=3;p*=3;}return b;} int add(int a,int b){int c=0,p=1;while(p<81){c+=(a%3+b%3)%3*p;a/=3;b/=3;p*=3;}return c;}int norm(int a){return min(a,neg(a));}
vector<int> pts;map<int,int> ix;vector<M> lines;M forb[40][40];map<int,int> total,ok;map<int,long long> nodes;vector<M> edg[40];unordered_set<M> fail[16];int ncap;
bool cover(M R,int k){nodes[ncap]++;if(!k)return true; if(popcount(R)<2*k)return false; if(fail[k].contains(R))return false;
// count vertices admitting two point edges; each such edge can use two.
 M two=0;for(int i=0;i<40;i++)if(R>>i&1)for(M e:edg[i])if(popcount(e)==2&&(e&R)==e)two|=e;
 if(3*k-popcount(R)>popcount(two)/2){fail[k].insert(R);return false;}
 int pivot=-1;vector<M> choices;for(M X=R;X;X&=X-1){int i=countr_zero(X);vector<M> v;for(M e:edg[i])if((e&R)==e&&popcount(R)-popcount(e)>=2*(k-1))v.push_back(e);if(pivot<0||v.size()<choices.size()){pivot=i;choices=move(v);}if(choices.empty())break;}
 sort(choices.begin(),choices.end(),[](M a,M b){return popcount(a)<popcount(b);});
 for(M e:choices)if(cover(R^e,k-1))return true;
 if(popcount(R)>2*k&&cover(R^(1ULL<<pivot),k))return true;
 fail[k].insert(R);return false;}
void test(M S){ncap=popcount(S);if(ncap<4||ncap>6)return;total[ncap]++;for(auto&x:edg)x.clear();for(auto&x:fail)x.clear();for(M l:lines){M e=l&~S;for(M x=e;x;x&=x-1)edg[countr_zero(x)].push_back(e);}for(auto&x:edg){sort(x.begin(),x.end());x.erase(unique(x.begin(),x.end()),x.end());}if(cover(ALL^S,14))ok[ncap]++;}
void rec(M S,M F,M R){test(S);if(popcount(S)==6)return;while(R){M x=R&-R;R^=x;int i=countr_zero(x);if(F&x)continue;M f=F;for(M X=S;X;X&=X-1)f|=forb[i][countr_zero(X)];rec(S|x,f,R&~f);}}
int main(){for(int i=1;i<81;i++)if(norm(i)==i){ix[i]=pts.size();pts.push_back(i);}set<M> L;for(int i=0;i<40;i++)for(int j=i+1;j<40;j++){M a=(1ULL<<i)|(1ULL<<j)|(1ULL<<ix.at(norm(add(pts[i],pts[j]))))|(1ULL<<ix.at(norm(add(pts[i],neg(pts[j])))));L.insert(a);forb[i][j]=forb[j][i]=a^((1ULL<<i)|(1ULL<<j));}lines.assign(L.begin(),L.end());M S=0,F=0;for(int i:{1,3,9,27})S|=1ULL<<ix.at(i);for(int i=0;i<40;i++)if(S>>i&1)for(int j=i+1;j<40;j++)if(S>>j&1)F|=forb[i][j];rec(S,F,ALL&~(S|F));for(auto [n,v]:total)cout<<n<<" caps "<<v<<" 14packs "<<ok[n]<<" nodes "<<nodes[n]<<endl;}

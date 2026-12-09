#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <unordered_set>
using namespace std;using M=uint64_t;const M ALL=(1ULL<<40)-1;
int neg(int a){int b=0,p=1;while(p<81){b+=(3-a%3)%3*p;a/=3;p*=3;}return b;}int add(int a,int b){int c=0,p=1;while(p<81){c+=(a%3+b%3)%3*p;a/=3;b/=3;p*=3;}return c;}int norm(int a){return min(a,neg(a));}
vector<int> pts;map<int,int> ix;vector<M> lines;M forb[40][40],R;vector<M> edg[40],inside;unordered_set<M> fail[16];long long nodes=0;int nc=0,ok3=0,ok4=0;long long triples=0,quads=0;
bool cover(M X,int k){nodes++;if(!k)return true;if(popcount(X)<2*k)return false;if(fail[k].contains(X))return false;M two=0;for(M T=X;T;T&=T-1)for(M e:edg[countr_zero(T)])if(popcount(e)==2&&(e&X)==e)two|=e;if(3*k-popcount(X)>popcount(two)/2){fail[k].insert(X);return false;}int pivot=-1;vector<M> choices;for(M T=X;T;T&=T-1){int i=countr_zero(T);vector<M> v;for(M e:edg[i])if((e&X)==e&&popcount(X)-popcount(e)>=2*(k-1))v.push_back(e);if(pivot<0||v.size()<choices.size()){pivot=i;choices=move(v);}if(choices.empty())break;}sort(choices.begin(),choices.end(),[](M a,M b){return popcount(a)<popcount(b);});for(M e:choices)if(cover(X^e,k-1))return true;if(popcount(X)>2*k&&cover(X^(1ULL<<pivot),k))return true;fail[k].insert(X);return false;}
bool select(int j,M X,int left,int total){if(!left){if(total==3)triples++;else quads++;return cover(X,14-total);}for(int i=j;i<(int)inside.size();i++)if((inside[i]&X)==inside[i]&&select(i+1,X^inside[i],left-1,total))return true;return false;}
void test(M S){nc++;inside.clear();for(auto&v:edg)v.clear();for(auto&v:fail)v.clear();for(M l:lines){M e=l&~S;if((l&R)==l)inside.push_back(e);else for(M T=e;T;T&=T-1)edg[countr_zero(T)].push_back(e);}if(select(0,ALL^S,3,3))ok3++;if(select(0,ALL^S,4,4))ok4++;}
void rec(M S,M F,M X){if(popcount(S)==7){test(S);return;}while(X){M q=X&-X;X^=q;int i=countr_zero(q);if(q&F)continue;M f=F;for(M T=S;T;T&=T-1)f|=forb[i][countr_zero(T)];rec(S|q,f,X&~f);}}
int main(){for(int i=1;i<81;i++)if(norm(i)==i){ix[i]=pts.size();if(i<27)R|=1ULL<<pts.size();pts.push_back(i);}set<M> L;for(int i=0;i<40;i++)for(int j=i+1;j<40;j++){M p=(1ULL<<i)|(1ULL<<j)|(1ULL<<ix.at(norm(add(pts[i],pts[j]))))|(1ULL<<ix.at(norm(add(pts[i],neg(pts[j])))));L.insert(p);forb[i][j]=forb[j][i]=p^((1ULL<<i)|(1ULL<<j));}lines.assign(L.begin(),L.end());M S=0,F=R;for(int i:{1,3,9,13,27})S|=1ULL<<ix.at(i);for(int i=0;i<40;i++)if(S>>i&1)for(int j=i+1;j<40;j++)if(S>>j&1)F|=forb[i][j];rec(S,F,ALL&~(S|F));cout<<"caps "<<nc<<" exactly3 success "<<ok3<<" exactly4 success "<<ok4<<" triples "<<triples<<" quads "<<quads<<" nodes "<<nodes<<endl;}

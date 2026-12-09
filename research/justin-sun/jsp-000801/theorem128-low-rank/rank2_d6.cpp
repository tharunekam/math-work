#include <algorithm>
#include <array>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using I=long long;using R=array<int,6>;using W=array<int,15>;using B=bitset<182>;
vector<R> tern,shortrows,firstrows;
I dot(R v,array<I,6>b){I t=0;for(int i=0;i<6;i++)t+=v[i]*b[i];return t;}
void inventory(){for(int n=0;n<117649;n++){int t=n,g=0,s=0,m=0;R r{};for(int i=0;i<6;i++){r[i]=t%7-3;t/=7;g=gcd(g,abs(r[i]));s+=r[i];m=max(m,abs(r[i]));}if(m<=1)tern.push_back(r);if(g==1&&s%2==0&&m>=2){shortrows.push_back(r);if(r[0]>=0&&is_sorted(r.begin(),r.end()))firstrows.push_back(r);}}sort(firstrows.begin(),firstrows.end());}
R canon(R r,R s){for(int a=0;a<6;){int b=a+1;while(b<6&&r[b]==r[a])b++;if(r[a]==0)for(int i=a;i<b;i++)s[i]=abs(s[i]);sort(s.begin()+a,s.begin()+b);a=b;}return s;}
W wedge(R r,R s){W w{};int g=0,k=0;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){w[k]=r[i]*s[j]-r[j]*s[i];g=gcd(g,abs(w[k++]));}if(g){int sg=1;for(int x:w)if(x){sg=x>0?1:-1;break;}for(int &x:w)x=x/g*sg;}return w;}
array<I,6> basis(R r,R s){int a=-1,b=-1,det=0;for(int i=0;i<6&&a<0;i++)for(int j=i+1;j<6;j++)if((det=r[i]*s[j]-r[j]*s[i])){a=i;b=j;break;}array<I,6> v{};I t=1;for(int i=0;i<6;i++)if(i!=a&&i!=b){v[i]=det*t;v[a]+=(r[b]*s[i]-s[b]*r[i])*t;v[b]+=(s[a]*r[i]-r[a]*s[i])*t;t*=167;}if(dot(r,v)||dot(s,v))abort();return v;}
struct G{vector<I> V;vector<B>A;};
bool graph(R r,R s,G &g){auto b=basis(r,s);unordered_map<I,unsigned> span;span.reserve(2048);vector<I> vals;for(auto v:tern){I x=dot(v,b);int supp=0;unsigned zeros=0;for(int i=0;i<6;i++){if(v[i])supp++;else zeros|=1U<<i;}if(supp&&!x)return false;if(zeros)span[x]|=zeros;if(supp%2&&x>0)vals.push_back(x);}sort(vals.begin(),vals.end());vals.erase(unique(vals.begin(),vals.end()),vals.end());for(I x:b){auto it=lower_bound(vals.begin(),vals.end(),abs(x));if(it==vals.end()||*it!=abs(x))abort();vals.erase(it);}g.V=move(vals);int n=g.V.size();g.A.assign(n,{});auto mask=[&](I x){auto it=span.find(x);return it==span.end()?0U:it->second;};vector<unsigned> masks;for(I x:g.V)masks.push_back(mask(x));for(int i=0;i<n;i++)for(int j=0;j<i;j++){unsigned u=masks[i]|masks[j];if(u!=63)u|=mask(g.V[i]+g.V[j]);if(u!=63)u|=mask(g.V[i]-g.V[j]);if(u==63){g.A[i].set(j);g.A[j].set(i);}}return true;}
int greedy(const G&g){int n=g.V.size();vector<int> v(n);iota(v.begin(),v.end(),0);sort(v.begin(),v.end(),[&](int i,int j){auto a=g.A[i].count(),b=g.A[j].count();return a!=b?a>b:i<j;});vector<B> cs;for(int i:v){int k=0;while(k<(int)cs.size()&&(g.A[i]&cs[k]).any())k++;if(k==(int)cs.size())cs.push_back({});cs[k].set(i);}return cs.size();}
long long nodes;vector<int>witness;
bool dfs(const G&g,B P,int d,int target){nodes++;if(d==target)return true;vector<int>order,bounds;B U=P;int c=0;while(U.any()){c++;B Q=U;while(Q.any()){int v=Q._Find_first();U.reset(v);Q.reset(v);Q&=~g.A[v];order.push_back(v);bounds.push_back(c);}}for(int i=(int)order.size()-1;i>=0;i--){if(d+bounds[i]<target)return false;int v=order[i];witness.push_back(v);if(dfs(g,P&g.A[v],d+1,target))return true;witness.pop_back();P.reset(v);}return false;}
int main(int argc,char**argv){inventory();cerr<<"firstrows "<<firstrows.size()<<" shortrows "<<shortrows.size()<<" tern "<<tern.size()<<'\n';int target=argc>1?atoi(argv[1]):32;ofstream out(argc>2?argv[2]:"rank2_cases.tsv");set<W>seen;long long pairs=0,unique=0,deg=0,gr=0,ex=0,sur=0,tn=0;for(auto r:firstrows){for(auto s:shortrows){if(canon(r,s)!=s)continue;R neg=s;for(int &x:neg)x=-x;if(canon(r,neg)<s)continue;auto w=wedge(r,s);if(!any_of(w.begin(),w.end(),[](int x){return x;}))continue;pairs++;if(!seen.insert(w).second)continue;unique++;G g;if(!graph(r,s,g)){deg++;continue;}int k=greedy(g);if(k<target){gr++;continue;}B P;for(int i=0;i<(int)g.V.size();i++)P.set(i);nodes=0;witness.clear();bool hit=dfs(g,P,0,target);tn+=nodes;if(hit){sur++;for(int x:r)out<<x<<' ';for(int x:s)out<<x<<' ';out<<k<<' '<<nodes<<' ';for(int x:witness)out<<g.V[x]<<' ';out<<'\n';}else ex++;}cerr<<"row ";for(int x:r)cerr<<x;cerr<<" pairs "<<pairs<<" unique "<<unique<<" degenerate "<<deg<<" greedy_excluded "<<gr<<" exact_excluded "<<ex<<" surviving "<<sur<<" nodes "<<tn<<'\n';}cout<<"pairs="<<pairs<<" unique="<<unique<<" degenerate="<<deg<<" greedy_excluded="<<gr<<" exact_excluded="<<ex<<" surviving="<<sur<<" nodes="<<tn<<'\n';}

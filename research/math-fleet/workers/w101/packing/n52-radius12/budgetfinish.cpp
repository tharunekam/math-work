#define main original_main
#include "radius11-ac-budget.cpp"
#undef main
#include <bitset>
#include <immintrin.h>
using Bits=bitset<S+1>;
constexpr int LIM=35;
struct Line{U mask;vector<Bits> req;vector<vector<int>> small;};vector<Line> lines;
vector<U> combos[LIM+1];
void gen(int i,int sum,int cnt,U m){if(sum>LIM)return;if(m)for(int s=sum;s<=min(sum+cnt,LIM);s++)combos[s].push_back(m);for(int j=i;j<L;j++)if(sum+label(j)<=LIM)gen(j+1,sum+label(j),cnt+1,m|bit(j));}
void buildLines(){for(int axis=0;axis<2;axis++)for(int t=0;t<S;t++){int v[S];U m=0;for(int s=0;s<S;s++){v[s]=axis?V[s][t]:V[t][s];if(v[s]<K)m|=bit(v[s]);}if(t){bool same=true;for(int s=0;s<S;s++)if(v[s]!=(axis?V[s][t-1]:V[t-1][s]))same=false;if(same)continue;}Line l{m,{},{}};int count=1<<pop(m);l.req.resize(count);l.small.resize(count);for(int k=0;k<count;k++){U R=_pdep_u64(k,m);int run=0,total=0;for(int s=0;s<=S;s++){if(s<S&&(v[s]>=K||(R&bit(v[s])))){run++;total++;}else if(run){l.req[k].set(run);if(run<=LIM)l.small[k].push_back(run);run=0;}}l.req[k].set(total);sort(l.small[k].begin(),l.small[k].end());}lines.push_back(move(l));}}
Bits reach(U R){Bits b;b.set(0);for(U u=avail(R);u;u&=u-1){int n=label(low(u));b|=(b<<n)|(b<<(n+1));}return b;}
bool lineOK(U R){Bits b=~reach(R);for(auto&l:lines)if((l.req[_pext_u64(R,l.mask)]&b).any())return false;return true;}
bool disjoint(const vector<int>& v,int i,U a){if(i==(int)v.size())return true;for(U c:combos[v[i]])if((c&a)==c&&disjoint(v,i+1,a^c))return true;return false;}
bool smallOK(U R){U a=avail(R);for(auto&l:lines){auto&v=l.small[_pext_u64(R,l.mask)];if(v.size()>1&&!disjoint(v,0,a))return false;}return true;}
bool directMatch(const vector<int>&v,int i,U a){if(i==(int)v.size())return true;for(U m=a;m;m=(m-1)&a){int s=0;for(U x=m;x;x&=x-1)s+=label(low(x));if(s<=v[i]&&v[i]<=s+pop(m)&&directMatch(v,i+1,a^m))return true;}return false;}
bool balanced(U R){U allowed=R|(((1ULL<<G)-1)<<K),todo=bit(K),seen=todo;while(todo){int i=low(todo);todo&=todo-1;U n=E[i]&allowed&~seen;seen|=n;todo|=n;if(seen&bit(K+1))return true;}return false;}
U nohit=0,unbal=0,lineno=0,smallno=0,pass=0,unresolved=0,rank0=0;
void visit(U R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R)){nohit++;return;}if(!balanced(R)){unbal++;return;}if(!lineOK(R)){lineno++;return;}if(!smallOK(R)){smallno++;return;}pass++; acLimit=acnodes+1000; dfsLimit=nodes+1000; try {Active a[99];int n=active(R,a);if(n<0)return;corner++;if(!rootdfs(a,n,true))return;rootpass++;auto b=board(R);ans.clear();if(dfs(b,avail(R))){success++;cout<<"FOUND mask="<<R<<'\n';for(auto p:ans)cout<<"tile "<<label(p.i)<<' '<<p.x<<' '<<p.y<<' '<<p.w<<' '<<p.h<<'\n';cout.flush();}} catch(BudgetExceeded&) {unresolved++;cout<<"UNRESOLVED "<<rank0+all-1<<" "<<R<<"\n";}}
void scan(int i,int k,U R,U lo,U hi){assert(lo<hi&&hi<=choose(K-i,k));if(!k){visit(R);return;}U start=0;for(int j=i;j<=K-k;j++){U end=start+choose(K-j-1,k-1);if(lo<end&&start<hi)scan(j+1,k-1,R|bit(j),max(lo,start)-start,min(hi,end)-start);start=end;if(start>=hi)break;}}
int main(int argc,char**argv){init();buildLines();gen(0,0,0,0);if(argc==2){mt19937 rng(7238);int yes=0,no=0;for(int t=0;t<2000;t++){U a=0;while(pop(a)<8)a|=bit(rng()%L);vector<int>v;for(int j=0;j<2+(t%2);j++)v.push_back(1+rng()%LIM);sort(v.begin(),v.end());bool x=disjoint(v,0,a);assert(x==directMatch(v,0,a));(x?yes:no)++;}cout<<"controls="<<yes+no<<" positive="<<yes<<" negative="<<no<<" mismatch=0\n";return 0;}assert(argc==6);int i=stoi(argv[1]),j=stoi(argv[2]),k=stoi(argv[3]);U lo=stoull(argv[4]),hi=stoull(argv[5]);rank0=lo;scan(k+1,9,bit(i)|bit(j)|bit(k),lo,hi);assert(all==hi-lo&&all==nohit+unbal+lineno+smallno+pass);cout<<i<<","<<j<<","<<k<<" ["<<lo<<","<<hi<<") all="<<all<<" nohit="<<nohit<<" checkerboard="<<unbal<<" lineFail="<<lineno<<" smallFail="<<smallno<<" remaining="<<pass<<" corner="<<corner<<" rootpass="<<rootpass<<" nodes="<<nodes<<" unresolved="<<unresolved<<" success="<<success<<endl;}

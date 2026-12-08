#include <cstdint>
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187,U=729;using B=bitset<N>;using M=array<int,3>;
uint16_t ad[N][N];int ng[N],pr[N],A[6]={1,3,9,27,81,243};
int plus3(int a,int b){int r=0;for(int j=1;j<N;j*=3,a/=3,b/=3)r+=j*((a%3+b%3)%3);return r;}
vector<pair<int,int>> E;vector<M> ms;vector<vector<int>> D;int pair_id[6][6];
B span(int a,int b,int c){B r;for(int x:{0,a,ng[a]})for(int y:{0,b,ng[b]})for(int z:{0,c,ng[c]}){int p=pr[ad[ad[x][y]][z]];if(p)r[p]=1;}return r;}
bool has(const vector<int>& v,int x){return find(v.begin(),v.end(),x)!=v.end();}
struct Count{long long assignments=0,ext_rel=0,int_rel=0,ext_cap=0,int_cap=0,ext_sec=0,int_sec=0,ext_host=0,int_host=0,gram6=0,gram7bad=0,gram_other=0,anchor_pairs=0,anchor_rows=0;};
Count run(vector<int> G,bool one,int missing=-1){
 vector<vector<int>> owners(15);for(int i=0;i<(int)G.size();i++)for(int e:ms[G[i]])owners[e].push_back(i);
 vector<array<int,3>> tree,edges;for(int e=0;e<15;e++)if(owners[e].size()==2)edges.push_back({owners[e][0],owners[e][1],e});
 // independent DFS spanning tree, reverse edge order
 vector<bool> seen(G.size());seen[0]=true;auto dfs=[&](auto&& self,int a)->void{for(auto it=edges.rbegin();it!=edges.rend();++it){auto [x,y,e]=*it;int b=x==a?y:y==a?x:-1;if(b<0||seen[b])continue;seen[b]=true;tree.push_back({a,b,e});self(self,b);}};dfs(dfs,0);assert(tree.size()+1==G.size());
 Count C;int total=1<<(2*tree.size());
 for(int m=0;m<total;m++){
  vector<int> R(G.size());for(int i=0;i<(int)tree.size();i++){auto [a,b,e]=tree[i];R[b]=ad[R[a]][D[e][(m>>(2*i))&3]];}C.assignments++;
  // A difference-satisfying edge imposes no restriction on root. Otherwise a signed sum restricts root to four values.
  vector<int> roots;bool free=true;
  for(auto [a,b,e]:edges){if(has(D[e],ad[R[a]][ng[R[b]]]))continue;vector<int> q;for(int d:D[e]){int root=ad[ad[R[a]][R[b]]][ng[d]];if(free||has(roots,root))q.push_back(root);}roots=q;free=false;if(roots.empty())break;}
  if(free){roots.resize(U+1);iota(roots.begin(),roots.end(),0);} // root U represents exterior normalisation
  for(int root:roots){bool ext=root==U;if(ext)C.ext_rel++;else C.int_rel++;
   vector<int> L;B known;for(int a:A)known[a]=1;bool ok=true;for(int r:R){int l=pr[ad[root][r]];if(!l||known[l]){ok=false;break;}known[l]=1;L.push_back(l);}if(!ok)continue;
   vector<int> S(A,A+6);S.insert(S.end(),L.begin(),L.end());
   if(one){int l=13;if(known[l])continue;known[l]=1;S.push_back(l);}
   for(int i=0;i<(int)S.size()&&ok;i++)for(int j=i+1;j<(int)S.size();j++)if(known[pr[ad[S[i]][S[j]]]]||known[pr[ad[S[i]][ng[S[j]]]]]){ok=false;break;}
   if(!ok)continue;if(ext)C.ext_cap++;else C.int_cap++;
   // Each A-A and A-L secant has a known host label. No nonshort can belong to two labels.
   int own[N];fill(own,own+N,-1);
   auto sec=[&](int a,int b,int e){for(int p:{pr[ad[a][b]],pr[ad[a][ng[b]]]}){if(own[p]!=-1&&own[p]!=e)return false;own[p]=e;}return true;};
   for(int e=0;e<15&&ok;e++){auto [a,b]=E[e];int lab=one&&b<3?15:e;if(!sec(A[a],A[b],lab))ok=false;for(int i:owners[e]){if(!sec(A[a],L[i],e)||!sec(A[b],L[i],e))ok=false;}if(owners[e].size()==2&&!sec(L[owners[e][0]],L[owners[e][1]],e))ok=false;}
   if(one)for(int a=0;a<3;a++)if(!sec(A[a],13,15))ok=false;
   if(!ok)continue;if(ext)C.ext_sec++;else C.int_sec++;
   vector<B> hosts,marks;vector<int> labs;
   for(int e=0;e<15&&ok;e++)if(!owners[e].empty()){
    auto [a,b]=E[e];B h=span(A[a],A[b],L[owners[e][0]]),q;q[A[a]]=q[A[b]]=1;for(int i:owners[e])q[L[i]]=1;
    if(h.count()!=13||(h&known)!=q){ok=false;break;}for(int p=1;p<N;p++)if(h[p]&&own[p]!=-1&&own[p]!=e){ok=false;break;}
    hosts.push_back(h);marks.push_back(q);labs.push_back(e);
   }
   if(one){B h=span(A[0],A[1],A[2]),q;q[A[0]]=q[A[1]]=q[A[2]]=q[13]=1;if((h&known)!=q)ok=false;hosts.push_back(h);marks.push_back(q);labs.push_back(15);}
   if(!ok)continue;
   for(int i=0;i<(int)hosts.size()&&ok;i++)for(int j=0;j<i;j++){B x=hosts[i]&hosts[j];if(x.count()>1){ok=false;break;}marks[i]|=x;marks[j]|=x;}
   for(auto q:marks){if(q.count()>4){ok=false;break;}vector<int> pts;for(int p=1;p<N;p++)if(q[p])pts.push_back(p);for(int i=0;i<(int)pts.size();i++)for(int j=0;j<i;j++)if(q[pr[ad[pts[i]][pts[j]]]]||q[pr[ad[pts[i]][ng[pts[j]]]]])ok=false;}
   if(!ok)continue;if(ext)C.ext_host++;else C.int_host++;
   if(ext&&G.size()==7){int gram[7][7]={};for(int s:S){int v[7];for(int i=0;i<7;i++,s/=3)v[i]=s%3;for(int i=0;i<7;i++)for(int j=0;j<7;j++)gram[i][j]=(gram[i][j]+v[i]*v[j])%3;}
    int rank=0,det=1;for(int j=0;j<7;j++){int p=rank;while(p<7&&!gram[p][j])p++;if(p==7)continue;if(p!=rank){for(int k=0;k<7;k++)swap(gram[p][k],gram[rank][k]);det=3-det;}int a=gram[rank][j];det=det*a%3;for(int k=0;k<7;k++)gram[rank][k]=gram[rank][k]*a%3;for(int i=rank+1;i<7;i++){int x=gram[i][j];for(int k=0;k<7;k++)gram[i][k]=(gram[i][k]+6-x*gram[rank][k])%3;}rank++;}if(rank==6)C.gram6++;else if(rank==7&&det==2)C.gram7bad++;else C.gram_other++;
   }
   if(ext && G.size()==6 && missing>=0){
    B forced=known;for(auto q:marks)forced|=q;
    long long cap=0,secants=0,physical=0,rank6=0,rank7good=0,rank7bad=0,other=0;
    vector<int> survivors;
    for(int p=1;p<N;p++)if(pr[p]==p&&!forced[p]&&own[p]==-1){
     bool ok=true;for(int x=1;x<N;x++)if(forced[x]&&(forced[pr[ad[p][x]]]||forced[pr[ad[p][ng[x]]]])){ok=false;break;}if(!ok)continue;cap++;
     // New L must belong to the three missing pair hosts, and no other represented host.
     for(auto h:hosts)if(h[p])ok=false;if(!ok)continue;
     int own2[N];copy(own,own+N,own2);
     for(int e:ms[missing]){auto [i,j]=E[e];assert(owners[e].empty());for(int a:{A[i],A[j]})for(int q:{pr[ad[a][p]],pr[ad[a][ng[p]]]}){if(own2[q]!=-1&&own2[q]!=e)ok=false;own2[q]=e;}}
     if(!ok)continue;secants++;
     vector<B> h2=hosts,m2=marks;vector<int> labels=labs;B known2=known;known2[p]=1;
     for(int e:ms[missing]){auto [i,j]=E[e];B h=span(A[i],A[j],p),q;q[A[i]]=q[A[j]]=q[p]=1;if(h.count()!=13||(h&known2)!=q){ok=false;break;}h2.push_back(h);m2.push_back(q);labels.push_back(e);}
     if(!ok)continue;
     for(int i=0;i<(int)h2.size()&&ok;i++){for(int q=1;q<N;q++)if(h2[i][q]&&own2[q]!=-1&&own2[q]!=labels[i]){ok=false;break;}for(int j=0;j<i;j++){B q=h2[i]&h2[j];if(q.count()>1){ok=false;break;}m2[i]|=q;m2[j]|=q;}}
     if(!ok)continue;
     for(auto q:m2){if(q.count()>4){ok=false;break;}for(int x=1;x<N&&ok;x++)if(q[x])for(int y=1;y<x;y++)if(q[y]&&(q[pr[ad[x][y]]]||q[pr[ad[x][ng[y]]]])){ok=false;break;}}
     if(!ok)continue;physical++;
     int mat[7][7]={};auto pts=S;pts.push_back(p);for(int s:pts){int v[7];for(int i=0;i<7;i++,s/=3)v[i]=s%3;for(int i=0;i<7;i++)for(int j=0;j<7;j++)mat[i][j]=(mat[i][j]+v[i]*v[j])%3;}
     int r=0,det=1;for(int j=0;j<7;j++){int i=r;while(i<7&&!mat[i][j])i++;if(i==7)continue;if(i!=r){for(int k=0;k<7;k++)swap(mat[i][k],mat[r][k]);det=3-det;}int a=mat[r][j];det=det*a%3;for(int k=0;k<7;k++)mat[r][k]=mat[r][k]*a%3;for(int i=r+1;i<7;i++){int x=mat[i][j];for(int k=0;k<7;k++)mat[i][k]=(mat[i][k]+6-x*mat[r][k])%3;}r++;}
     if(r==6)rank6++;else if(r==7&&det==1)rank7good++;else if(r==7&&det==2)rank7bad++;else other++;
     if(r!=7||det==1)survivors.push_back(p);
    }
    cout<<"SINGLE "<<m<<" "<<missing<<" "<<cap<<" "<<secants<<" "<<physical<<" "<<rank6<<" "<<rank7good<<" "<<rank7bad<<" "<<other<<" survivors";for(int p:survivors)cout<<" "<<p;cout<<"\n";
   }

   if(ext){B F,shorts=known;for(int p=1;p<N;p++)if(own[p]!=-1)F[p]=1;for(auto h:hosts)F|=h;for(auto q:marks)shorts|=q;vector<int> ss;for(int p=1;p<N;p++)if(shorts[p])ss.push_back(p);int good=0;for(int p=1;p<N;p++)if(pr[p]==p&&!F[p]&&!shorts[p]){bool b=true;for(int x:ss)if(F[pr[ad[p][x]]]||F[pr[ad[p][ng[x]]]]){b=false;break;}good+=b;}C.anchor_pairs+=good;C.anchor_rows+=(good>0);}

  }
 }
 return C;
}
int main(){for(int i=0;i<N;i++)for(int j=0;j<N;j++){ad[i][j]=plus3(i,j);if(!ad[i][j])ng[i]=j;}for(int i=0;i<N;i++)pr[i]=min(i,ng[i]);
 for(int a=0;a<6;a++)for(int b=a+1;b<6;b++){pair_id[a][b]=pair_id[b][a]=E.size();E.emplace_back(a,b);vector<int>d;for(int x:{A[a],ng[A[a]]})for(int y:{A[b],ng[A[b]]})d.push_back(ad[x][y]);D.push_back(d);}
 // matchings independently enumerated as triples of disjoint edges, lexicographic order.
 for(int i=0;i<15;i++)for(int j=i+1;j<15;j++)for(int k=j+1;k<15;k++){set<int>s;for(int e:{i,j,k}){s.insert(E[e].first);s.insert(E[e].second);}if(s.size()==6)ms.push_back({i,j,k});}assert(ms.size()==15);
 // Enumerate all 7-subsets; canonicalize under all vertex permutations.
 vector<vector<int>> perms;array<int,6> p={0,1,2,3,4,5};do{vector<int> a;for(auto m:ms){M t;for(int i=0;i<3;i++){auto [x,y]=E[m[i]];t[i]=pair_id[p[x]][p[y]];}sort(t.begin(),t.end());a.push_back(find(ms.begin(),ms.end(),t)-ms.begin());}perms.push_back(a);}while(next_permutation(p.begin(),p.end()));
 set<int> seen;int feasible=0,orbits=0;long long rejected=0;
 auto print=[&](Count c){cout<<c.assignments<<' '<<c.ext_rel<<' '<<c.int_rel<<' '<<c.ext_cap<<' '<<c.int_cap<<' '<<c.ext_sec<<' '<<c.int_sec<<' '<<c.ext_host<<' '<<c.int_host<<' '<<c.gram6<<' '<<c.gram7bad<<' '<<c.gram_other<<' '<<c.anchor_pairs<<' '<<c.anchor_rows;};
 for(int mask=0;mask<(1<<15);mask++)if(__builtin_popcount((unsigned)mask)==7){vector<int>S;int counts[15]={};bool ok=true;for(int i=0;i<15;i++)if(mask>>i&1){S.push_back(i);for(int e:ms[i])if(++counts[e]>2)ok=false;}if(!ok)continue;feasible++;if(seen.count(mask))continue;
 set<int> orb;for(auto a:perms){int t=0;for(int i:S)t|=1<<a[i];orb.insert(t);}seen.insert(orb.begin(),orb.end());orbits++;
 vector<vector<int>> groups;set<int> left(S.begin(),S.end());while(!left.empty()){vector<int>g={*left.begin()};left.erase(g[0]);for(int i=0;i<(int)g.size();i++)for(auto it=left.begin();it!=left.end();){bool adjacent=false;for(int e:ms[g[i]])if(find(ms[*it].begin(),ms[*it].end(),e)!=ms[*it].end())adjacent=true;if(adjacent){g.push_back(*it);it=left.erase(it);}else ++it;}groups.push_back(g);}auto g=*max_element(groups.begin(),groups.end(),[](auto a,auto b){return a.size()<b.size();});int missing=-1;if(g.size()==6)for(int i:S)if(find(g.begin(),g.end(),i)==g.end())missing=i;Count c=run(g,false,missing);cout<<"zero-triple ";for(int i:S)cout<<i<<',';cout<<" orbit "<<orb.size()<<" group "<<g.size()<<" counts ";print(c);cout<<endl;if(!c.ext_host&&!c.int_host)rejected+=orb.size();
 }
 cout<<"zero-triple summary "<<feasible<<' '<<orbits<<' '<<rejected<<endl;
 vector<int>g;for(int i=0;i<15;i++)if(all_of(ms[i].begin(),ms[i].end(),[](int e){return E[e].first<3&&E[e].second>=3;}))g.push_back(i);assert(g.size()==6);cout<<"one-triple ";print(run(g,true));cout<<endl;
}

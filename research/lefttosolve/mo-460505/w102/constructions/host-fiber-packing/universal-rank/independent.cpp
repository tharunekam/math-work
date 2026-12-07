#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <set>
#include <vector>
#include <numeric>
using namespace std;
using S=set<int>; using P=array<int,2>;
S inter(const S&a,const S&b){S c;set_intersection(a.begin(),a.end(),b.begin(),b.end(),inserter(c,c.end()));return c;}
S uni(S a,const S&b){a.insert(b.begin(),b.end());return a;}
bool has(const S&a,int b){return a.count(b);}
struct G{
 int d,N;vector<int>A,neg,pr;vector<vector<int>>plus;vector<P>pairs;map<P,S>directions,steps;map<int,P>label;
 G(int d):d(d),N(1){for(int i=0;i<d;i++){A.push_back(N);N*=3;}A.push_back(N-1);neg.resize(N);pr.resize(N);plus.assign(N,vector<int>(N));for(int x=0;x<N;x++){for(int y=0;y<N;y++){int a=x,b=y,m=1,z=0;for(int j=0;j<d;j++,m*=3,a/=3,b/=3)z+=m*((a%3+b%3)%3);plus[x][y]=z;}for(int y=0;y<N;y++)if(plus[x][y]==0)neg[x]=y;pr[x]=min(x,neg[x]);}for(int i=0;i<=d;i++)for(int j=i+1;j<=d;j++){P p={i,j};pairs.push_back(p);for(int a:{0,A[i],neg[A[i]]})for(int b:{0,A[j],neg[A[j]]}){directions[p].insert(plus[a][b]);if(a&&b){steps[p].insert(plus[a][b]);assert(!label.count(plus[a][b]));label[plus[a][b]]=p;}}}}
 S span(vector<int> v){S z={0};for(int a:v){S w;for(int x:z)for(int y:{0,a,neg[a]})w.insert(plus[x][y]);z=w;}S w;for(int x:z)if(x)w.insert(pr[x]);return w;}
 S ends(int a,int b){return {pr[plus[a][b]],pr[plus[a][neg[b]]]};}
 S cell(int r,P p){S z;for(int x:directions[p])z.insert(plus[r][x]);return z;}
 S ap(){S z;for(int a:A)z.insert(pr[a]);return z;}
 map<int,int> census(){S f;for(P p:pairs)f=uni(f,span({A[p[0]],A[p[1]]}));map<int,int> c;for(int x=1;x<N;x++)if(pr[x]==x&&!has(f,x)){int k=0;for(int i=0;i<=d;i++)for(int j=i+1;j<=d;j++)for(int h=j+1;h<=d;h++)k+=has(span({A[i],A[j],A[h]}),x);c[x]=k;}return c;}
};
bool dis(P a,P b){return a[0]!=b[0]&&a[0]!=b[1]&&a[1]!=b[0]&&a[1]!=b[1];}
int main(){
 G f(4);auto c=f.census();assert(c.size()==15);for(auto [x,k]:c)assert(k==2);cout<<"FRAME 15 2\n";
 // Independent vertex enumeration (not a signed-step DFS). Count paths with
 // three distinct labels and no repeated vertices. Then compare with sign counts.
 int paths=0,sh=0,se=0;S affineA;for(int x:f.A){affineA.insert(x);affineA.insert(f.neg[x]);}
 for(int u=1;u<f.N;u++)if(f.label.count(u))for(int v=1;v<f.N;v++)if(v!=u){int dv=f.plus[v][f.neg[u]];if(!f.label.count(dv))continue;P p=f.label[u],q=f.label[dv];if(!dis(p,q))continue;for(int w=1;w<f.N;w++)if(w!=u&&w!=v){int dw=f.plus[w][f.neg[v]];if(!f.label.count(dw))continue;P r=f.label[dw];if(r==p||!dis(q,r))continue;paths++;S H=f.cell(v,r);if(has(H,0))sh++;else{assert(!inter(H,affineA).empty());se++;}}}assert(paths==3720&&sh==840&&se==2880);cout<<"PATH3 distinct "<<paths<<" short "<<sh<<" secant "<<se<<"\n";
 G g(5);auto C=g.census();array<int,3>ct={};vector<int>B;for(auto [x,k]:C){assert(k<=2);ct[k]++;if(!k)B.push_back(x);}assert((ct==array<int,3>{15,60,10}));cout<<"CIRCUIT 15 60 10\n";
 // Enumerate all planes containing a pair, using all normalized directions.
 int third=0,foreign=0;for(P p:g.pairs){set<S>H;for(int x=1;x<g.N;x++)if(g.pr[x]==x){S h=g.span({g.A[p[0]],g.A[p[1]],x});if(h.size()==13)H.insert(h);}assert(H.size()==13);for(auto h:H){if(inter(h,g.ap()).size()>2){third++;continue;}bool ok=false;for(P q:g.pairs)if(dis(p,q)&&!inter(h,g.ends(g.A[q[0]],g.A[q[1]])).empty())ok=true;assert(ok);foreign++;}}assert(third==60&&foreign==135);cout<<"PAIRPLANES "<<third<<" "<<foreign<<"\n";
 // Represent balanced candidates by coefficient equality partitions of six
 // labels. This is independent of the primary secant-intersection graph.
 vector<S>match;for(int x:B){S m;int a[6]={};for(int i=0;i<5;i++)a[i]=x/(g.A[i])%3;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(a[i]==a[j])m.insert(i*6+j);assert(m.size()==3);match.push_back(m);}int pairs=0;array<int,16>ro{};int p3=0,p4=0,plane3=0,plane4=0;
 for(int mask=1;mask<(1<<15);mask++){S labels,marks;bool ok=true;for(int i=0;i<15;i++)if(mask>>i&1){if(!inter(labels,match[i]).empty()){ok=false;break;}labels=uni(labels,match[i]);marks.insert(B[i]);}if(!ok)continue;for(int x:marks)for(int y:marks)if(x<y&&!inter(g.ends(x,y),marks).empty())ok=false;if(!ok)continue;int k=marks.size();ro[k]++;vector<int>v(marks.begin(),marks.end());if(k==3){for(int a:g.A){auto w=v;w.push_back(a);p3++;plane3+=g.span(w).size()==13;}}if(k==4){p4++;plane4+=g.span(v).size()==13;}}
 assert(ro[1]==15&&ro[2]==60&&ro[3]==60&&ro[4]==30&&ro[5]==6&&accumulate(ro.begin()+6,ro.end(),0)==0);assert(p3==360&&p4==30&&!plane3&&!plane4);cout<<"ROSTERS 15 60 60 30 6 0\nCONTAINED "<<p3<<" "<<p4<<" 0 0\n";
 int hn=0,marg=100;for(int y=0;y<=7;y++)for(int t=0;t<=17;t++){int w=7+2*y+3*t;if(w%3||w/3<11)continue;int n=24-y-t,lo=72-6*(n/2);assert(lo>w/3+13&&lo>w/3+15);hn++;marg=min(marg,lo-w/3-13);}assert(hn==36&&marg==5);cout<<"TWO_TRIPLE_HYPERPLANES "<<hn<<" "<<marg<<"\nONE_GROUP_ANCHOR_OUTSIDE 0\n";
 // Determine the exact max triangle-free subgraph edge count for k<=7
 // with degrees <=3; for k<=6 exhaustive, for k=7 the degree bound 10
 // attained by deleting one vertex from a cube? cube minus vertex has 9;
 // use only upper bound (no attainment needed).
 array<int,8> mh={};for(int k=0;k<=7;k++)mh[k]=3*k-min(k*k/4,3*k/2);int np=0;for(int a=0;a<=7;a++)for(int b=a;b<=7;b++)for(int c=b;c<=7;c++)for(int d=c;d<=7;d++)if(a+b+c+d==7&&mh[a]+mh[b]+mh[c]+mh[d]<=15){cout<<"PROFILE "<<a<<" "<<b<<" "<<c<<" "<<d<<"\n";np++;}assert(np==5);
 // Independent K2,3 replay: enumerate center t and every leaf in F3^5,
 // using direct line-cell differences. Then check all nine affine cells.
 vector<P>P0={{0,1},{2,3},{4,5}},P1={{3,4},{0,5},{1,2}},P2={{2,5},{1,4},{0,3}};
 int nr=0,ns=0;vector<array<int,5>> rows;S signedA;for(int x:g.A){signedA.insert(x);signedA.insert(g.neg[x]);}
 for(int t=0;t<g.N;t++){vector<S>opts(3);for(int j=0;j<3;j++)for(int r=0;r<g.N;r++)if(has(g.steps[P0[j]],r)&&has(g.steps[P1[j]],g.plus[r][g.neg[t]]))opts[j].insert(r);for(int a:opts[0])for(int b:opts[1])for(int c:opts[2]){nr++;array<int,5> rr={0,t,a,b,c};S marks(rr.begin(),rr.end());if(marks.size()!=5)continue;bool ok=true;for(int x:marks)for(int y:marks)if(x<y){if(has(signedA,g.plus[x][g.neg[y]]))ok=false;for(int z:marks)if(z>y&&g.plus[g.plus[x][y]][z]==0)ok=false;}if(!ok)continue;struct H{P p;S R,W;};vector<H>hs;for(int i=0;i<3;i++){int r=rr[2+i];hs.push_back({P0[i],{0,r},g.cell(0,P0[i])});hs.push_back({P1[i],{t,r},g.cell(t,P1[i])});hs.push_back({P2[i],{r},g.cell(r,P2[i])});}for(auto h:hs){if(inter(h.W,marks)!=h.R)ok=false;for(int s:marks)for(int i=0;i<6;i++)if(!(has(h.R,s)&&(i==h.p[0]||i==h.p[1])))for(int a:{g.A[i],g.neg[g.A[i]]})if(has(h.W,g.plus[s][a]))ok=false;}for(int i=0;i<9;i++)for(int j=i+1;j<9;j++)if(hs[i].R.size()==2||hs[j].R.size()==2)if(inter(hs[i].W,hs[j].W)!=inter(hs[i].R,hs[j].R))ok=false;if(ok){ns++;rows.push_back(rr);}}}assert(nr==2&&ns==2);sort(rows.begin(),rows.end());cout<<"K23 "<<nr<<" "<<ns<<"\n";for(auto r:rows){for(int x:r)cout<<x<<" ";cout<<"\n";}assert((rows==vector<array<int,5>>{{0,140,5,45,161},{0,196,7,63,202}}));
}

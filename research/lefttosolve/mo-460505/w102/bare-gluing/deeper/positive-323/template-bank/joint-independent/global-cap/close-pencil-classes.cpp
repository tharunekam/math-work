// Once third points are known to generate a common plane through the root line, close their union.
#define NATIVE_PERIOD_NO_MAIN
#include "period-native-planes.cpp"
#include <deque>
#include <set>
#include <sstream>
struct Step {int x;vector<int> parents;vector<Period> moves;};
struct Pencil {
 int label[N],event[N],processed[N];vector<int> members[N];deque<int> pending;vector<Step> proof;int peak=0,calls=0,last=-1;
 Pencil(int d,int z){for(int x=0;x<N;x++){label[x]=x;event[x]=-1;processed[x]=0;if(x&&x!=d&&x!=z){members[x].push_back(x);pending.push_back(x);}}}
 int find(int x){while(x!=label[x]){label[x]=label[label[x]];x=label[x];}return x;}
 bool close(int d,int z,int root){
  ++stamp;logEvents.clear();hullSize=0;
  auto push=[&](int x){if(mark[x]!=stamp){mark[x]=stamp;hull[hullSize++]=x;}return hullSize>=28;};
  push(0);push(d);push(z);for(int x:members[root])if(push(x))return true;
  int start=0;
  for(;;){
   for(int j=start;j<hullSize;j++)for(int i=0;i<j;i++){int v=third(hull[i],hull[j]);if(v>=0&&push(v))return true;}
   start=hullSize;int k=0;for(int j=1;j<hullSize;j++)for(int i=0;i<j;i++){
    int a=hull[j],b=hull[i],v=sub(a,b),r=R[v];if(!multiplicity[r])repUsed[k++]=r;
    if(multiplicity[r]<4)anchors[r][multiplicity[r]]=r==v?a:b;multiplicity[r]++;
   }
   bool grew=false,end=false;
   for(int j=0;j<k;j++){int r=repUsed[j],size=multiplicity[r];if(size<3)continue;int* q=anchors[r];if(size==3&&!nonline(q[0],q[1],q[2]))continue;
    bool fresh=false;for(int i=0;i<hullSize&&!fresh;i++)fresh=mark[add(hull[i],r)]!=stamp;
    if(!fresh)continue;
    Period e{};e.r=r;e.c=min(size,4);copy(q,q+e.c,e.top);logEvents.push_back(e);grew=true;
    for(int i=0;i<start;i++){int y=hull[i];if(push(add(y,r))||push(sub(y,r))){end=true;break;}}break;
   }
   for(int j=0;j<k;j++)multiplicity[repUsed[j]]=0;if(end)return true;if(!grew)return false;
  }
 }
 bool run(int d,int z){
  while(!pending.empty()){
   int x=pending.front();pending.pop_front();if(find(x)!=x||processed[x]==(int)members[x].size())continue;
   calls++;processed[x]=(int)members[x].size();bool over=close(d,z,x);vector<int> groups{x},parents;
   for(int j=0;j<hullSize;j++){int y=hull[j];if(y==0||y==d||y==z)continue;int k=find(y);
    if(std::find(groups.begin(),groups.end(),k)==groups.end())groups.push_back(k);}
   if(groups.size()==1&&!over)continue;
   for(int k:groups)if(event[k]>=0)parents.push_back(event[k]);
   event[x]=proof.size();proof.push_back({x,parents,logEvents});
   for(int k:groups)if(k!=x){label[k]=x;members[x].insert(members[x].end(),members[k].begin(),members[k].end());}
   peak=max(peak,(int)members[x].size());
   if(over||members[x].size()>24){last=event[x];return true;}pending.push_back(x);
  }
  return false;
 }
 void output(ostream& out){set<int> used;vector<int> stack{last};while(!stack.empty()){
  int q=stack.back();stack.pop_back();if(!used.insert(q).second)continue;for(int j:proof[q].parents)stack.push_back(j);}
  out<<' '<<used.size();for(int q:used){const auto& e=proof[q];out<<' '<<e.x<<' '<<e.moves.size();
   for(const auto& v:e.moves){out<<' '<<v.r<<' '<<v.c;for(int k=0;k<v.c;k++)out<<' '<<v.top[k];}}
 }
};
int main(int argc,char** argv){
 insist(argc==6,"close-pencil-classes input mask prior-nonshort previous-period results");ifstream in(argv[1]),m(argv[2],ios::binary),ns(argv[3]),prior(argv[4]);ofstream out(argv[5]);
 int u;while(ns>>u)neverShort[u]=true;m.read((char*)blocked,sizeof(blocked));insist(m.gcount()==sizeof(blocked),"Truncated mask");
 set<pair<int,int>> skip;string line;while(getline(prior,line)){istringstream s(line);int i,j,k,c;s>>i>>j>>k>>c;if(c)skip.insert({i,j});}insist(skip.size()==4,"Wrong earlier period exclusions");
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x][y]=3*A[x/3][y/3]+(x+y)%3;
 for(int x=0;x<N;x++){O[x]=add(x,x);R[x]=min(x,int(O[x]));}
 for(int j=0;j<27;j++){int z;in>>z;}int b;in>>b;fill(initial,initial+N,-1);for(int j=0;j<b;j++){int r,t;in>>r>>t;initial[r]=t;}
 int n;in>>n;insist(n==613,"Wrong input count");for(int i=0;i<n;i++){int h,id,f,e,x;in>>h>>id>>f>>e;for(int j=0;j<13;j++)in>>x;
  copy(initial,initial+N,D);for(int j=0;j<f;j++){int r,t;in>>r>>t;D[r]=t;}
  vector<pair<int,int>> extra;for(int j=0;j<e;j++){int r,t;in>>r>>t;for(int a:arms(r,t))D[a]=t;extra.push_back({r,t});}
  if(skip.count({h,id}))continue;copy(neverShort,neverShort+N,localNoShort);for(int r=0;r<N;r++)if(D[r]>0){localNoShort[r]=true;localNoShort[R[D[r]]]=true;}
  int calls=0,peak=0;bool bad=false;for(auto [d,t]:extra){Pencil pen(d,sub(t,d));bad=pen.run(d,sub(t,d));calls+=pen.calls;peak=max(peak,pen.peak);
   if(bad){out<<h<<' '<<id<<' '<<calls<<" 1 "<<peak<<' '<<d<<' '<<t;pen.output(out);break;}}
  if(!bad)out<<h<<' '<<id<<' '<<calls<<" 0 "<<peak;out<<'\n';if(!(i%32))out.flush();
 }insist(!in.fail(),"Input truncation");return !out;
}

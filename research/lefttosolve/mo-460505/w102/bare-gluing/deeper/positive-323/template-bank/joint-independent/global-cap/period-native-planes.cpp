// Grow a compulsory plane when it shares a known noncollinear triple with a translate.
#define main directNativeMain
#include "forced-native-planes.cpp"
#undef main
struct Period {int r,c,top[4];};
unsigned char blocked[(N*N+7)/8];
bool neverShort[N],localNoShort[N];int multiplicity[N],anchors[N][4],repUsed[N];
vector<Period> logEvents;
bool nonline(int x,int y,int z){
 int t=add(x,add(y,z));
 for(auto d:{R[sub(x,y)],R[sub(x,z)],R[sub(y,z)]}){
  if((D[d]>=0&&D[d]!=t)||(!t&&localNoShort[d]))return true;
  int cell=d*N+t;if((blocked[cell/8]>>(cell%8))&1)return true;
 }return false;
}
bool periodHull(int d,int x){
 ++stamp;hullSize=0;logEvents.clear();
 auto insert=[&](int p){if(mark[p]!=stamp){mark[p]=stamp;hull[hullSize++]=p;}return hullSize>=28;};
 insert(0);insert(d);insert(x);int start=0;
 for(;;){
  for(int j=start;j<hullSize;j++)for(int i=0;i<j;i++){int z=third(hull[i],hull[j]);if(z>=0&&insert(z))return true;}
  start=hullSize;
  int k=0;for(int j=1;j<hullSize;j++)for(int i=0;i<j;i++){
   int a=hull[j],b=hull[i],v=sub(a,b),r=R[v];
   if(!multiplicity[r])repUsed[k++]=r;
   if(multiplicity[r]<4)anchors[r][multiplicity[r]]=r==v?a:b;
   multiplicity[r]++;
  }
  bool changed=false,terminal=false;
  for(int at=0;at<k;at++){
   int r=repUsed[at],c=multiplicity[r];if(c<3)continue;
   int* t=anchors[r];if(c==3&&!nonline(t[0],t[1],t[2]))continue;
   bool novel=false;for(int j=0;j<hullSize&&!novel;j++)novel=mark[add(hull[j],r)]!=stamp;
   if(!novel)continue;
   Period e{};e.r=r;e.c=min(c,4);copy(t,t+e.c,e.top);logEvents.push_back(e);changed=true;
   for(int j=0;j<start;j++){int a=hull[j];if(insert(add(a,r))||insert(sub(a,r))){terminal=true;break;}}
   break;
  }
  for(int j=0;j<k;j++)multiplicity[repUsed[j]]=0;
  if(terminal)return true;
  if(!changed)return false;
 }
}
#ifndef NATIVE_PERIOD_NO_MAIN
int main(int argc,char** argv){
 insist(argc==5,"period-native-planes input.txt mask.bin never-short.txt results.txt");
 ifstream in(argv[1]),m(argv[2],ios::binary),n(argv[3]);ofstream out(argv[4]);
 int ns;while(n>>ns)neverShort[ns]=true;m.read((char*)blocked,sizeof(blocked));insist(m.gcount()==sizeof(blocked),"Incomplete negative bitmap");
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x][y]=3*A[x/3][y/3]+(x+y)%3;
 for(int x=0;x<N;x++){O[x]=add(x,x);R[x]=min(x,int(O[x]));}
 for(int j=0;j<27;j++){int x;in>>x;}
 fill(initial,initial+N,-1);int count;in>>count;for(int j=0;j<count;j++){int r,s;in>>r>>s;initial[r]=s;}
 int cases;in>>cases;insist(cases==613,"Wrong period frontier");
 for(int c=0;c<cases;c++){
  int support,id,fc,ec;in>>support>>id>>fc>>ec;for(int j=0;j<13;j++){int x;in>>x;}
  copy(initial,initial+N,D);for(int j=0;j<fc;j++){int r,t;in>>r>>t;D[r]=t;}
  vector<pair<int,int>> extras;for(int j=0;j<ec;j++){int r,t;in>>r>>t;for(int a:arms(r,t))D[a]=t;extras.push_back({r,t});}
  copy(neverShort,neverShort+N,localNoShort);for(int r=1;r<N;r++)if(D[r]>0){localNoShort[r]=true;localNoShort[R[D[r]]]=true;}
  bool found=false;int trials=0,sd=-1,st=-1,sx=-1;
  for(auto [r,t]:extras){if(found)break;for(int x=1;x<N;x++){
   if(x==r||x==sub(t,r))continue;
   trials++;
   if(periodHull(r,x)){sd=r;st=t;sx=x;found=true;break;}
  }}
  out<<support<<' '<<id<<' '<<trials<<' '<<(int)found;
  if(found){insist(!logEvents.empty(),"Previously excluded by direct closure");out<<' '<<sd<<' '<<st<<' '<<sx<<' '<<logEvents.size();
   for(const auto& e:logEvents){out<<' '<<e.r<<' '<<e.c;for(int j=0;j<e.c;j++)out<<' '<<e.top[j];}
   for(int j=0;j<28;j++)out<<' '<<hull[j];}
  out<<'\n';if(!(c%32))out.flush();
 }
 insist(!in.fail(),"Input truncation");return !out;
}
#endif

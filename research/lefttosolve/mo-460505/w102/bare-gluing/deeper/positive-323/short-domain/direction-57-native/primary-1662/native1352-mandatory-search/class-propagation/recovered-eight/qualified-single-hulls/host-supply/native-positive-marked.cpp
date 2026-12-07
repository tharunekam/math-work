#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481;
static uint16_t plusv[N][N],axisv[N][N],negv[N];
static unsigned char status[F*N];
static uint32_t label[F*N];
static int firstInClass[F*N],nextInClass[F*N],fixedSum[N],actualSum[N],seen[N],stamp=0;
static vector<int> initial[F],byDirection[N];
static vector<int> initialOrder;
struct Step{int type,x,y,z,d,s;};
void insist(bool value,const char* msg){if(!value)throw runtime_error(msg);}
template<typename T> void readBytes(const char* path,T* dest,size_t entries){
  ifstream in(path,ios::binary);in.read(reinterpret_cast<char*>(dest),entries*sizeof(T));insist(bool(in)&&in.peek()==EOF,"bad input size");
}
void prepare(const char* flags,const char* classes,const char* known){
  readBytes(flags,status,F*N);readBytes(classes,label,F*N);
  fill(fixedSum,fixedSum+N,-1);ifstream k(known);int d,t;
  while(k>>d>>t){insist(fixedSum[d]==-1,"repeated original direction");fixedSum[d]=t;}
  insist(k.eof(),"bad signed fact");
  for(int x=0;x<N;x++)for(int y=0;y<N;y++)plusv[x][y]=(x%3+y%3)%3+3*plusv[x/3][y/3];
  for(int x=0;x<N;x++)negv[x]=plusv[x][x];
  for(int x=0;x<N;x++)for(int y=0;y<N;y++)axisv[x][y]=min(plusv[x][negv[y]],plusv[y][negv[x]]);
  vector<int> touched(F*N,-1),reset;
  for(int m=0;m<F;m++){
    int off=m*N;reset.clear();
    for(int x=N-1;x>=0;x--){
      auto c=label[off+x];insist(c<F*N,"class outside ledger");
      if(touched[c]<0)reset.push_back(c);
      nextInClass[off+x]=touched[c];touched[c]=x;
    }
    for(int x=0;x<N;x++){
      firstInClass[off+x]=touched[label[off+x]];
      if(status[off+x]==1)initial[m].push_back(x);
    }
    for(int c:reset)touched[c]=-1;
    set<int> axes;
    for(int x:initial[m])for(int y:initial[m])if(x<y)axes.insert(axisv[x][y]);
    for(int d:axes)byDirection[d].push_back(m);
    initialOrder.push_back(m);
  }
}
bool contrad(int m,vector<Step>& steps,vector<int>& pts,int& terminal){
  ++stamp;int off=N*m;steps.clear();pts=initial[m];
  for(int x:pts)seen[x]=stamp;
  insist(pts.size()<=27,"baseline already too large");
  auto insert=[&](int z){seen[z]=stamp;pts.push_back(z);if(status[off+z]==2){terminal=z;return true;}
    if(pts.size()>=28){terminal=-1;return true;}return false;};
  for(size_t j=1;j<pts.size();j++)for(size_t i=0;i<j;i++){
    int x=pts[i],y=pts[j],d=axisv[x][y],s=actualSum[d];
    if(s<0)continue;
    int z=plusv[s][negv[plusv[x][y]]];
    insist(z!=x&&z!=y&&actualSum[axisv[x][z]]==s&&actualSum[axisv[y][z]]==s,"signed orbit mismatch");
    if(seen[z]==stamp)continue;
    steps.push_back({1,x,y,z,d,s});if(insert(z))return true;
    for(int q=firstInClass[off+z];q>=0;q=nextInClass[off+q])if(seen[q]!=stamp){
      steps.push_back({0,z,q,0,0,0});if(insert(q))return true;
    }
  }
  return false;
}
int main(int argc,char** argv){
  insist(argc==8,"usage: screen flags.u8 classes.u32 known.tsv native-rows.tsv lo hi");
  prepare(argv[1],argv[2],argv[3]);ifstream rows(argv[4]);int lo=stoi(argv[5]),hi=stoi(argv[6]);string outdir=argv[7];
  int mark,id;int counts[36]{},hits[36]{};long long trials[36]{};
  std::copy(fixedSum,fixedSum+N,actualSum);
  vector<Step> steps;vector<int> pts;int terminal;
  for(int m:initialOrder)insist(!contrad(m,steps,pts,terminal),"fixed-only contradiction");
  vector<ofstream> outs(36);
  for(int s=lo;s<hi;s++)if(s!=19&&s!=7)outs[s].open(outdir+"/mark-"+to_string(s)+".tsv");
  while(rows>>mark>>id){
    array<int,13> ds,sums;for(int i=0;i<13;i++){rows>>ds[i]>>sums[i];insist(bool(rows),"truncated row");}
    if(mark<lo||mark>=hi||mark==7||mark==19)continue;
    counts[mark]++;set<int> ms;
    for(int i=0;i<13;i++){
      int q=ds[i],t=sums[i];insist(fixedSum[q]<0||fixedSum[q]==t,"fixed direction collision");
      if(fixedSum[q]<0){actualSum[q]=t;ms.insert(byDirection[q].begin(),byDirection[q].end());}
    }
    bool conflict=false;
    for(int m:ms){
      trials[mark]++;
      if(!contrad(m,steps,pts,terminal))continue;
      conflict=true;hits[mark]++;auto& o=outs[mark];
      o<<id<<' '<<m<<' '<<initial[m].size();for(int a:initial[m])o<<' '<<a;
      o<<' '<<steps.size();for(auto st:steps){o<<' '<<st.type<<' '<<st.x<<' '<<st.y;if(st.type)o<<' '<<st.z<<' '<<st.d<<' '<<st.s;}
      o<<' '<<terminal;
      if(terminal<0){o<<' '<<pts.size();for(int a:pts)o<<' '<<a;}o<<'\n';break;
    }
    if(!conflict)outs[mark]<<id<<" -1\n";
    for(int q:ds)actualSum[q]=fixedSum[q];
  }
  insist(rows.eof(),"bad row input");
  for(int s=lo;s<hi;s++)if(s!=7&&s!=19){outs[s].close();cout<<s<<' '<<counts[s]<<' '<<hits[s]<<' '<<trials[s]<<'\n';}
}

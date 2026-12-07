#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=2187;
static uint16_t plus3[N][N], neg3[N], norm3[N];
static int pw[8]={1,3,9,27,81,243,729,2187};
struct Edge { int k,h,j,a,b,cycle,vh,vj; };
struct Template {int orbit,same; vector<int> roots; vector<Edge> seq;};
struct Reduce { int pos,w;
 int operator()(int x) const {int c=x/pw[pos]%3; return c==0?x:plus3[x][c==1?neg3[w]:w];}
};
uint64_t stage[8],rank_counts[8];
bool printed; uint64_t qhits, crossing, distinct; ofstream signatures("full-rank-286-signatures.txt");
int localOK(array<int,16> x,const array<array<int,4>,10>&blocks,int nv){
 uint8_t mark[N]={};for(int i=0;i<nv;i++){if(!x[i]||mark[x[i]])return 0;mark[x[i]]=1;}
 for(int i=0;i<nv;i++)for(int j=0;j<i;j++){if(mark[norm3[plus3[x[i]][x[j]]]]||mark[norm3[plus3[x[i]][neg3[x[j]]]]])return 0;}
 
 int16_t occupied[N];fill(occupied,occupied+N,-1);
 array<array<int,16>,16> in{};for(auto&r:in)r.fill(-1);
 for(int b=0;b<10;b++){auto B=blocks[b];
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)in[B[i]][B[j]]=in[B[j]][B[i]]=b;
  int a=x[B[0]],c=x[B[1]],d=x[B[2]];
  int span[3][3]={{0,c,neg3[c]},{a,plus3[a][c],plus3[a][neg3[c]]},{neg3[a],plus3[neg3[a]][c],plus3[neg3[a]][neg3[c]]}};
  for(auto &row:span)for(int v:row)for(int z:{v,int(plus3[v][d]),int(plus3[v][neg3[d]])}){z=norm3[z];if(!z)continue;
   if(mark[z]){if(z!=x[B[0]]&&z!=x[B[1]]&&z!=x[B[2]]&&z!=x[B[3]])return 0;continue;}
   if(occupied[z]>=0&&occupied[z]!=b)return 0;
   occupied[z]=b;
  }
 }
 
 // All pairs through a maximum are covered. A different not-yet-placed block
 // through that maximum cannot share a nonshort with any other selected block.
 for(int h=0;h<5;h++)for(int j=5;j<nv;j++)if(in[h][j]<0){
  for(int q:{norm3[plus3[x[h]][x[j]]],norm3[plus3[x[h]][neg3[x[j]]]]}){int tag=10+h;if(occupied[q]>=0 && occupied[q]!=tag)return 0;occupied[q]=tag;}
 }

return 1;
}
void test(const Template& t,unsigned spin) {
 array<int,16>x{};int nv=0,last=5;
 for(int i=0;i<5;i++)x[i]=pw[i];
 for(int r:t.roots)x[r]=pw[last++];
 vector<Reduce> eq;
 auto red=[&](int p){for(auto e:eq)p=e(p);return p;};
 array<array<int,4>,10> blocks;
 for(auto e:t.seq){
  int v=e.vh && (spin&1)?neg3[x[e.h]]:x[e.h];spin>>=e.vh;
  int w=e.vj && (spin&1)?neg3[x[e.j]]:x[e.j];spin>>=e.vj;
  int a=e.cycle && (spin&1)?neg3[x[e.a]]:x[e.a];spin>>=e.cycle;
  int rhs=plus3[a][plus3[v][w]];
  if(e.cycle){int f=red(plus3[rhs][neg3[x[e.b]]]);if(f){int i=last-1;while(!(f/pw[i]%3))i--;if(f/pw[i]%3==2)f=neg3[f];eq.push_back({i,f});}}
  else x[e.b]=rhs;
  nv=max({nv,e.a+1,e.b+1});blocks[e.k]={e.h,e.j,e.a,e.b};
 }
 if(spin)abort();
 ++stage[0];
 uint8_t mark[N]={};for(int i=0;i<nv;i++){x[i]=norm3[red(x[i])];if(!x[i]||mark[x[i]])return;mark[x[i]]=1;}
 for(int i=0;i<nv;i++)for(int j=0;j<i;j++){if(mark[norm3[plus3[x[i]][x[j]]]]||mark[norm3[plus3[x[i]][neg3[x[j]]]]])return;}
 ++stage[1];
 int16_t occupied[N];fill(occupied,occupied+N,-1);
 array<array<int,16>,16> in{};for(auto&r:in)r.fill(-1);
 for(int b=0;b<10;b++){auto B=blocks[b];
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)in[B[i]][B[j]]=in[B[j]][B[i]]=b;
  int a=x[B[0]],c=x[B[1]],d=x[B[2]];
  int span[3][3]={{0,c,neg3[c]},{a,plus3[a][c],plus3[a][neg3[c]]},{neg3[a],plus3[neg3[a]][c],plus3[neg3[a]][neg3[c]]}};
  for(auto &row:span)for(int v:row)for(int z:{v,int(plus3[v][d]),int(plus3[v][neg3[d]])}){z=norm3[z];if(!z)continue;
   if(mark[z]){if(z!=x[B[0]]&&z!=x[B[1]]&&z!=x[B[2]]&&z!=x[B[3]])return;continue;}
   if(occupied[z]>=0&&occupied[z]!=b)return;
   occupied[z]=b;
  }
 }
 ++stage[2];
 // All pairs through a maximum are covered. A different not-yet-placed block
 // through that maximum cannot share a nonshort with any other selected block.
 for(int h=0;h<5;h++)for(int j=5;j<nv;j++)if(in[h][j]<0){
  for(int q:{norm3[plus3[x[h]][x[j]]],norm3[plus3[x[h]][neg3[x[j]]]]}){int tag=10+h;if(occupied[q]>=0 && occupied[q]!=tag)return;occupied[q]=tag;}
 }
 ++stage[3];
 signatures<<t.orbit<<' '<<t.same;for(int i=0;i<nv;i++)signatures<<' '<<x[i];signatures<<'\n';
 int qgood=0;
 for(int ker=1;ker<N;ker++)if(norm3[ker]==ker){
  int pivot=0;while(ker/pw[pivot]%3==0)pivot++;
  Reduce q{pivot,ker/pw[pivot]%3==1?ker:int(neg3[ker])};
  array<int,16> image=x;
  for(int i=0;i<nv;i++)image[i]=norm3[q(x[i])];
  if(localOK(image,blocks,nv)){++qgood;crossing++;if(true){cout<<"quotient "<<ker;for(int i=0;i<nv;i++)cout<<' '<<image[i];cout<<"\n";}}
 }
 if(qgood)qhits++;
 int rank=last-static_cast<int>(eq.size());rank_counts[rank]++;
 if(!printed){cout<<"positive";for(int i=0;i<nv;i++)cout<<' '<<x[i];cout<<"\n";printed=true;}
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)plus3[x][y]=(x%3+y%3)%3+3*plus3[x/3][y/3];
 for(int x=0;x<N;x++){neg3[x]=plus3[x][x];norm3[x]=min(x,int(neg3[x]));}
 ifstream stream(argv[1]);int i,s,c;
 while(stream>>i>>s>>c){Template t{i,s,{},{}};int bit=0;
  for(int j=0,r;j<c;j++){stream>>r;t.roots.push_back(r);}
  for(int j=0;j<10;j++){Edge e;stream>>e.k>>e.h>>e.j>>e.a>>e.b>>e.cycle>>e.vh>>e.vj;t.seq.push_back(e);bit+=e.vh+e.vj+e.cycle;}
  fill(stage,stage+8,0);fill(rank_counts,rank_counts+8,0);printed=false;qhits=crossing=0;
  for(unsigned mask=0;mask<(1u<<bit);mask++)test(t,mask);
  cout<<i<<' '<<s<<" counts";for(int j=0;j<4;j++)cout<<' '<<stage[j];cout<<" rank";for(int j=0;j<8;j++)cout<<' '<<rank_counts[j];cout<<" quotients "<<qhits<<" totals "<<crossing<<"\n";
 }
}

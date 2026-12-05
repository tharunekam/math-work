// Condition the 3,481 nonvector-plane incidence classes and their short-direction
// equivalences on one additional short direction. Save positive obstruction traces.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;using Vec=vector<int>;
constexpr int N=2187,F=3481,V=N*F;
template<class T>vector<T> binary(const string&p,int n){vector<T>v(n);ifstream f(p,ios::binary);f.read((char*)v.data(),n*sizeof(T));if(!f||f.peek()!=EOF)throw runtime_error(p);return v;}
int main(int argc,char**argv){if(argc!=3)throw runtime_error("usage: executable work-dir output-file");const string w=string(argv[1])+"/";
 auto K=binary<uint32_t>(w+"labels.bin",V);auto initial=binary<uint8_t>(w+"flags.bin",V);auto banned=binary<uint8_t>(w+"absolute-623267.bin",(N*N+7)/8);
 vector<int16_t>D(N);vector<uint8_t>ns(N);ifstream geom(w+"geometry.bin",ios::binary);geom.read((char*)D.data(),2*N);geom.read((char*)ns.data(),N);if(!geom)throw runtime_error("geometry");
 vector<int16_t>A(N*N),neg(N),rep(N);for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3)+y/3];
 auto add=[&](int x,int y){return int(A[N*x+y]);};for(int x=0;x<N;x++){neg[x]=add(x,x);rep[x]=min<int>(x,neg[x]);}
 auto sub=[&](int x,int y){return add(x,neg[y]);};
 for(int d=1;d<N;d++){int i=N*d;if((banned[i/8]>>(i%8))&1)ns[d]=1;if(D[d]>0)ns[rep[d]]=ns[rep[D[d]]]=1;}
 Vec P(V+N);iota(P.begin(),P.end(),0);auto root=[&](int x){while(x!=P[x]){P[x]=P[P[x]];x=P[x];}return x;};
 vector<Vec> known(F);for(int f=0;f<F;f++){if(f==2)continue;auto &X=known[f];for(int x=0;x<N;x++)if(initial[K[N*f+x]]==1)X.push_back(x);
 for(size_t i=1;i<X.size();i++)for(size_t j=0;j<i;j++){int x=X[i],y=X[j],z=neg[add(x,y)],d=rep[sub(x,y)];
 int h=root(K[N*f+z]),k=root(V+d);if(h!=k)P[max(h,k)]=min(h,k);}}
 vector<uint8_t> status(V+N);for(int c=0;c<V;c++)if(initial[c])status[root(c)]|=initial[c];
 vector<Vec> scalar(N);map<int,Vec> scalarAt;Vec given;
 for(int d=1;d<N;d++)if(d==rep[d]){int r=root(V+d);scalarAt[r].push_back(d);if(D[d]==0){status[r]|=1;given.push_back(d);}if(ns[d])status[r]|=2;}
 for(auto flag:status)if(flag==3)throw runtime_error("inconsistent input");
 Vec head(V+N,-1),next(V,-1);for(int f=0;f<F;f++){if(f==2)continue;for(int x=0;x<N;x++){int i=f*N+x,c=root(K[i]);if(!status[c]){next[i]=head[c];head[c]=i;}}}
 vector<int> marked(V+N,-1),present(V,-1),visited(F,-1),shortMark(N,-1);vector<Vec>active(F);
 ofstream out(argv[2]);int trials=0,refutations=0,maxQ=0;long long total=0;
 for(int d0=1;d0<N;d0++)if(d0==rep[d0]&&!status[root(V+d0)]){
  trials++;int q0=root(V+d0);Vec queue{q0};marked[q0]=d0;vector<array<int,5>> steps;Vec ending;map<int,vector<array<int,3>>> optionalPairs;Vec shortDirs=given;
  for(int d:given)shortMark[d]=d0;
  auto need=[&](int b,array<int,5> why){if(status[b]==2){ending.assign(why.begin(),why.end());ending.insert(ending.begin(),1);return;}
   if(status[b]||marked[b]==d0)return;marked[b]=d0;queue.push_back(b);steps.push_back(why);};
  for(size_t h=0;h<queue.size()&&ending.empty();h++){int c=queue[h];
   if(scalarAt.count(c))for(int d:scalarAt[c]){if(shortMark[d]==d0)continue;
    for(size_t i=0;i<shortDirs.size()&&ending.empty();i++)for(size_t j=0;j<i;j++){int x=shortDirs[i],y=shortDirs[j];if(rep[add(x,y)]==d||rep[sub(x,y)]==d){ending={2,x,y,d};break;}}
    if(!ending.empty())break;shortMark[d]=d0;shortDirs.push_back(d);
    for(auto [f,x,y]:optionalPairs[d]){int z=neg[add(x,y)];need(root(K[N*f+z]),{0,f,x,y,z});if(!ending.empty())break;}
   }
   for(int i=head[c];i>=0&&ending.empty();i=next[i]){int f=i/N,z=i%N,row=N*f;
    if(visited[f]!=d0){visited[f]=d0;active[f]=known[f];for(int x:active[f])present[row+x]=d0;}
    if(present[i]==d0)continue;
    for(int x:active[f]){int dx=sub(x,z),axis=rep[dx],s=D[dx],y=neg[add(x,z)];
     if(present[row+y]==d0){need(root(V+axis),{1,f,x,z,y});if(!ending.empty())break;}
     if(shortMark[axis]==d0)s=0;else if(s<0)optionalPairs[axis].push_back({f,x,z});
     if(s>=0){int v=sub(s,add(x,z));need(root(K[row+v]),{0,f,x,z,v});if(!ending.empty())break;}
    }
    active[f].push_back(z);present[i]=d0;if(ending.empty()&&active[f].size()>27){ending={3,f};ending.insert(ending.end(),active[f].begin(),active[f].end());}
   }
  }
  maxQ=max<int>(maxQ,queue.size());total+=steps.size();if(!ending.empty()){refutations++;out<<d0<<' '<<steps.size();for(auto e:steps)for(int x:e)out<<' '<<x;for(int x:ending)out<<' '<<x;out<<'\n';}
 }
 cout<<"{\"open_short_hypotheses\":"<<trials<<",\"newly_refuted\":"<<refutations<<",\"positive_class_activations\":"<<total<<",\"maximum_conditional_classes\":"<<maxQ<<"}\n";
}

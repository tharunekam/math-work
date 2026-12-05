// Saturate incidence equivalence at a mandatory point under each known signed line.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481,V=N*F;
template<class T>vector<T> read(const string& path,int n){
 vector<T>x(n);ifstream in(path,ios::binary);in.read((char*)x.data(),sizeof(T)*n);
 if(!in||in.peek()!=EOF)throw runtime_error(path);return x;
}
template<class T>void write(const string& path,const vector<T>& x){
 ofstream out(path,ios::binary);out.write((char*)x.data(),sizeof(T)*x.size());if(!out)throw runtime_error(path);
}
int main(int argc,char**argv){
 if(argc!=2)throw runtime_error("usage: close directory");
 const string p=string(argv[1])+"/";
 auto K=read<uint32_t>(p+"conditional-groups.bin",V);
 auto fl=read<uint8_t>(p+"model-projected-flags.bin",V);
 vector<int> parent(V),size(V,1);iota(parent.begin(),parent.end(),0);
 vector<uint8_t> status(V);
 auto root=[&](int q){int r=q;while(parent[r]!=r)r=parent[r];while(q!=r){int n=parent[q];parent[q]=r;q=n;}return r;};
 for(int i=0;i<V;i++){if(K[i]>=V)throw runtime_error("class index");status[K[i]]|=fl[i];if(status[K[i]]==3)throw runtime_error("inconsistent input");}
 array<int16_t,N>D;ifstream geom(p+"geometry.bin",ios::binary);geom.read((char*)D.data(),sizeof(D));if(!geom)throw runtime_error("geometry");
 vector<uint16_t>A(N*N),neg(N);for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3)+y/3];
 auto add=[&](int x,int y){return (int)A[N*x+y];};for(int d=0;d<N;d++)neg[d]=add(d,d);
 ifstream in(p+"model.tsv");int d,t,rows=0;while(in>>d>>t){if(d<=0||d>=N||t<0||t>=N)throw runtime_error("signed model");D[d]=D[neg[d]]=t;rows++;}if(rows!=13)throw runtime_error("signed model size");
 vector<int> dirs;for(int i=1;i<N;i++)if(D[i]>=0)dirs.push_back(i);
 vector<uint8_t> processed(V);
 ofstream events(p+"positive-join-merges.tsv");
 int merges=0,positive=0;
 for(int round=0;;++round){
  int fresh=0;
  for(int f=0;f<F;f++)if(f!=2)for(int x=0;x<N;x++){
   int ix=N*f+x;if(processed[ix]||status[root(K[ix])]!=1)continue;
   processed[ix]=1;fresh++;positive++;
   for(int d:dirs){
    int y=add(x,d),z=add(D[d],neg[add(x,y)]);
    if(x==y||x==z||y==z)throw runtime_error("degenerate line");
    int a=root(K[N*f+y]),b=root(K[N*f+z]);if(a==b)continue;
    events<<f<<' '<<x<<' '<<d<<' '<<y<<' '<<z<<'\n';merges++;
    if((status[a]|status[b])==3){events.flush();cout<<"{\"result\":\"incompatible\",\"merges\":"<<merges<<",\"round\":"<<round<<",\"plane\":"<<f<<",\"point\":"<<x<<",\"signed_axis\":"<<d<<"}\n";return 0;}
    if(size[a]<size[b])swap(a,b);parent[b]=a;size[a]+=size[b];status[a]|=status[b];
   }
  }
  if(fresh==0)break;
 }
 vector<uint32_t> minima(V,V),finalK(V);vector<uint8_t> flags(V);long long pos=0,ext=0;
 for(int i=0;i<V;i++){int r=root(K[i]);minima[r]=min(minima[r],(uint32_t)i);}
 for(int i=0;i<V;i++){int r=root(K[i]);finalK[i]=minima[r];if(i/N==2)continue;flags[i]=status[r];pos+=flags[i]==1;ext+=flags[i]==2;}
 write(p+"joined-groups.bin",finalK);write(p+"joined-flags.bin",flags);
 cout<<"{\"result\":\"consistent\",\"merges\":"<<merges<<",\"processed_positives\":"<<positive<<",\"positives\":"<<pos<<",\"exteriors\":"<<ext<<"}\n";
}

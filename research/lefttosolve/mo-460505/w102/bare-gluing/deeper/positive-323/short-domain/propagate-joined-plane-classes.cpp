// Fixed-point propagation of affine nonshort obstructions and signed joins on
// a certified signed model and its conditional plane-incidence partition.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;using Vec=vector<int>;constexpr int N=2187,F=3481,V=N*F;
template<class T> vector<T> read(const string& p,int n){vector<T>x(n);ifstream in(p,ios::binary);in.read((char*)x.data(),n*sizeof(T));if(!in||in.peek()!=EOF)throw runtime_error(p);return x;}
template<class T> void write(const string& p,const vector<T>&x){ofstream f(p,ios::binary);f.write((char*)x.data(),sizeof(T)*x.size());if(!f)throw runtime_error(p);}
int main(int argc,char**argv){
 if(argc!=2)throw runtime_error("usage: propagate work-directory");const string w=string(argv[1])+"/";
 auto K=read<uint32_t>(w+"conditional-groups.bin",V);auto before=read<uint8_t>(w+"model-projected-flags.bin",V);
 auto baseline=read<uint8_t>(w+"baseline-projected-flags.bin",V);
 auto old=read<uint8_t>(w+"model-forbidden-sums.bin",(N*N+7)/8);
 vector<uint8_t> status(V),after(V),exterior((V+7)/8),delta(old.size());
 for(int i=0;i<V;i++)if(before[i]){status[K[i]]|=before[i];if(status[K[i]]==3)throw runtime_error("contradictory input");}
 array<int16_t,N>D;array<uint8_t,N> orig,ns;ifstream geom(w+"geometry.bin",ios::binary);geom.read((char*)D.data(),sizeof(D));geom.read((char*)orig.data(),sizeof(orig));if(!geom)throw runtime_error("geometry header");
 vector<uint16_t>A(N*N),neg(N),rep(N);for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[N*x+y]=(x+y)%3+3*A[N*(x/3)+y/3];
 auto add=[&](int x,int y){return (int)A[N*x+y];};for(int x=0;x<N;x++){neg[x]=add(x,x);rep[x]=min<int>(x,neg[x]);}
 auto sub=[&](int x,int y){return add(x,neg[y]);};
 map<int,int> M;ifstream input(w+"model.tsv");int axis,total;while(input>>axis>>total){
 if(axis<=0||axis>=N||rep[axis]!=axis||total<0||total>=N||!M.emplace(axis,total).second)throw runtime_error("invalid signed vector plane");
 }if(!input.eof()||M.size()!=13)throw runtime_error("incomplete signed vector plane");
 Vec H{0},dirs;for(auto [d,s]:M){D[d]=D[neg[d]]=s;H.push_back(d);H.push_back(neg[d]);}
 auto bit=[&](const auto& b,int i){return (b[i/8]>>(i%8))&1;};auto set=[&](auto& b,int i){b[i/8]|=1<<(i%8);};
 for(int d=1;d<N;d++){if(D[d]>=0)dirs.push_back(d);if(D[d]>0)orig[rep[d]]=orig[rep[D[d]]]=1;}
 ns=orig;for(int d=1;d<N;d++)if(bit(old,N*d))ns[d]=1;
 long long fixed=0;ofstream receipt(w+"affine-horn-events.txt");
 for(int round=0;round<25;round++){long long start=fixed;
 for(int f=0;f<F;f++){if(f==2)continue;int row=f*N;
 auto cls=[&](int x){return K[row+x];};auto flag=[&](int x){return status[cls(x)];};
 auto reject=[&](int x,int code,int a,int b,int c){int q=cls(x);if(status[q]==1)throw runtime_error("positive coordinate refuted: plane="+to_string(f)+" point="+to_string(x)+" class="+to_string(q)+" rule="+to_string(code)+" data="+to_string(a)+","+to_string(b)+","+to_string(c));if(!status[q]){status[q]=2;fixed++;receipt<<q<<' '<<f<<' '<<x<<' '<<code<<' '<<a<<' '<<b<<' '<<c<<'\n';}};
 Vec known;for(int x=0;x<N;x++)if(flag(x)==1)known.push_back(x);
 if(known.size()>27)throw runtime_error("overfull plane");
 for(int x:known)for(int d:dirs){int y=add(x,d),z=sub(D[d],add(x,y));if(cls(y)!=cls(z))throw runtime_error("input class partition misses a fixed positive pencil");}
 for(size_t j=1;j<known.size();j++)for(size_t i=0;i<j;i++){int x=known[i],y=known[j],d=sub(x,y),t=D[d];
 if(ns[rep[d]]){int z=neg[add(x,y)];reject(z,0,x,y,z);}if(t>=0){int z=sub(t,add(x,y));if(flag(z)!=1)throw runtime_error("missing positive join");if(M.count(rep[d]))for(int h:H){int v=add(x,h);if(v!=x&&v!=y&&v!=z)reject(v,1,x,y,v);}}}
 map<int,Vec> bucket;for(int x=0;x<N;x++)if(flag(x)==0)bucket[cls(x)].push_back(x);
 for(const auto& [q,C]:bucket){if(C.size()<2||status[q])continue;if(known.size()+C.size()>27){reject(C[0],2,C.size(),known.size(),0);continue;}
 Vec X=known;X.insert(X.end(),C.begin(),C.end());auto possible=[&](int x){return flag(x)==1||cls(x)==q;};
 for(size_t i=known.size();i<X.size()&&!status[q];i++)for(size_t j=0;j<i&&!status[q];j++){int x=X[i],y=X[j],d=sub(x,y),v=neg[add(x,y)];
 if(ns[rep[d]]&&possible(v)){reject(C[0],3,x,y,v);continue;}int s=D[d];if(s<0)continue;int z=sub(s,add(x,y));if(flag(z)==2){reject(C[0],4,x,y,z);continue;}
 if(M.count(rep[d]))for(int h:H){int u=add(x,h);if(u!=x&&u!=y&&u!=z&&possible(u)){reject(C[0],5,x,y,u);break;}}
 }}
 }if(start==fixed)break;if(round==24)throw runtime_error("unsettled");}
 long long outside=0,plus=0,longs=0,shorts=0;for(int f=0;f<F;f++){if(f==2)continue;int row=N*f;Vec X,Z;
 for(int x=0;x<N;x++){int i=row+x,k=status[K[i]];after[i]=k;if(k==1)X.push_back(x);if(k!=2)continue;outside++;if(baseline[i]!=2){Z.push_back(x);plus++;set(exterior,i);}}
 for(size_t i=1;i<X.size();i++)for(size_t j=0;j<i;j++){int x=X[i],y=X[j],d=rep[sub(x,y)],sum=add(x,y);for(int z:Z){int t=add(z,sum);
 if(t&&D[rep[t]]==0)continue;array<int,3>B{d,rep[sub(x,z)],rep[sub(y,z)]};bool ok=true;for(int a:B){int k=N*a+t;if(bit(old,k)||bit(delta,k)||(!t&&orig[a])||(D[a]>=0&&D[a]!=t))ok=false;}if(!ok)continue;
 for(int a:B)set(delta,N*a+t);if(t)longs++;else shorts++;}}}
 auto combined=old;for(size_t i=0;i<delta.size();i++)combined[i]|=delta[i];
 write(w+"model-feedback-delta.bin",delta);write(w+"model-feedback-all.bin",combined);write(w+"model-feedback-exterior.bin",exterior);write(w+"model-feedback-flags.bin",after);
 cout<<"{\"excluded_incidence_classes\":"<<fixed<<",\"new_exteriors\":"<<plus<<",\"all_model_exteriors\":"<<outside<<",\"new_long_orbits\":"<<longs<<",\"new_short_directions\":"<<shorts<<",\"new_signed_cells\":"<<3*longs+shorts<<"}\n";
}

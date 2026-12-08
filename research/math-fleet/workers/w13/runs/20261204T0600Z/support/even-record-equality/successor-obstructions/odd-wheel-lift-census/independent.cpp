#include <bits/stdc++.h>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std; using boost::multiprecision::cpp_int; using U=__uint128_t; using LL=long long;
const LL W=360360,L=2*W,Q=64LL*27*25*49*121*169; const int J=24;
using V=array<int,J>; vector<int>P,A,S; vector<cpp_int>w; vector<cpp_int>fac;
bool prime(int p){if(p<2)return false;for(int k=2;k*k<=p;k++)if(p%k==0)return false;return true;}
int tau(int x){int t=0;for(int k=1;k*k<=x;k++)if(x%k==0)t+=1+(k*k!=x);return t;}
V cap(LL mod,LL e){V c{};for(int j=1;j<=J;j++){int d=gcd(mod,e-j);int b=2*tau(d);c[j-1]=-1;while(b<=j+2){c[j-1]++;b*=2;}}return c;}
U pack(const V&a){U v=0;for(int j=0;j<J;j++)v|=U(a[j])<<(4*j);return v;}
struct Row{cpp_int ans=0,norm=0,exc=0;int profiles=0;};
Row count(V c){U G=0;for(int j=0;j<J;j++)G|=U(8)<<(4*j);U C=pack(c),H=G+C;auto bad=[&](U x){return G^((H-x)&G);};
 vector<array<U,4>> small;
 for(int a=1;a<S[0];a++)for(int b=1;b<S[1];b++)for(int z=1;z<S[2];z++){
    int x[3]={a,b,z};array<U,4> s{};bool keep=false;
    for(int t=0;t<4;t++){V h{};for(int j=1;j<=J;j++)for(int k=0;k<3;k++)if((x[k]-1-(t==k+1)-j)%S[k]==0)h[j-1]++;s[t]=pack(h);if(!bad(s[t]))keep=true;}
    if(keep)small.push_back(s);
 }
 Row out;V a{};
 auto eval=[&](int ex){out.profiles++;U u=pack(a);int ok=0,k=0;cpp_int den=1;for(int v:a){k+=v;den*=fac[v];}
    for(auto&s:small){bool pass=false;if(ex<0)for(int t=1;t<4;t++)if(!bad(u+s[t])){pass=true;break;}
       if(!pass){U v=u+s[0],b=bad(v);if(!b)pass=true;else if(!(b&(b-1))){int j=0;while(!(b&(U(8)<<(4*j))))j++;if(a[j]>0&&int((v>>(4*j))&15)==c[j]+1&&(j==0||int((v>>(4*(j-1)))&15)<c[j-1]))pass=true;}}
       ok+=pass;
    }
    cpp_int z=(w[k]/den)*ok;out.ans+=z;if(ex<0)out.norm+=z;else out.exc+=z;
 };
 function<void(int)> rec=[&](int j){if(j==J){eval(-1);for(int i=0;i<J;i++)if(a[i]==c[i]){a[i]++;eval(i);a[i]--;}return;}for(a[j]=0;a[j]<=c[j];a[j]++)rec(j+1);};rec(0);return out;
}
void emit(Row r){cout<<"{\"survivors\":\""<<r.ans<<"\",\"normal\":\""<<r.norm<<"\",\"excess\":\""<<r.exc<<"\",\"profiles\":"<<r.profiles<<"}";}
int main(){for(int p=17;p<=L+1;p++)if(L%(p-1)==0&&prime(p)){P.push_back(p);(p<=J?S:A).push_back(p);}assert(P.size()==75&&S.size()==3);w={1};for(int p:A){vector<cpp_int> n(w.size()+1);for(int k=0;k<(int)w.size();k++){n[k]+=w[k]*(p-25);n[k+1]+=w[k]*(k+1);}w=n;}fac={1};for(int k=1;k<=(int)A.size();k++)fac.push_back(fac.back()*k);cpp_int T=1;for(int p:P)T*=p-1;
 map<V,int> pat;for(LL e=0;e<Q;e+=L)pat[cap(Q,e)]++;assert(pat.size()==8);int scale=Q/L/35;cpp_int weighted=0;cout<<"{\"Q\":"<<Q<<",\"L\":"<<L<<",\"lifts\":"<<Q/L<<",\"base\":";emit(count(cap(W,0)));cout<<",\"total\":\""<<T<<"\",\"rows\":[";bool first=true;
 for(auto [c,m]:pat){assert(m%scale==0);m/=scale;Row r=count(c);weighted+=m*r.ans;if(!first)cout<<",";first=false;cout<<"{\"capacities\":[";for(int i=0;i<J;i++)cout<<(i?",":"")<<c[i];cout<<"],\"multiplicity\":"<<m<<",\"survivors\":\""<<r.ans<<"\",\"normal\":\""<<r.norm<<"\",\"excess\":\""<<r.exc<<"\",\"profiles\":"<<r.profiles<<"}";}
 cout<<"],\"weighted_survivors\":\""<<weighted<<"\",\"weighted_total\":\""<<35*T<<"\"}\n";
}

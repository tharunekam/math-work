#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using U=__uint128_t;
using namespace std;
U parse(const string& s){U v=0; for(char c:s){assert(c>='0'&&c<='9');v=v*10+(c-'0');}return v;}
string dec(U v){string s;do{s.push_back('0'+v%10);v/=10;}while(v);reverse(s.begin(),s.end());return s;}
mpz_class z(U n){uint64_t words[2]={(uint64_t)n,(uint64_t)(n>>64)};mpz_class r;mpz_import(r.get_mpz_t(),2,-1,sizeof(uint64_t),0,0,words);return r;}
bool prime13(U n){assert(n>4093 && n<parse("3317044064679887385961981") && (n&1));U d=n-1;unsigned k=0;while(!(d&1)){d>>=1;k++;}mpz_class N=z(n),D=z(d),minus=N-1,x,a;for(unsigned p:{2,3,5,7,11,13,17,19,23,29,31,37,41}){a=p;mpz_powm(x.get_mpz_t(),a.get_mpz_t(),D.get_mpz_t(),N.get_mpz_t());if(x==1||x==minus)continue;bool ok=false;for(unsigned j=1;j<k;j++){x=x*x%N;if(x==minus){ok=true;break;}}if(!ok)return false;}return true;}
U cat(unsigned j){U x=1;for(unsigned k=1;k<=j;k++){assert((x*(j+k))%k==0);x=x*(j+k)/k;}assert(x%(j+1)==0);return x/(j+1);}
int main(){const U low=parse("301233253861253559031466"),high=parse("308725045410614965052574"),center=U(1)<<78;vector<U> f{0,1},c{1};while(f.back()<=high)f.push_back(f.back()+f[f.size()-2]);for(unsigned j=1;c.back()<=high;j++)c.push_back(cat(j));map<U,int> inv;U next=~U(0);for(unsigned i=2;i<f.size();i++)for(unsigned j=1;j<c.size();j++){U s=f[i]+c[j];if(s+3<=center)inv[s]++;else next=min(next,s);}assert(inv.rbegin()->first+4094==low && next+2==high);vector<U> sh;vector<int> weights;int pairs=0;for(auto [s,w]:inv){assert(s+4093<low);sh.push_back(s);weights.push_back(w);pairs+=w;}assert(sh.size()==4846&&pairs==4855);
vector<int> primes;vector<bool> composite(4094);for(int p=2;p<=4093;p++)if(!composite[p]){primes.push_back(p);for(int x=p+p;x<=4093;x+=p)composite[x]=true;}
struct Beam{U r;vector<int> ids;};struct Lift{U r;int source, residue, size;};vector<Beam> b{{0,{}}};for(int i=0;i<(int)sh.size();i++)b[0].ids.push_back(i);U mod=1;
for(int p:primes){if(p>59)break;vector<int> res;for(U s:sh)res.push_back(s%p);vector<Lift> lifts;for(int i=0;i<(int)b.size();i++){vector<int> hits(p);for(int j:b[i].ids)hits[res[j]]++;for(int k=0;k<p;k++){U r=b[i].r+U(k)*mod;int a=r%p;lifts.push_back({r,i,a,int(b[i].ids.size())-hits[a]});}}sort(lifts.begin(),lifts.end(),[](const Lift&a,const Lift&b){return a.size!=b.size?a.size<b.size:a.r<b.r;});array<int,2> counts{};vector<Beam> chosen;for(auto l:lifts){int parity=l.r&1;if(counts[parity]>=1024)continue;counts[parity]++;Beam q{l.r,{}};for(int j:b[l.source].ids)if(res[j]!=l.residue)q.ids.push_back(j);assert((int)q.ids.size()==l.size);chosen.push_back(move(q));if(counts[0]==1024&&counts[1]==1024)break;}b=move(chosen);mod*=p;int mn=100000,mx=0;for(auto&v:b){mn=min(mn,(int)v.ids.size());mx=max(mx,(int)v.ids.size());}cout<<"wheel "<<p<<" "<<b.size()<<" "<<mn<<" "<<mx<<"\n";}
assert(mod==parse("1922760350154212639070")&&b.size()==2048);map<U,vector<int>> jobs;ofstream classes("classes.tsv");sort(b.begin(),b.end(),[](auto&a,auto&b){return a.r<b.r;});for(auto &v:b){classes<<dec(v.r)<<"\t"<<v.ids.size()<<"\n";U first=low+(v.r+mod-low%mod)%mod;for(U n=first;n<=high;n+=mod)assert(jobs.emplace(n,v.ids).second);}
vector<vector<int>> residues;vector<int> late;for(int p:primes)if(p>59){late.push_back(p);vector<int> a;for(U s:sh)a.push_back(s%p);residues.push_back(move(a));}ofstream out("audit.tsv");uint64_t tested=0,dsum=0,isum=0;int mn=100000,mx=0,zero=0;vector<U> minima;map<int,int> hist;array<uint64_t,2> parityCount{},paritySum{};for(auto &[n,ids]:jobs){vector<int> nr;for(int p:late)nr.push_back(n%p);vector<int> good;int cnt=0;for(int i:ids){bool alive=true;for(size_t j=0;j<late.size();j++)if(residues[j][i]==nr[j]){alive=false;break;}if(!alive)continue;tested++;U p=n-sh[i];if(prime13(p)){good.push_back(i);cnt+=weights[i];}}out<<dec(n)<<'\t'<<good.size()<<'\t'<<cnt<<'\t';for(size_t j=0;j<good.size();j++){if(j)out<<',';out<<dec(sh[good[j]]);}out<<'\n';dsum+=good.size();isum+=cnt;hist[cnt]++;parityCount[n&1]++;paritySum[n&1]+=cnt;zero+=cnt==0;if(cnt<mn){mn=cnt;minima.clear();}if(cnt==mn)minima.push_back(n);mx=max(mx,cnt);}out.close();classes.close();cout<<"targets "<<jobs.size()<<" distinct "<<dsum<<" indexed "<<isum<<" min "<<mn<<" max "<<mx<<" zeros "<<zero<<" tests "<<tested<<"\n";for(U n:minima)cout<<"minimizer "<<dec(n)<<"\n";for(int p=0;p<2;p++)cout<<"parity "<<p<<" "<<parityCount[p]<<" "<<paritySum[p]<<"\n";for(auto [k,v]:hist)cout<<"hist "<<k<<" "<<v<<"\n";
}

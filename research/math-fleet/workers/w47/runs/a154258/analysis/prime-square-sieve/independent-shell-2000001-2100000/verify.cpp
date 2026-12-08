#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using u=unsigned long;using w=__uint128_t;
int main(int argc,char**argv){assert(argc==5);u lo=stoul(argv[1]),hi=stoul(argv[2]);assert(lo>=3&&hi<10000000&&lo<=hi);ifstream cert(argv[4]);unordered_set<u> proven{2};u n,a,k,q,e,nodes=0;mpz_class base,mod,res,g;while(cert>>n>>a>>k){assert(n>2&&a>1&&a<n&&k>0&&!proven.count(n));mod=n;base=a;mpz_powm_ui(res.get_mpz_t(),base.get_mpz_t(),n-1,mod.get_mpz_t());assert(res==1);w prod=1;u prev=1;for(u j=0;j<k;++j){assert(cert>>q>>e);assert(q>prev&&q<n&&e>0&&proven.count(q));prev=q;for(u l=0;l<e;++l){prod*=q;assert(prod<=n-1);}assert((n-1)%q==0);mpz_powm_ui(res.get_mpz_t(),base.get_mpz_t(),(n-1)/q,mod.get_mpz_t());res-=1;mpz_gcd(g.get_mpz_t(),res.get_mpz_t(),mod.get_mpz_t());assert(g==1);}assert(prod==n-1);proven.insert(n);++nodes;}assert(cert.eof());
vector<bool> composite(hi+1);for(u z=2;z*z<=hi;z++)if(!composite[z])for(u t=z*z;t<=hi;t+=z)composite[t]=true;
vector<u> f{0,1,1};u cap=(hi+1)*(hi+1);while(f.back()<=cap)f.push_back(f[f.size()-1]+f[f.size()-2]);ifstream in(argv[3]);u m,i,j,p,s,t,roots=0,targets=0,below=0,above=0,maximum=0,em=0,ea=0,ep=0;for(u r=lo;r<=hi;++r){if(composite[r])continue;assert(proven.count(r));set<u> shifts;for(u j=2;j<f.size()&&(w)f[j]*f[j]<=2*r;++j)for(u i=2;i<f.size()&&(w)f[j]*f[j]+f[i]<=2*r;++i)if((f[i]%2)||(f[j]%2))shifts.insert(f[j]*f[j]+f[i]);++roots;for(u d:shifts){assert(in>>m>>i>>j>>p>>s>>t);assert(m==r&&i>=2&&j>=2&&s>=2&&t>=2&&i<f.size()&&j<f.size()&&s<f.size()&&t<f.size());assert(f[i]%2||f[j]%2);assert((w)f[i]+(w)f[j]*f[j]==d);assert(f[s]%2||f[t]%2);assert(p>=3&&p%2&&p!=r*r&&proven.count(p));assert((w)p+f[s]+(w)f[t]*f[t]==(w)r*r+d);++targets;u dist=p>r*r?p-r*r:r*r-p;if(p<r*r)++below;else ++above;if(dist>maximum){maximum=dist;em=r;ea=d;ep=p;}}}assert(!(in>>m)&&in.eof());cout<<"Lucas nodes "<<nodes<<"; roots "<<roots<<"; targets "<<targets<<"; below "<<below<<"; above "<<above<<"; maxdist "<<maximum<<"; root "<<em<<"; shift "<<ea<<"; prime "<<ep<<"\n";}

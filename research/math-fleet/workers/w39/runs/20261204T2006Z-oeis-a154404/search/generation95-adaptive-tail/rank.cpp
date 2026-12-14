#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
U parse(const string&s){U n=0;for(char c:s){assert(c>='0'&&c<='9');n=10*n+c-'0';}return n;}
string dec(U n){string s;do{s+=char('0'+n%10);n/=10;}while(n);reverse(s.begin(),s.end());return s;}
mpz_class z(U n){uint64_t a[2]={(uint64_t)n,(uint64_t)(n>>64)};mpz_class r;mpz_import(r.get_mpz_t(),2,-1,8,0,0,a);return r;}
const U center=U(1)<<51,bound=parse("3317044064679887385961981");
vector<int> primes(){vector<int> v;for(int p=2;p<=4093;p++){bool ok=true;for(int q:v){if(q*q>p)break;if(p%q==0){ok=false;break;}}if(ok)v.push_back(p);}return v;}
// The first 13 prime bases are deterministic below the Sorenson-Webster bound.
bool prime13(U n,bool audit){assert(n>4093&&n<bound&&(n&1));U d=n-1;unsigned k=0;while(!(d&1)){d>>=1;k++;}mpz_class N=z(n),D=z(d),neg=N-1,x,a;array<int,13> bases{2,3,5,7,11,13,17,19,23,29,31,37,41};if(audit)reverse(bases.begin()+1,bases.end());for(int p:bases){a=p;mpz_powm(x.get_mpz_t(),a.get_mpz_t(),D.get_mpz_t(),N.get_mpz_t());if(x==1||x==neg)continue;bool hit=false;for(unsigned j=1;j<k;j++){if(audit){mpz_powm_ui(x.get_mpz_t(),x.get_mpz_t(),2,N.get_mpz_t());}else x=x*x%N;if(x==neg){hit=true;break;}}if(!hit)return false;}return true;}
struct Inventory{U lo,hi;map<U,int> weights;};
Inventory make_inventory(bool audit){vector<U> f{0,1},c{1};while(f.back()<=2*center)f.push_back(f.back()+f[f.size()-2]);for(unsigned t=1;c.back()<=2*center;t++){U x=1;if(audit){for(unsigned k=1;k<=t;k++){assert(x*(t+k)%k==0);x=x*(t+k)/k;}assert(x%(t+1)==0);x/=t+1;}else{assert(c.back()*(4*t-2)%(t+1)==0);x=c.back()*(4*t-2)/(t+1);}c.push_back(x);}Inventory inv{0,~U(0),{}};for(unsigned s=2;s<f.size();s++)for(unsigned t=1;t<c.size();t++){U h=f[s]+c[t];if(h+3<=center)inv.weights[h]++;else inv.hi=min(inv.hi,h+2);}inv.lo=inv.weights.rbegin()->first+4094;assert(inv.lo<=center&&center<=inv.hi&&inv.hi<bound);return inv;}
U crt(const vector<int>&r,const vector<int>&p){U a=0,m=1;for(unsigned j=0;j<p.size();j++){int k=0;while((a+U(k)*m)%p[j]!=(U)r[j])k++;assert(k<p[j]);a+=U(k)*m;m*=p[j];}return a;}

bool prime7(U n){
    assert(n>4093&&n<(U(1)<<64)&&(n&1));
    auto powmod=[&](U a,U e){U r=1;for(a%=n;e;e>>=1,a=a*a%n)if(e&1)r=r*a%n;return r;};
    U d=n-1;unsigned s=0;while(!(d&1)){d>>=1;++s;}
    for(U a:array<uint64_t,7>{2,325,9375,28178,450775,9780504,1795265022}){
        if(a%n==0)continue;
        U x=powmod(a,d);if(x==1||x==n-1)continue;
        bool ok=false;for(unsigned j=1;j<s;j++){x=x*x%n;if(x==n-1){ok=true;break;}}
        if(!ok)return false;
    }return true;
}
int main(int argc,char**argv){
    assert(argc==2);string mode=argv[1];bool audit=mode=="audit";assert(audit||mode=="search");
    auto inv=make_inventory(audit);assert(inv.lo==parse("2181018628898148")&&inv.hi==parse("2307211761580027"));
    auto ps=primes();vector<int> wheel,late;for(int p:ps)(p<=31?wheel:late).push_back(p);
    U mod=1;for(int p:wheel)mod*=p;
    vector<U> sh;vector<int>w;int pairs=0;for(auto [h,k]:inv.weights){sh.push_back(h);w.push_back(k);pairs+=k;assert(h+4093<inv.lo);}
    cout<<"inventory "<<dec(inv.lo)<<" "<<dec(inv.hi)<<" "<<sh.size()<<" "<<pairs<<" modulus "<<dec(mod)<<"\n";
    vector<vector<vector<int>>> buckets;
    for(int p:wheel){vector<vector<int>> b(p);for(int i=0;i<(int)sh.size();i++)b[sh[i]%p].push_back(i);buckets.push_back(move(b));}

    map<U,int> selected;
    set<U> prior;
    {ifstream cls("prior-classes.tsv");string r;int k;while(cls>>r>>k){U a=parse(r);assert(a<mod&&(a&1));assert(prior.insert(a).second);}assert(prior.size()==256);}
    const vector<U> seeds{parse("2305715713784847"),parse("2195845545585055"),parse("2243563418681575"),parse("2293702344549463")};
    for(U n:seeds)assert(inv.lo<=n&&n<=inv.hi&&prior.count(n%mod));
    set<U> pool;
    if(!audit){
        // Digit-CRT construction of every single-coordinate neighbor of
        // the four independently certified low-count targets' residue classes.
        for(U n:seeds){
            vector<int> r;for(int p:wheel)r.push_back(n%p);
            for(unsigned j=1;j<wheel.size();j++){
                int old=r[j];
                for(int a=0;a<wheel[j];a++)if(a!=old){r[j]=a;U R=crt(r,wheel);if(!prior.count(R))pool.insert(R);}
                r[j]=old;
            }
        }
    }else{
        // Independent additive characterization of the same neighbors:
        // R'=R+k(M/p) mod M for k=1,...,p-1.
        for(U n:seeds)for(unsigned j=1;j<wheel.size();j++){
            int p=wheel[j];U step=mod/p;
            for(int k=1;k<p;k++){U R=(n%mod+U(k)*step)%mod;if(!prior.count(R))pool.insert(R);}
        }
    }
    for(U r:pool){assert((r&1)&&!prior.count(r));int score=0;for(U h:sh){bool ok=true;for(int p:wheel)if(r%p==h%p){ok=false;break;}score+=ok;}assert(selected.emplace(r,score).second);}
    assert(!selected.empty());
    cout<<"adaptive_classes "<<selected.size()<<" prior_classes "<<prior.size()<<" seeds "<<seeds.size()<<"\n";
    if(!audit){
        ofstream cls("classes.tsv");for(auto [r,k]:selected)cls<<dec(r)<<'\t'<<k<<'\n';
    }else{
        map<U,int> expected;ifstream cls("classes.tsv");string r;int k;while(cls>>r>>k)assert(expected.emplace(parse(r),k).second);
        assert(expected==selected);
    }
    vector<vector<uint16_t>> rem;
    vector<int> inverses;
    for(int p:late){vector<uint16_t> b;for(U h:sh)b.push_back(h%p);rem.push_back(move(b));
        int a=1;while((mod%p)*a%p!=1)++a;assert(a<p);inverses.push_back(a);
    }
    vector<pair<int,U>> scores;
    ofstream scorefile(audit?"audit-scores.tsv":"primary-scores.tsv");
    for(auto [r,k]:selected){
        vector<int> ids;
        for(int i=0;i<(int)sh.size();i++){bool ok=true;for(int p:wheel)if(r%p==sh[i]%p){ok=false;break;}if(ok)ids.push_back(i);}
        assert((int)ids.size()==k);
        U first=inv.lo+(r+mod-inv.lo%mod)%mod;int L=(inv.hi-first)/mod+1;assert(first<=inv.hi&&L>0&&L<10000);
        vector<int> counts(L);
        if(!audit){
            vector<int> fmod;for(int p:late)fmod.push_back(first%p);
            for(int i:ids){
                vector<unsigned char> keep(L,1);
                for(unsigned j=0;j<late.size();j++){
                    int p=late[j],offset=(int(rem[j][i])-fmod[j]+p)%p;
                    int start=offset*inverses[j]%p;
                    for(int l=start;l<L;l+=p)keep[l]=0;
                }
                for(int l=0;l<L;l++)counts[l]+=keep[l];
            }
        }else{
            // Independently compute every lift's survivor count using its
            // actual late-prime residue vector, not arithmetic-progression marking.
            vector<int> nr(late.size());
            for(int l=0;l<L;l++){
                U n=first+U(l)*mod;for(unsigned j=0;j<late.size();j++)nr[j]=n%late[j];
                int c=0;for(int i:ids){bool ok=true;for(unsigned j=0;j<late.size();j++)if(nr[j]==rem[j][i]){ok=false;break;}c+=ok;}
                counts[l]=c;
            }
        }
        for(int l=0;l<L;l++){U n=first+U(l)*mod;scores.emplace_back(counts[l],n);scorefile<<dec(n)<<'\t'<<counts[l]<<'\n';}
    }
    scorefile.close();sort(scores.begin(),scores.end());assert(scores.size()>=16384);
    {auto temp=scores;sort(temp.begin(),temp.end(),[](auto a,auto b){return a.second<b.second;});for(unsigned i=1;i<temp.size();i++)assert(temp[i-1].second<temp[i].second);}
    map<int,int> scorehist;for(auto [c,n]:scores)scorehist[c]++;
    cout<<"all_lifts "<<scores.size()<<" minimum_score "<<scores[0].first<<" cutoff_score "<<scores[16383].first<<"\n";
    for(auto [k,v]:scorehist)cout<<"score_hist "<<k<<" "<<v<<"\n";
    assert(scores.size()==355511);scores.erase(scores.begin(),scores.begin()+16384);assert(scores.size()==339127);sort(scores.begin(),scores.end(),[](auto a,auto b){return a.second<b.second;});
    ofstream out(audit?"audit.tsv":"primary.tsv");uint64_t indexed=0,distinct=0,tests=0;int mn=100000,mx=0;vector<U> minima;map<int,int> hist;
    for(auto [score,n]:scores){
        vector<int> good;int cnt=0,checked=0;
        for(int i=0;i<(int)sh.size();i++){
            U v=n-sh[i];if(!(v&1))continue;
            bool alive=true;
            if(audit){for(int p:ps)if(v%p==0){alive=false;break;}}
            else{for(int p:wheel)if(v%p==0){alive=false;break;}if(alive)for(unsigned j=0;j<late.size();j++)if(n%late[j]==rem[j][i]){alive=false;break;}}
            if(!alive)continue;++checked;++tests;
            if(audit?prime13(v,true):prime7(v)){good.push_back(i);cnt+=w[i];}
        }
        assert(checked==score);
        out<<dec(n)<<'\t'<<score<<'\t'<<good.size()<<'\t'<<cnt<<'\t';
        for(unsigned j=0;j<good.size();j++){if(j)out<<',';out<<dec(sh[good[j]]);}out<<'\n';
        indexed+=cnt;distinct+=good.size();hist[cnt]++;if(cnt<mn){minima.clear();mn=cnt;}if(cnt==mn)minima.push_back(n);mx=max(mx,cnt);
    }
    out.close();cout<<"targets "<<scores.size()<<" indexed "<<indexed<<" distinct "<<distinct<<" min "<<mn<<" max "<<mx<<" zeros "<<hist[0]<<" tests "<<tests<<"\n";
    for(U n:minima)cout<<"minimum "<<dec(n)<<"\n";for(auto [k,v]:hist)cout<<"hist "<<k<<" "<<v<<"\n";
}

#include <algorithm>
#include <cassert>
#include <cmath>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <set>
using namespace std;
int main(){
 vector<pair<int,int>> rows; string line;
 while(getline(cin,line)){istringstream in(line);int m,c;in>>m;while(in>>c)rows.emplace_back(m,c);}
 assert((rows.size()==93 && set<pair<int,int>>(rows.begin(),rows.end()).size()==93));
 int maxc=0;for(auto [m,c]:rows)maxc=max(maxc,c);
 vector<int> spf(maxc+1), primes;
 for(int i=2;i<=maxc;i++){if(!spf[i]){spf[i]=i;primes.push_back(i);}for(int p:primes){if(p>spf[i]||1LL*i*p>maxc)break;spf[i*p]=p;}}
 auto divisors=[&](int n){vector<int> d{1};while(n>1){int p=spf[n],z=d.size(),f=1;while(n%p==0){n/=p;f*=p;for(int i=0;i<z;i++)d.push_back(d[i]*f);}}sort(d.begin(),d.end());return d;};
 int found=0, maxr=0;long long attempts=0;
 cout<<"m,c,h,a,b,r,q\n";
 for(auto [m,c]:rows){bool ok=false;for(int r=1;r<=m/3&&!ok;r++)for(int h=1;h<=4&&!ok;h++){
 int L=m-h-r;auto ds=divisors(c-h-r);auto dl=divisors(L);
 for(int a:ds){int b=(c-h-r)/a;if(min(a,b)<2||max(a,b)>=L)continue;int t=(L+a-1)/a;if(t<2||t>b)continue;
 int q=0;if(r>1){int root=sqrt(b);while(root*root<b)root++;auto it=lower_bound(primes.begin(),primes.end(),max(root,r-1));if(it==primes.end()||*it>=t||*it>=b)continue;q=*it;}
 attempts++;bool hit=false;for(int x:dl)if(x<=a&&L/x<=b){hit=true;break;}if(hit)continue;
 assert(c==h+a*b+r);assert(!q||(spf[q]==q&&1LL*q*q>=b&&q<t&&r<=q+1));
 cout<<m<<','<<c<<','<<h<<','<<a<<','<<b<<','<<r<<','<<q<<'\n';found++;maxr=max(maxr,r);ok=true;break;
 }}if(!ok)cout<<m<<','<<c<<",MISS\n";}
 cerr<<"rows="<<rows.size()<<" found="<<found<<" max_r="<<maxr<<" eligible_divisor_tests="<<attempts<<'\n';
}

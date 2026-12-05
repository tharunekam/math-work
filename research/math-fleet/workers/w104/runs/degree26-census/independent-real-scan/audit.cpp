#include <bits/stdc++.h>
using namespace std;using U=uint32_t; const U F=1u<<26,P=67108935,M=F-1;
U mul(U a,U b){U r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&F)a^=P;}return r;}
U power(U a,U e){U r=1;while(e){if(e&1)r=mul(r,a);a=mul(a,a);e>>=1;}return r;}
void test(U d,U y,U a,U b,U c){assert(gcd(d,M)==1);set<U>S={a,a^1,b,b^1,c,c^1};assert(S.size()==6);for(U x:S)assert((power(x,d)^power(x^1,d))==y);}
int main(){ifstream f("real_exclusions.tsv");string l;U n=0;while(getline(f,l)){if(l[0]=='#')continue;istringstream s(l);U d,y,a,b,c;assert(s>>d>>y>>a>>b>>c);assert(power(y,8192)==y);test(d,y,a,b,c);n++;}cout<<"independent carryless real witnesses "<<n<<" inputs "<<6*n<<endl;ifstream g("residual_exclusions.tsv");n=0;U d,e,y,a,b,c;while(g>>d>>e>>y>>a>>b>>c){test(d,y,a,b,c);n++;}cout<<"independent carryless residual witnesses "<<n<<" inputs "<<6*n<<endl;}

#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
U bit(int i){return 1ULL<<i;}
int pc(U a){return __builtin_popcountll(a);}
int add(int a,int b,int sign=1){int s=0,p=1;for(int i=0;i<4;i++,p*=3,a/=3,b/=3)s+=((a%3+sign*(b%3)+3)%3)*p;return s;}
int norm(int a){return min(a,add(0,a,2));}
vector<int> pts; int idx[81]; vector<U> lines; U all; long long nodes=0;
struct Search {vector<U> fs; vector<U> through[40]; unordered_set<U> fail[15];
 bool solve(U r,int k){++nodes;if(!k)return true;int n=pc(r);if(n<2*k)return false;if(fail[k].count(r))return false;U two=0;int ct=0;for(U f:fs)if((f&r)==f){ct++;if(pc(f)==2)two|=f;}if(ct<k||pc(two)<2*max(0,3*k-n)){fail[k].insert(r);return false;}
 int pivot=-1, best=INT_MAX;for(U q=r;q;q&=q-1){int p=__builtin_ctzll(q),c=0;for(U f:through[p])if((f&r)==f)c++;if(c<best){best=c;pivot=p;if(!c)break;}}
 for(U f:through[pivot])if((f&r)==f&&solve(r^f,k-1))return true;
 if(n>2*k&&solve(r^bit(pivot),k))return true;fail[k].insert(r);return false;
 }
};
long long caps[11],yes[11];void test(U S){int n=pc(S);++caps[n];if(n<7)return;Search x;for(U l:lines){U f=l&~S;x.fs.push_back(f);for(U q=f;q;q&=q-1)x.through[__builtin_ctzll(q)].push_back(f);}for(auto&v:x.through)sort(v.begin(),v.end(),[](U a,U b){return pc(a)<pc(b);});if(x.solve(all^S,14))yes[n]++;}
void gen(U S,int i){test(S);for(;i<40;i++){if(S&bit(i))continue;U T=S|bit(i);bool ok=true;for(U l:lines)if(pc(l&T)>2){ok=false;break;}if(ok)gen(T,i+1);}}
int main(){memset(idx,-1,sizeof idx);for(int a=1;a<81;a++)if(norm(a)==a){idx[a]=pts.size();pts.push_back(a);}assert(pts.size()==40);all=bit(40)-1;set<U> ls;for(int i=0;i<40;i++)for(int j=i+1;j<40;j++){int a=pts[i],b=pts[j];ls.insert(bit(i)|bit(j)|bit(idx[norm(add(a,b))])|bit(idx[norm(add(a,b,2))]));}lines={ls.begin(),ls.end()};assert(lines.size()==130);U S=0;for(int p:{1,3,9,27})S|=bit(idx[p]);gen(S,0);for(int n=4;n<=10;n++)cout<<n<<" "<<caps[n]<<" "<<yes[n]<<"\n";cout<<"nodes "<<nodes<<endl;}

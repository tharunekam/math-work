#include <bits/stdc++.h>
using namespace std;using U=uint64_t;constexpr int S=198;struct T{int n,x,y,w,h;};using R=array<U,4>;using B=array<R,S>; R masks[S][54];vector<int> labels;vector<T> ans;U nodes=0,limit;struct Stop{};
U bit(int k){return 1ULL<<k;} int low(U k){return __builtin_ctzll(k);}int pop(U k){return __builtin_popcountll(k);}
bool fits(const B&b,T t){if(t.x<0||t.y<0||t.x+t.w>S||t.y+t.h>S)return false;for(int y=t.y;y<t.y+t.h;y++)for(int k=t.x/64;k<=(t.x+t.w-1)/64;k++)if((b[y][k]&masks[t.x][t.w][k])!=masks[t.x][t.w][k])return false;return true;}
void flip(B&b,T t){for(int y=t.y;y<t.y+t.h;y++)for(int k=t.x/64;k<=(t.x+t.w-1)/64;k++)b[y][k]^=masks[t.x][t.w][k];}
bool cell(const B&b,int x,int y){return x>=0&&x<S&&y>=0&&y<S&&(b[y][x/64]&bit(x%64));}
bool line(const B&b,U rem){bitset<S+1> d;d[0]=1;for(U m=rem;m;m&=m-1){int n=labels[low(m)];d|=(d<<n)|(d<<(n+1));}for(int ax=0;ax<2;ax++)for(int t=0;t<S;t++){int run=0;for(int i=0;i<=S;i++){if(i<S&&cell(b,ax?t:i,ax?i:t))run++;else if(run){if(!d[run])return false;run=0;}}}return true;}

bool fastline(const B& b,U rem) {
 bitset<S+1> d; d[0]=1;
 for(U m=rem;m;m&=m-1){int n=labels[low(m)]; d|=(d<<n)|(d<<(n+1));}
 for(int y=0;y<S;y++){
  if(y&&b[y]==b[y-1])continue;
  int run=0;
  for(int x=0;x<=S;x++) {if(x<S&&cell(b,x,y))run++; else if(run){if(!d[run])return false;run=0;}}
 }
 R ev{}; ev[0]=1;
 for(int y=0;y<S;y++) for(int k=0;k<4;k++)ev[k]|=b[y][k]^((b[y][k]<<1)|(k?b[y][k-1]>>63:0));
 for(int k=0;k<4;k++)for(U m=ev[k];m;m&=m-1){int x=64*k+low(m);if(x>=S)continue;int run=0;for(int y=0;y<=S;y++){if(y<S&&cell(b,x,y))run++;else if(run){if(!d[run])return false;run=0;}}}
 return true;
}
bool dfs(B&b,U rem){if(++nodes>limit)throw Stop{};if(!rem){for(auto r:b)for(U x:r)if(x)return false;return true;}if(!fastline(b,rem))return false;vector<pair<int,T>> best;int bound=2*pop(rem)+1;for(int y=0;y<S;y++)for(int k=0;k<4;k++){U r=b[y][k];if(!r)continue;U left=(r<<1)|(k?b[y][k-1]>>63:0),right=(r>>1)|(k<3?b[y][k+1]<<63:0);for(int dy:{-1,1})for(int dx:{-1,1}){int yy=y+dy;U vert=yy>=0&&yy<S?b[yy][k]:0;for(U cs=r&~(dx==1?right:left)&~vert;cs;cs&=cs-1){int x=k*64+low(cs);vector<pair<int,T>> opts;for(U m=rem;m;m&=m-1){int i=low(m),n=labels[i];for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot;T t{n,dx==1?x-w+1:x,dy==1?y-h+1:y,w,h};if(fits(b,t))opts.push_back({i,t});}}if(opts.empty())return false;if((int)opts.size()<bound){bound=opts.size();best=move(opts);}}}}assert(!best.empty());for(auto [i,t]:best){flip(b,t);ans.push_back(t);if(dfs(b,rem^bit(i)))return true;ans.pop_back();flip(b,t);}return false;}
B square(int s){B b{};for(int y=0;y<s;y++)for(int x=0;x<s;x++)b[y][x/64]|=bit(x%64);return b;}
vector<T> frame;vector<int> edge;vector<T> seed;U rem;long long tried=0,good=0,badline=0,failed=0,unknown=0,solved=0,visits=0;int cap=5000;bool halt=false; int lo,hi;T corners[4];
void emit(vector<T>const&p){for(auto t:p)cout<<t.n<<" "<<t.x<<" "<<t.y<<" "<<t.w<<" "<<t.h<<"\n";cout<<"END\n";}
void check(B b){tried++;if(!fastline(b,rem)){badline++;return;}good++;nodes=0;limit=cap;ans.clear();try{if(dfs(b,rem)){solved++;cout<<"FOUND frame="<<tried<<" nodes="<<nodes<<"\n";emit(frame);emit(ans);halt=true;}else failed++;}catch(Stop&){unknown++;cout<<"UNKNOWN frame="<<tried<<"\n";emit(frame);}visits+=nodes;}
// Sides in clockwise order: bottom (left->right), right (bottom->top), top (right->left), left (top->bottom).
int len(T t,int s){return s%2?t.h:t.w;}int target(int s){return S-len(corners[s],s)-len(corners[(s+1)%4],s);}
void fillSide(B&b,int s,int at,U avail){if(halt)return;if(s==4){if(!avail)check(b);return;}int end=S-len(corners[(s+1)%4],s);if(at==end){if(s==3){if(!avail)check(b);}else fillSide(b,s+1,len(corners[s+1],s+1),avail);return;}if(at>end)return;
for(U m=avail;m;m&=m-1){int i=low(m),n=edge[i];for(int r=0;r<2;r++){int w=n+r,h=n+1-r,d=s%2?h:w;if(at+d>end)continue;T t{n,0,0,w,h};if(s==0){t.x=at;t.y=0;}if(s==1){t.x=S-w;t.y=at;}if(s==2){t.x=S-at-w;t.y=S-h;}if(s==3){t.x=0;t.y=S-at-h;}if(!fits(b,t))continue;flip(b,t);frame.push_back(t);fillSide(b,s,at+d,avail^bit(i));frame.pop_back();flip(b,t);}}}

int main(int argc,char**argv){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 if(argc==2&&string(argv[1])=="control"){labels={9,7,2,4,6,5,3};B b=square(16);limit=1000000;assert(line(b,127));assert(dfs(b,127));cout<<"positive nodes="<<nodes<<"\n";emit(ans);return 0;}
 assert(argc==4);int idx=stoi(argv[1]);cap=stoi(argv[2]);ifstream f("seed.txt");T t;vector<int> boundary;while(f>>t.n>>t.x>>t.y>>t.w>>t.h){seed.push_back(t);if(t.x==0||t.x+t.w==S||t.y==0||t.y+t.h==S)boundary.push_back(t.n);else labels.push_back(t.n);}assert(boundary.size()==14&&labels.size()==18);rem=bit(labels.size())-1;
 ifstream in(argv[3]);int c[4],r,count;for(int i=0;i<=idx;i++)assert(bool(in>>c[0]>>c[1]>>c[2]>>c[3]>>r>>count));for(int n:boundary)if(find(c,c+4,n)==c+4)edge.push_back(n);assert(edge.size()==10);
 B b=square(S);for(int j=0;j<4;j++){int w=c[j]+((r>>j)&1),h=2*c[j]+1-w;T t{c[j],j==1||j==2?S-w:0,j>=2?S-h:0,w,h};assert(fits(b,t));flip(b,t);frame.push_back(t);corners[j]=t;}fillSide(b,0,corners[0].w,bit(edge.size())-1);
 cout<<"FINAL idx="<<idx<<" tried="<<tried<<" linebad="<<badline<<" pass="<<good<<" failed="<<failed<<" unknown="<<unknown<<" nodes="<<visits<<" solved="<<solved<<"\n";
}

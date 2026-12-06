#define main original_main
#include "radius11-ac.cpp"
#undef main
// The connected components of the free cells are precisely the induced graph
// of original gap components and deleted rectangles. Every oblong has
// checkerboard sum zero, so each component must have sum zero.
U nohit=0, disconnected=0, pass=0;
int imbalance[64];
void initColors(){
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)imbalance[V[y][x]]+=((x+y)&1)?-1:1;
 for(int i=0;i<K;i++)assert(imbalance[i]==0);
 for(int i=K;i<K+G;i++)assert(imbalance[i]==(i==K?1:i==K+1?-1:0));
}
bool balanced(U R){
 U allowed=R|(((1ULL<<G)-1)<<K), todo=bit(K), seen=todo;
 while(todo){int i=low(todo);todo&=todo-1;U newbits=E[i]&allowed&~seen;seen|=newbits;todo|=newbits;if(seen&bit(K+1))return true;}
 return false;
}
void screen(U R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R)){nohit++;return;}if(!balanced(R)){disconnected++;return;}pass++;}
void scan(int i,int k,U R,U lo,U hi){
 assert(lo<hi&&hi<=choose(K-i,k));if(!k){screen(R);return;}U start=0;for(int j=i;j<=K-k;j++){
 U end=start+choose(K-j-1,k-1);if(lo<end&&start<hi)scan(j+1,k-1,R|bit(j),max(lo,start)-start,min(hi,end)-start);start=end;if(start>=hi)break;}
}
bool direct(U R){auto b=board(R);static int seen[S][S];for(auto&r:seen)fill(r,r+S,0);auto free=[&](int x,int y){return x>=0&&y>=0&&x<S&&y<S&&(b[y][x/64]&bit(x%64));};for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(free(x,y)&&!seen[y][x]){int d=0;queue<pair<int,int>> q;q.push({x,y});seen[y][x]=1;while(!q.empty()){auto[a,b]=q.front();q.pop();d+=((a+b)&1)?-1:1;for(auto[dx,dy]:{pair<int,int>{1,0},{-1,0},{0,1},{0,-1}}){int c=a+dx,e=b+dy;if(free(c,e)&&!seen[e][c]){seen[e][c]=1;q.push({c,e});}}}if(d)return false;}return true;}
int main(int argc,char**argv){init();initColors();if(argc==2){mt19937 rng(20261206);int a=0,b=0;for(int r=6;r<=15;r++)for(int t=0;t<100;t++){array<int,K> seq;for(int i=0;i<K;i++)seq[i]=i;shuffle(seq.begin(),seq.end(),rng);U R=0;for(int i=0;i<r;i++)R|=bit(seq[i]);bool x=balanced(R);assert(x==direct(R));(x?a:b)++;}cout<<"controls="<<a+b<<" positive="<<a<<" negative="<<b<<" mismatch=0\n";return 0;}
 assert(argc==6);int i=stoi(argv[1]),j=stoi(argv[2]),k=stoi(argv[3]);U lo=stoull(argv[4]),hi=stoull(argv[5]);assert(i>=0&&i<j&&j<k&&k<K);scan(k+1,9,bit(i)|bit(j)|bit(k),lo,hi);assert(all==hi-lo&&all==nohit+disconnected+pass);cout<<i<<","<<j<<","<<k<<" ["<<lo<<","<<hi<<") all="<<all<<" nohit="<<nohit<<" checkerboard="<<disconnected<<" survivors="<<pass<<"\n";return 0;}

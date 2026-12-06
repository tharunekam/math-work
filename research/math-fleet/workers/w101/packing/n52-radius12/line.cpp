#define main original_main
#include "radius11-ac.cpp"
#undef main
U nohit=0,disconnected=0,screenpass=0;
bool balanced(U R){U allowed=R|(((1ULL<<G)-1)<<K),todo=bit(K),seen=todo;while(todo){int i=low(todo);todo&=todo-1;U n=E[i]&allowed&~seen;seen|=n;todo|=n;if(seen&bit(K+1))return true;}return false;}
#include <bitset>
#include <immintrin.h>
using Bits=bitset<S+1>;
struct Line{U mask;vector<Bits> req;};vector<Line> lines;
void buildLines(){for(int axis=0;axis<2;axis++)for(int t=0;t<S;t++){int v[S];U m=0;for(int s=0;s<S;s++){v[s]=axis?V[s][t]:V[t][s];if(v[s]<K)m|=bit(v[s]);}if(t){bool same=true;for(int s=0;s<S;s++)if(v[s]!=(axis?V[s][t-1]:V[t-1][s]))same=false;if(same)continue;}Line l{m,{}};int count=1<<pop(m);l.req.resize(count);for(int k=0;k<count;k++){U R=_pdep_u64(k,m);int run=0,total=0;for(int s=0;s<=S;s++){if(s<S&&(v[s]>=K||(R&bit(v[s])))){run++;total++;}else if(run){l.req[k].set(run);run=0;}}l.req[k].set(total);}lines.push_back(move(l));}cerr<<"lines="<<lines.size()<<'\n';}
Bits reach(U R){Bits b;b.set(0);for(U u=avail(R);u;u&=u-1){int n=label(low(u));b|=(b<<n)|(b<<(n+1));}return b;}
bool lineOK(U R){Bits b=~reach(R);for(auto&l:lines)if((l.req[_pext_u64(R,l.mask)]&b).any())return false;return true;}
bool directLine(U R){Bits b=reach(R);for(int axis=0;axis<2;axis++)for(int t=0;t<S;t++){int r=0,total=0;for(int s=0;s<=S;s++){int v=s<S?(axis?V[s][t]:V[t][s]):-1;if(v>=0&&(v>=K||(R&bit(v)))){r++;total++;}else if(r){if(!b[r])return false;r=0;}}if(!b[total])return false;}return true;}
U lineFail=0,linePass=0;
void screenline(U R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R)){nohit++;return;}if(!balanced(R)){disconnected++;return;}screenpass++;if(!lineOK(R)){lineFail++;return;}linePass++;}
void scanline(int i,int k,U R,U lo,U hi){assert(lo<hi&&hi<=choose(K-i,k));if(!k){screenline(R);return;}U start=0;for(int j=i;j<=K-k;j++){U end=start+choose(K-j-1,k-1);if(lo<end&&start<hi)scanline(j+1,k-1,R|bit(j),max(lo,start)-start,min(hi,end)-start);start=end;if(start>=hi)break;}}
int main(int argc,char**argv){init();buildLines();if(argc==2){mt19937 rng(123456);int yes=0,no=0;for(int k=6;k<=16;k++)for(int t=0;t<100;t++){array<int,K>s;for(int i=0;i<K;i++)s[i]=i;shuffle(s.begin(),s.end(),rng);U R=0;for(int i=0;i<k;i++)R|=bit(s[i]);bool x=lineOK(R);assert(x==directLine(R));(x?yes:no)++;}cout<<"controls="<<yes+no<<" positive="<<yes<<" negative="<<no<<" mismatch=0\n";return 0;}assert(argc==6);int i=stoi(argv[1]),j=stoi(argv[2]),k=stoi(argv[3]);U lo=stoull(argv[4]),hi=stoull(argv[5]);scanline(k+1,9,bit(i)|bit(j)|bit(k),lo,hi);assert(all==hi-lo&&all==nohit+disconnected+screenpass&&screenpass==lineFail+linePass);cout<<i<<","<<j<<","<<k<<" ["<<lo<<","<<hi<<") all="<<all<<" nohit="<<nohit<<" checkerboard="<<disconnected<<" survivors="<<screenpass<<" lineFail="<<lineFail<<" linePass="<<linePass<<endl;}

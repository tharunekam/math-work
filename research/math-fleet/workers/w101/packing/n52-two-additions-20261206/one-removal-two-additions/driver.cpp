#define main base_main
#include "base.cpp"
#undef main
// Each domain fixes a 15-element boundary set and an oriented corner cycle.
vector<bitset<S+1>> reach;
void fill(B& b,int s,int at,U avail){
 if(halt)return;
 if(s==4){if(!avail)check(b);return;}
 int end=S-len(corners[(s+1)%4],s);
 if(at==end){if(s==3){if(!avail)check(b);}else fill(b,s+1,len(corners[s+1],s+1),avail);return;}
 if(at>end || !reach[avail][end-at])return;
 for(U m=avail;m;m&=m-1){int i=low(m),n=edge[i];for(int r=0;r<2;r++){
 int w=n+r,h=n+1-r,d=s%2?h:w;if(at+d>end)continue;T t{n,0,0,w,h};
 if(s==0){t.x=at;t.y=0;}if(s==1){t.x=S-w;t.y=at;}if(s==2){t.x=S-at-w;t.y=S-h;}if(s==3){t.x=0;t.y=S-at-h;}
 if(!fits(b,t))continue;flip(b,t);frame.push_back(t);fill(b,s,at+d,avail^bit(i));frame.pop_back();flip(b,t);
 }}
}
int main(int argc,char**argv){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 if(argc==2&&string(argv[1])=="control"){labels={9,7,2,4,6,5,3};B b=square(16);limit=1000000;assert(dfs(b,127));cout<<"positive nodes="<<nodes<<"\n";emit(ans);return 0;}
 assert(argc==3);int idx=stoi(argv[1]);cap=stoi(argv[2]);ifstream f("seed.txt");T t;vector<int> boundary;
 while(f>>t.n>>t.x>>t.y>>t.w>>t.h){seed.push_back(t);if(t.x==0||t.x+t.w==S||t.y==0||t.y+t.h==S)boundary.push_back(t.n);else labels.push_back(t.n);}assert(boundary.size()==14&&labels.size()==18);
 ifstream in("domains.txt");int c[4],r,count,oldn,newn,newn2;for(int i=0;i<=idx;i++)assert(bool(in>>c[0]>>c[1]>>c[2]>>c[3]>>r>>oldn>>newn>>newn2>>count));auto p=find(boundary.begin(),boundary.end(),oldn);assert(p!=boundary.end());boundary.erase(p);labels.push_back(oldn);for(int n:{newn,newn2}){auto p=find(labels.begin(),labels.end(),n);assert(p!=labels.end());labels.erase(p);boundary.push_back(n);}rem=bit(labels.size())-1;
 for(int n:boundary)if(find(c,c+4,n)==c+4)edge.push_back(n);assert(edge.size()==11);
 reach.resize(bit(edge.size()));reach[0][0]=1;for(U m=1;m<reach.size();m++){U p=m&(m-1);int n=edge[low(m)];reach[m]=reach[p]|(reach[p]<<n)|(reach[p]<<(n+1));}
 B b=square(S);for(int j=0;j<4;j++){int w=c[j]+((r>>j)&1),h=2*c[j]+1-w;T t{c[j],j==1||j==2?S-w:0,j>=2?S-h:0,w,h};assert(fits(b,t));flip(b,t);frame.push_back(t);corners[j]=t;}
 fill(b,0,corners[0].w,bit(edge.size())-1);
 cout<<"FINAL idx="<<idx<<" tried="<<tried<<" linebad="<<badline<<" pass="<<good<<" failed="<<failed<<" unknown="<<unknown<<" nodes="<<visits<<" solved="<<solved<<"\n";
}

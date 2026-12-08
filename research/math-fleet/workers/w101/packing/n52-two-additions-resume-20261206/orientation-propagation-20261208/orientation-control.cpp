#define main base_main
#include "orientation-base.cpp"
#undef main
// Independent oracle: enumerate each full orientation and, for each, all
// subsets of the remaining labels; no propagation, caching or bitset shifts.
bool exact(const Req& req,U rem){
 for(U rot=rem;;rot=(rot-1)&rem){
  Req reach{};
  for(U m=rem;;m=(m-1)&rem){
   int x=0,y=0;for(U a=m;a;a&=a-1){int j=low(a);x+=labels[j]+bool(rot&bit(j));y+=labels[j]+!bool(rot&bit(j));}
   if(x<=S)reach[0][x]=1;if(y<=S)reach[1][y]=1;
   if(!m)break;
  }
  if((req[0]&~reach[0]).none()&&(req[1]&~reach[1]).none())return true;
  if(!rot)break;
 }
 return false;
}
Req naiveReq(const B& b){Req out{};for(int ax=0;ax<2;ax++)for(int p=0;p<S;p++){
 vector<int> r;int run=0;for(int q=0;q<=S;q++){if(q<S&&cell(b,ax?p:q,ax?q:p))++run;else if(run){r.push_back(run);run=0;}}
 // Explicit enumeration of unions, with scalar dynamic reach to avoid overflow.
 array<bool,S+1> have{};have[0]=true;for(int v:r)for(int k=S;k>=v;k--)have[k]=have[k]||have[k-v];
 for(int k=0;k<=S;k++)if(have[k])out[ax][k]=1;
 }return out;}
int main(){
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 mt19937_64 g(202612082135ULL);int feasible=0,strict=0,remainingFalse=0,oldPass=0;
 for(int i=0;i<5000;i++){
  labels.clear();for(int j=0;j<1+i%8;j++)labels.push_back(1+g()%14);U rem=g()&(bit(labels.size())-1);Req req{};
  for(int ax=0;ax<2;ax++)for(int j=0;j<1+i%5;j++)req[ax][g()%35]=1;
  bool a=exact(req,rem),b=orientationClosure(req,rem);assert(!a||b);feasible+=a;remainingFalse+=b&&!a;
  bool old=(req[0]&~cachedReach(rem)).none()&&(req[1]&~cachedReach(rem)).none();assert(!b||old);oldPass+=old;strict+=old&&!b;
 }
 labels={2};Req counter{};counter[0][2]=counter[1][2]=1;assert(cachedReach(1)[2]&&!orientationClosure(counter,1)&&!exact(counter,1));
 for(int i=0;i<1000;i++){
  labels.clear();for(int j=0;j<8;j++)labels.push_back(1+g()%15);U rem=g()&255;B b{};
  for(U m=rem;m;m&=m-1){int j=low(m),n=labels[j],w=n+g()%2,h=2*n+1-w;flip(b,{n,22*j+int(g()%5),int(g()%(S-h+1)),w,h});}
  auto req=orientationRequirements(b);assert(req==naiveReq(b));assert(orientationLine(b,rem));assert(exact(req,rem));
 }
 for(int i=0;i<300;i++){B b{};for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(g()%4==0)b[y][x/64]|=bit(x%64);assert(orientationRequirements(b)==naiveReq(b));}
 cout<<"exact_controls=5000 feasible="<<feasible<<" prior_pass="<<oldPass<<" new_reject="<<strict<<" relaxation_false_positives="<<remainingFalse<<" positive_boards=1000 extraction_controls=1300 explicit_strict=1\n";
}

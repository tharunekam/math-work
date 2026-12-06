#define main first_main
#include "scan.cpp"
#undef main
struct OracleCase:Case{
 typedef std::array<Mask,N> State;
 std::array<std::vector<Mask>,N> best;
 std::uint64_t calls=0;
 int fuel;
 OracleCase(std::string w,Rows example,std::uint64_t budget,int depth):Case(w,example,budget),fuel(depth){
  int end=1u<<N;
  for(int i=0;i<N;i++){
   auto &b=best[i];b.resize(end);
   for(Mask row:initial[i])b[row]=row;
   for(int j=0;j<N;j++)for(Mask m=0;m<(Mask)end;m++)if(m>>j&1){
    Mask old=b[m^(1u<<j)];
    if(std::popcount(old)>std::popcount(b[m])||(std::popcount(old)==std::popcount(b[m])&&old<b[m]))b[m]=old;
   }
  }
 }
 bool feasible(State s,int k,int need,int depth){
  ++calls;int top=0;Rows R{};
  for(int t=k;t<N;t++){
   int i=order[t];R[i]=best[i][s[i]];
   top+=forks(R[i]);
  }
  if(top<need)return false;
  if(depth==0)return true;
  int a=-1,b=-1,rank=-1;
  for(int p=k;p<N;p++){
   int i=order[p];
   for(int q=p+1;q<N;q++){
    int j=order[q];if(!(R[i]>>j&1)||!(R[j]>>i&1))continue;
    int x=std::popcount(R[i])-std::popcount(best[i][s[i]&~(1u<<j)]);
    int y=std::popcount(R[j])-std::popcount(best[j][s[j]&~(1u<<i)]);
    int v=100*(x&&y)+x+y;
    if(v>rank){rank=v;a=i;b=j;}
   }
  }
  if(a<0)return true;
  s[a]&=~(1u<<b);
  if(feasible(s,k,need,depth-1))return true;
  s[a]|=1u<<b;s[b]&=~(1u<<a);
  return feasible(s,k,need,depth-1);
 }
 void go(int k,State s,int need){
  if(++nodes>limit)return;
  if(k==N){count+=need<=0;return;}
  if(!feasible(s,k,need,fuel))return;
  int i=order[k];
  for(Mask row:initial[i]){
   if(nodes>limit)return;
   if(row&~s[i])continue;
   State next=s;
   for(Mask m=row;m;m&=m-1)next[std::countr_zero(m)]&=~(1u<<i);
   go(k+1,next,need-forks(row));
  }
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 std::vector<Rows>witness(1461);std::vector<int>counts(1461);
 std::ifstream rows(argv[2]);std::string s;
 while(std::getline(rows,s)){std::istringstream in(s);int i;in>>i;++counts[i];for(auto &m:witness[i])in>>m;}
 std::ifstream w(argv[1]);int i=0;
 std::cout<<"index\tslack\tnodes\tfound\tcomplete\toracle\torder\n";
 while(std::getline(w,s)){
  OracleCase h(s,witness[i],std::stoull(argv[3]),std::stoi(argv[4]));
  Rows start;for(int j=0;j<N;j++)start[j]=((1u<<N)-1)^(1u<<j);
  h.go(0,start,97);
  if(h.nodes<=h.limit&&h.count!=counts[i])throw std::runtime_error("mismatch");
  std::cout<<i++<<'\t'<<h.slack<<'\t'<<h.nodes<<'\t'<<h.count<<'\t'<<(h.nodes<=h.limit)<<'\t'<<h.calls<<'\t';
  for(int t=0;t<N;t++)std::cout<<(t?",":"")<<h.order[t];std::cout<<'\n';
 }
}

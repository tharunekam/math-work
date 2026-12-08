// Fold the fifth coefficient as a bitset and enumerate the first four integer coefficients.
#define main unused_half_obstruction_entry
#include "half_jacobian.cpp"
#undef main
#include <cmath>
#include <functional>
struct Local {
 std::array<std::vector<int>,4> step;
 int start;std::vector<std::uint64_t> mask;int p;
};
int main(int argc,char**argv){
 if(argc!=3&&argc!=4)return 2;int R=std::stoi(argv[1]),count=std::stoi(argv[2]);if(R<=0||R>63||count<1||count>32)return 2;
 int inner=argc==4?std::stoi(argv[3]):0; if(inner<0||inner>=R)return 2;
 int id;
 while(std::cin>>id){
  A cols(5);for(auto&x:cols)std::cin>>x;std::vector<std::pair<A,A>> gs;for(int i=0;i<5;++i){mpq_class x,y;std::cin>>x>>y;A u{-x,1},v;if(y!=0)v={y};gs.push_back({u,v});}
  std::vector<Local>L;
  for(int p=41;int(L.size())<count;++p)if(prime(p)){
   Curve K(p);std::vector<D>g;if(!K.init(cols,gs,g))continue;g[4]=K.plus(g[4],g[4]);D zero={{1},{}};std::map<D,int>enc;std::vector<D>els={zero};enc[zero]=0;std::vector<std::array<int,5>>T;
   for(unsigned k=0;k<els.size();++k){
     std::array<int,5>v;for(int j=0;j<5;++j){auto w=K.plus(els[k],g[j]);auto [it,newborn]=enc.emplace(w,int(els.size()));if(newborn)els.push_back(w);v[j]=it->second;}T.push_back(v);
    }
   std::vector<bool>ok;int ng=0;for(auto &z:els){ok.push_back(K.full.count(z)>0);ng+=ok.back();}if(ng*5>int(els.size())*3)continue;
   Local f;f.p=p;f.start=0;for(int j=0;j<4;++j){
    std::vector<int>neg(els.size());for(unsigned k=0;k<els.size();++k){f.step[j].push_back(T[k][j]);neg[T[k][j]]=k;}
    for(int e=0;e<R;++e)f.start=neg[f.start];
   }
   for(unsigned k=0;k<els.size();++k){int z=k;Num mask=0;for(int e=1;e<=R;++e){z=T[z][4];if(ok[z])mask|=Num(1)<<(e-1);}f.mask.push_back(mask);}
   L.push_back(f);std::cout<<"prime "<<id<<" "<<p<<" "<<els.size()<<" "<<ng<<"\n";
  }
  using S=std::array<int,32>;S states{};for(unsigned j=0;j<L.size();++j)states[j]=L[j].start;
  int coeff[4]={};Num cases=0,surv=0;
  std::function<void(int,S)> dfs=[&](int i,S state){
   if(i==4){bool inside=inner>0;for(int a:coeff)inside=inside&&std::abs(a)<=inner;Num M=(Num(1)<<R)-1;if(inside)M&=~((Num(1)<<inner)-1);for(int j=0;j<count&&M;++j)M&=L[j].mask[state[j]];cases+=R-(inside?inner:0);
    while(M){int z=__builtin_ctzll(M)+1;std::cout<<"hit "<<id;for(int q:coeff)std::cout<<" "<<q;std::cout<<" "<<z<<"\n";M&=M-1;++surv;}return;}
   for(int h=-R;h<=R;++h){coeff[i]=h;dfs(i+1,state);for(int j=0;j<count;++j)state[j]=L[j].step[i][state[j]];}
  };
  dfs(0,states);std::cout<<"summary "<<id<<" "<<cases<<" "<<surv<<"\n";
 }
 return 0;
}

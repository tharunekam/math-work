// Sieve simultaneous nonzero independent auxiliary directions with the four marked points.
#define main unused_ingress
#include "half_jacobian.cpp"
#undef main
#include <functional>
struct LocalResult{
 int start,p;
 std::array<std::vector<int>,6> step;
 std::vector<Num> mask;
};
int main(int argc,char**argv){
 if(argc!=3)return 2;int R=std::stoi(argv[1]),cnt=std::stoi(argv[2]);if(R<1||R>63||cnt<1||cnt>32)return 2;
 int job,dim;
 while(std::cin>>job>>dim){if(dim<5||dim>7)return 2;A c(5);for(auto &v:c)std::cin>>v;
  int branch=-1;std::vector<std::pair<A,A>>src;
  for(int i=0;i<dim;++i){mpq_class x,y;std::cin>>x>>y;if(y==0){if(i!=0)return 3;branch=i;}A z;if(y!=0)z={y};src.push_back({A{-x,1},z});}
  std::vector<LocalResult>pri;
  for(int p=37;int(pri.size())<cnt;++p)if(prime(p)){
   Curve K(p);std::vector<D>g;if(!K.init(c,src,g))continue;for(int i=4;i<dim;++i)g[i]=K.plus(g[i],g[i]);
   D zero={{1},{}};std::map<D,int>codes={{zero,0}};std::vector<D>A={zero};std::vector<std::array<int,7>>steps;
   for(unsigned i=0;i<A.size();++i){std::array<int,7>row{};for(int j=0;j<dim;++j){auto v=K.plus(A[i],g[j]);auto [it,n]=codes.emplace(v,A.size());if(n)A.push_back(v);row[j]=it->second;}steps.push_back(row);}
   int width=0;std::vector<bool>ok;for(auto &v:A){ok.push_back(K.full.count(v)>0);width+=ok.back();}if(width*5>int(A.size())*3)continue;
   LocalResult res;res.p=p;res.start=0;for(int j=0;j<dim-1;++j){
    std::vector<int>back(A.size());for(unsigned i=0;i<A.size();++i){res.step[j].push_back(steps[i][j]);back[steps[i][j]]=i;}
    if(j!=branch)for(int s=0;s<R;++s)res.start=back[res.start];
   }
   for(unsigned i=0;i<A.size();++i){int z=i;Num bits=0;for(int k=1;k<=R;++k){z=steps[z][dim-1];if(ok[z])bits|=Num(1)<<(k-1);}res.mask.push_back(bits);}
   std::cout<<"prime "<<job<<" "<<p<<" "<<A.size()<<" "<<width<<"\n";pri.push_back(std::move(res));
  }
  using S=std::array<int,32>;S origin{};for(int j=0;j<cnt;++j)origin[j]=pri[j].start;int coef[6]{};Num tested=0,hit=0;
  std::function<void(int,S)>dfs=[&](int j,S state){if(j==dim-1){
   Num bits=(Num(1)<<R)-1;for(int p=0;p<cnt&&bits;++p)bits&=pri[p].mask[state[p]];tested+=R;
   while(bits){int w=__builtin_ctzll(bits)+1;std::cout<<"candidate "<<job;for(int i=0;i<j;++i)std::cout<<" "<<coef[i];std::cout<<" "<<w<<"\n";++hit;bits&=bits-1;}return;}
   int lo=j==branch?0:-R,hi=j==branch?1:R;for(int e=lo;e<=hi;++e){coef[j]=e;if(j<4||e)dfs(j+1,state);for(int p=0;p<cnt;++p)state[p]=pri[p].step[j][state[p]];}
  };dfs(0,origin);std::cout<<"summary "<<job<<" "<<tested<<" "<<hit<<"\n";
 }return 0;
}

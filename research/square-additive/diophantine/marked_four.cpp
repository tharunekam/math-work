// Sieve marked genus-two Mordell-Weil coefficients, folding their fourth coordinate into one word.
#define main unused_signed_jacobian_main
#include "half_jacobian.cpp"
#undef main
#include <functional>
struct ChartPrime {int p, start;std::array<std::vector<int>,3> next;std::vector<Num> allowed;};
int main(int argc,char**argv){
  if(argc!=4)return 2;int R=std::stoi(argv[1]),number=std::stoi(argv[2]),minnorm=std::stoi(argv[3]);if(R<1||R>62||number<1||number>32)return 2;
  int curveId;
  while(std::cin>>curveId){
    A c(5);for(auto&v:c)std::cin>>v;std::vector<std::pair<A,A>> gen;int branch=-1;
    for(int j=0;j<4;++j){mpq_class x,y;std::cin>>x>>y;A u{-x,1},v;if(y!=0)v={y};else branch=j;gen.push_back({u,v});}
    if(branch!=-1&&branch!=0)return 3; // Python places the sole order-two mark first.
    std::vector<ChartPrime> primes;
    for(int p=31;int(primes.size())<number;++p)if(prime(p)){
      Curve J(p);std::vector<D>g;if(!J.init(c,gen,g))continue;
      D identity={{1},{}};std::vector<D>S={identity};std::map<D,int>ids={{identity,0}};std::vector<std::array<int,4>> step;
      for(unsigned i=0;i<S.size();++i){
        std::array<int,4>a;for(int j=0;j<4;++j){auto d=J.plus(S[i],g[j]);auto [it,newborn]=ids.emplace(d,int(S.size()));if(newborn)S.push_back(d);a[j]=it->second;}step.push_back(a);
      }
      std::vector<bool>ok;int n=0;for(auto&d:S){ok.push_back(J.full.count(d)>0);n+=ok.back();}if(n*5>int(S.size())*3)continue;
      ChartPrime F;F.start=0;F.p=p;
      for(int j=0;j<3;++j){std::vector<int>minus(S.size());for(unsigned i=0;i<S.size();++i){F.next[j].push_back(step[i][j]);minus[step[i][j]]=i;}
        if(j!=branch)for(int z=0;z<R;++z)F.start=minus[F.start];}
      for(unsigned i=0;i<S.size();++i){int at=i;Num m=0;for(int z=0;z<=R;++z){if(ok[at])m|=Num(1)<<z;at=step[at][3];}F.allowed.push_back(m);}
      primes.push_back(std::move(F));std::cout<<"prime "<<curveId<<" "<<p<<" "<<S.size()<<" "<<n<<"\n";
    }
    std::array<int,32> initial{};for(int j=0;j<number;++j)initial[j]=primes[j].start;int coeff[3]{};Num tested=0,hits=0;
    using S=std::array<int,32>;std::function<void(int,S)>visit=[&](int i,S state){
      if(i==3){int s=0,sign=0;for(int j=0;j<3;++j){s+=std::abs(coeff[j]);if(j!=branch&&coeff[j])sign=coeff[j];}
        int low=std::max(0,minnorm+1-s);if(!sign||sign<0)low=std::max(1,low);if(low>R)return;
        Num mask=((Num(1)<<(R+1))-1)&~((Num(1)<<low)-1);tested+=R+1-low;
        for(int j=0;j<number&&mask;++j)mask&=primes[j].allowed[state[j]];
        while(mask){int z=__builtin_ctzll(mask);std::cout<<"candidate "<<curveId;for(int q:coeff)std::cout<<" "<<q;std::cout<<" "<<z<<"\n";mask&=mask-1;++hits;}return;}
      int lo=i==branch?0:-R,hi=i==branch?1:R;for(int e=lo;e<=hi;++e){coeff[i]=e;visit(i+1,state);for(int j=0;j<number;++j)state[j]=primes[j].next[i][state[j]];}
    };visit(0,initial);std::cout<<"summary "<<curveId<<" "<<tested<<" "<<hits<<"\n";
  }
  return 0;
}

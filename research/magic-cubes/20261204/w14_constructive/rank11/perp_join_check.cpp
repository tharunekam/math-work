#define PERP_JOIN_CHECK
#include "perp_join.cpp"
#undef PERP_JOIN_CHECK
int main(int argc,char**argv){
 if(argc!=2)return 1;std::ifstream f(argv[1]);int n;f>>n;std::vector<Pair> rows(n);for(auto& q:rows){mpz_class a,b,c,d;f>>a>>b>>c>>d;q={mpq_class(a,b),mpq_class(c,d)};for(int i=0,v;i<12;i++)f>>v;}Table a;
 for(int p=2000001;;p++)if(p%3==1 && prime(p)&&a.init(p,rows))break;
 for(int k=0;k<401;k++){int i=(991*k+91)%n,j=(617*k+152)%n;if(i==j||!a.good[i])continue;std::array<int,8> u;a.keys(i,j,u);std::cout<<a.p<<' '<<i<<' '<<j;for(int v:u)std::cout<<' '<<v;std::cout<<'\n';}
}

#include "ec_exact.hpp"
#include <fstream>
#include <sstream>
#include <map>
#include <set>
#include <functional>

struct Sampler {
 Curve cv;
 std::set<Z> inputs,found;
 std::vector<std::vector<Point>> M;
 std::vector<Hom> last;
 int radius,bound;
 unsigned long leaves=0,positive=0;
 std::vector<int> v;
 Point start;
 int coset;

 void inspect_x(const Z&N,const Z&D){
  for(int ti=0;ti<4;++ti){
   Z num=N,den=D;
   if(ti){auto&e=cv.e[ti-1];den=N-e*D;num=e*den+cv.k[ti-1]*D;}
   if(num==0||den==0||sgn(num)!=sgn(den))continue;
   den*=cv.d;
   if(!mpz_divisible_p(num.get_mpz_t(),den.get_mpz_t()))continue;
   Z x=num/den;++positive;
   if(inputs.count(x)||found.count(x))continue;
   auto q=point(x,cv);found.insert(x);
   std::cout<<"HIT "<<cv.a<<" "<<cv.b<<" "<<cv.c<<" x "<<x<<" y "<<q.y/cv.d<<" coset "<<coset<<" coeff";
   for(auto n:v)std::cout<<" "<<n;
   std::cout<<" torsion "<<ti<<std::endl;
  }
 }
 void visit_last(const Point&p,int remain,bool choose_half){
  const std::size_t idx=M.size()-1;
  Hom hp;if(!p.infinity)hp=hom(p);
  for(int z=choose_half?0:-remain;z<=remain;z++){
   const Point&q=M[idx][z+radius];v[idx]=z;++leaves;
   if(p.infinity||q.infinity||p.x==q.x){
    auto r=add(p,q,cv);if(!r.infinity)inspect_x(r.x.get_num(),r.x.get_den());continue;
   }
   const auto&hq=last[z+radius];
   Z U=hp.X*hq.Z2,V=hq.X*hp.Z2,H=V-U,S=hq.Y*hp.Z3-hp.Y*hq.Z3,W=hp.Z2*hq.Z2;
   Z H2=H*H,N=S*S-H2*(cv.A*W+U+V),D=W*H2;
   inspect_x(N,D);
  }
 }
 void walk(std::size_t i,const Point&p,int remain,bool choose_half){
  if(i+1==M.size()){visit_last(p,remain,choose_half);return;}
  for(int z=choose_half?0:-remain;z<=remain;z++){
   v[i]=z;Point q=z?add(p,M[i][radius+z],cv):p;
   walk(i+1,q,remain-std::abs(z),choose_half&&z==0);
  }
 }
 void run(std::istream&f,int orig,int extra){
  int k,m;f>>cv.a>>cv.b>>cv.c>>k;
  cv.d=cv.a*cv.b*cv.c;cv.A=cv.a*cv.b+cv.a*cv.c+cv.b*cv.c;cv.B=cv.d*(cv.a+cv.b+cv.c);
  cv.e={-cv.a*cv.b,-cv.a*cv.c,-cv.b*cv.c};for(int i=0;i<3;i++)cv.k[i]=(cv.e[i]-cv.e[(i+1)%3])*(cv.e[i]-cv.e[(i+2)%3]);
  radius=std::max(orig,extra);
  std::vector<Point> seeds{point(0,cv)};
  for(int i=0;i<k;i++){Z x;f>>x;inputs.insert(x);seeds.push_back(point(x,cv));}
  std::vector<Point> starts{{}};f>>m;
  for(int i=0;i<m;i++){
   Q x,y;f>>x>>y;x.canonicalize();y.canonicalize();
   if(y*y!=(x-cv.e[0])*(x-cv.e[1])*(x-cv.e[2]))throw std::runtime_error("unverified half seed");
   starts.push_back({x,y,false});
  }
  if(!f)throw std::runtime_error("invalid input packet");
  for(auto&p:seeds)M.push_back(multiples(p,radius,cv));
  v.resize(M.size());last.resize(2*radius+1);
  for(int i=0;i<=2*radius;i++)if(!M.back()[i].infinity)last[i]=hom(M.back()[i]);
  for(int i=0;i<(int)starts.size();i++){coset=i;walk(0,starts[i],i?extra:orig,i==0);}
  std::cout<<"CURVE "<<cv.a<<" "<<cv.b<<" "<<cv.c<<" input "<<k<<" cosets "<<m<<" radius "<<orig<<"/"<<extra<<" entries "<<leaves<<" positive_with_multiplicity "<<positive<<" new "<<found.size()<<std::endl;
 }
};
int main(int argc,char**argv){
 if(argc!=5)return 2;std::ifstream f(argv[1]);int n=std::stoi(argv[2]),r=std::stoi(argv[3]),h=std::stoi(argv[4]);std::string line;
 for(int i=0;i<n&&std::getline(f,line);i++){std::istringstream row(line);Sampler s;s.run(row,r,h);}
}

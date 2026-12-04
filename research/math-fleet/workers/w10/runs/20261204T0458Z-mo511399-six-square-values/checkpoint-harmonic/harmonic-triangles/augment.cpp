#include "../elliptic-search/ec_exact.hpp"
#include <fstream>
#include <numeric>
#include <set>
#include <string>
struct Chart { long m,n,g,a,b,c; std::set<Z> xs; };
struct Search {
 long area; Curve curve;std::vector<Chart> charts;std::vector<Point> points;std::set<Q> visited;
 unsigned long evals=0,small_den=0;int radius=0,basis=0,maxden=0;
 void probe(Q ch){
    if(ch<=1||ch.get_den()>maxden)return;
    if(!visited.insert(ch).second)return;
    ++small_den;const Z num=ch.get_num(),den=ch.get_den(); long u=den.get_si();
    for(auto&l:charts){if((l.n-l.m)%u)continue;
        Z t=(num*((l.n-l.m)/u)-(l.n+l.m))*l.g;
        long d=2*l.m*l.n*(l.m+l.n);
        if(t<=0||!mpz_divisible_ui_p(t.get_mpz_t(),d))continue;
        Z x=t/d,w=(x*l.a+1)*(x*l.b+1)*(x*l.c+1),y;mpz_sqrt(y.get_mpz_t(),w.get_mpz_t());
        if(y*y!=w)throw std::runtime_error("invalid original witness");l.xs.insert(x);
    }
 }
 void inspect(const Point& p){
    if(p.infinity)return;++evals;auto x=p.x;
    for(int i=0;i<4;++i){ Q t;
       if(i==0)t=x;else {const Z&e=curve.e[i-1];if(x==e)continue;t=e+curve.k[i-1]/(x-e);}
       probe(t/area);
    }
 }
 void walk(const std::vector<std::vector<Point>>& M,int idx,int left,const Point& p,bool first){
    if(idx==(int)M.size()){inspect(p);return;}
    for(int z=first?0:-left;z<=left;++z){
        const Point &v=M[idx][radius+z];
        walk(M,idx+1,left-std::abs(z),z?add(p,v,curve):p,first&&z==0);
    }
 }
 void run(std::istream& in,int nc,int ns,int nr){
    curve.A=0;curve.B=-Z(area)*area;curve.e={Z(0),Z(area),Z(-area)};
    for(int i=0;i<3;++i)curve.k[i]=(curve.e[i]-curve.e[(i+1)%3])*(curve.e[i]-curve.e[(i+2)%3]);
    for(int i=0;i<nc;++i){long m,n;in>>m>>n;long g=std::gcd(m+n,2L);charts.push_back({m,n,g,m*(m+n)/g,2*m*n/g,n*(m+n)/g,{}});maxden=std::max<int>(maxden,n-m);}
    for(int i=0;i<ns;++i){long m,n;in>>m>>n;Z L=Z(m)*n*(Z(n)*n-Z(m)*m),ss,sq=L/area;
      mpz_sqrt(ss.get_mpz_t(),sq.get_mpz_t());if(area*ss*ss!=L)throw std::runtime_error("bad area");
      Q x(Z(area)*n,Z(m)),y(Z(area)*area*ss,Z(m)*m);x.canonicalize();y.canonicalize();
      if(y*y!=x*(x-area)*(x+area))throw std::runtime_error("bad point");points.push_back({x,y,false});
    }
    for(int i=0;i<ns;++i){inspect(points[i]);for(int j=i;j<ns;++j){inspect(add(points[i],points[j],curve));if(i!=j)inspect(add(points[i],neg(points[j]),curve));}}
    basis=std::min(6,std::max(1,nr));radius=nr<3?9:(nr<=4?7:6);
    std::vector<std::vector<Point>> M;for(int i=0;i<basis;++i)M.push_back(multiples(points[i],radius,curve));walk(M,0,radius,{},true);
    for(const auto& l:charts)if(!l.xs.empty()){
        std::cout<<"H "<<l.a<<' '<<l.b<<' '<<l.c<<' '<<l.xs.size();for(auto& x:l.xs)std::cout<<' '<<x;std::cout<<'\n';
    }
 }
};
int main(int argc,char**argv){if(argc!=2)return 2;std::ifstream in(argv[1]);long q,ev=0,small=0;int nc,ns,nr,groups=0;while(in>>q>>nc>>ns>>nr){Search s;s.area=q;s.run(in,nc,ns,nr);ev+=s.evals;small+=s.small_den;++groups;}std::cerr<<"groups "<<groups<<" elliptic_points_inspected_with_multiplicity "<<ev<<" distinct_small_denominator_ratios_per_group "<<small<<'\n';}

#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <vector>
#include <gmpxx.h>

using Q=mpq_class;
using Z=mpz_class;
struct Point { bool infinity=true; Q x=0,y=0; };
Point pt(Q x,Q y){ return {false,x,y}; }
Point neg(const Point& p){ return p.infinity?p:pt(p.x,-p.y); }
std::array<Z,3> roots;
Z cubic,quadratic,linear;
Point sum(const Point& a,const Point& b){
    if(a.infinity)return b;
    if(b.infinity)return a;
    if(a.x==b.x && a.y==-b.y)return {};
    Q s;
    if(a.x==b.x){
        assert(a.y==b.y);
        s=(3*a.x*a.x+2*quadratic*a.x+linear)/(2*a.y);
    } else s=(a.y-b.y)/(a.x-b.x);
    Q x=s*s-quadratic-a.x-b.x;
    return pt(x,-a.y+s*(a.x-x));
}
Z sqrti(const Z& z){
    assert(z>=0 && mpz_perfect_square_p(z.get_mpz_t()));
    Z k;mpz_sqrt(k.get_mpz_t(),z.get_mpz_t());return k;
}
Q sqrtq(const Q& q){return Q(sqrti(q.get_num()),sqrti(q.get_den()));}
Point half(const Point& p){
    assert(!p.infinity);
    Q a=sqrtq(p.x-roots[0]),b=sqrtq(p.x-roots[1]),c=sqrtq(p.x-roots[2]);
    if(a*b*c!=-p.y) a=-a;
    assert(a*b*c==-p.y);
    Q s=a*b+b*c+c*a;
    Point q=pt(p.x+s,-p.y-(a+b+c)*s);
    Point twice=sum(q,q);
    assert(twice.x==p.x && twice.y==p.y);return q;
}
std::set<Z> hits; std::array<Z,3> abc;
void check(const Q& x,int& tested){
    ++tested;
    Q input=x/cubic;
    if(input<=0 || input.get_den()!=1)return;
    Z w=input.get_num();
    if(hits.insert(w).second){
        Z y=sqrti((1+abc[0]*w)*(1+abc[1]*w)*(1+abc[2]*w));
        std::cout<<"hit "<<w<<" "<<y<<"\n";
    }
}
int main(int argc,char**argv){
    assert(argc==2);int radius=std::stoi(argv[1]);
    std::array<Z,3> xs,ys;
    for(auto& a:abc)std::cin>>a;
    for(auto& x:xs)std::cin>>x;
    for(auto& y:ys)std::cin>>y;
    auto a=abc[0],b=abc[1],c=abc[2];
    cubic=a*b*c;quadratic=a*b+a*c+b*c;linear=cubic*(a+b+c);
    roots={-a*b,-a*c,-b*c};
    Point p0=pt(0,cubic), anchor=pt(cubic*xs[2],cubic*ys[2]);
    std::array<Point,4> gens={p0,pt(cubic*xs[0],cubic*ys[0]),
        pt(cubic*xs[1],cubic*ys[1]),half(sum(anchor,neg(p0)))};
    std::array<std::vector<Point>,4> mult;
    for(int j=0;j<4;++j){
        auto& t=mult[j];t.resize(2*radius+1);
        for(int i=1;i<=radius;++i){
            t[radius+i]=sum(t[radius+i-1],gens[j]);
            t[radius-i]=neg(t[radius+i]);
        }
    }
    int tuples=0,finite_coords=0;
    for(int i=-radius;i<=radius;++i)for(int j=-radius+std::abs(i);j<=radius-std::abs(i);++j){
        Point p=sum(mult[0][i+radius],mult[1][j+radius]);
        int left=radius-std::abs(i)-std::abs(j);
        for(int k=-left;k<=left;++k){
            Point q=sum(p,mult[2][k+radius]);int last=left-std::abs(k);
            for(int l=-last;l<=last;++l){
                ++tuples;Point r=sum(q,mult[3][l+radius]);
                if(r.infinity){for(const auto& e:roots)check(Q(e),finite_coords);continue;}
                check(r.x,finite_coords);
                for(int d=0;d<3;++d)if(r.x!=roots[d]){
                    Z e=roots[d],u=roots[(d+1)%3],v=roots[(d+2)%3];
                    check(e+(e-u)*(e-v)/(r.x-e),finite_coords);
                }
            }
        }
    }
    std::cout<<"radius "<<radius<<" tuples "<<tuples<<" finite_coords "<<finite_coords<<" distinct_integral_positive "<<hits.size()<<"\n";
}

#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using Z=mpz_class;
using Q=mpq_class;
struct Point { Q x=0,y=0; bool infinity=true; };
struct Hom { Z X,Y,Z2,Z3; };
struct Curve { Z a,b,c,d,A,B; std::array<Z,3> e,k; };

static Point neg(const Point&p){return {p.x,-p.y,p.infinity};}
static Point add(const Point&p,const Point&q,const Curve&cv) {
    if(p.infinity) return q;
    if(q.infinity) return p;
    Q m;
    if(p.x==q.x){
        if(p.y+q.y==0) return {};
        m=(3*p.x*p.x+2*cv.A*p.x+cv.B)/(2*p.y);
    } else {m=(q.y-p.y)/(q.x-p.x);}
    Q x=m*m-cv.A-p.x-q.x;
    return {x,m*(p.x-x)-p.y,false};
}
static Hom hom(const Point&p) {
    Z den=p.x.get_den(),s;
    mpz_sqrt(s.get_mpz_t(),den.get_mpz_t());
    if (s*s!=den || s*den!=p.y.get_den()) throw std::runtime_error("bad projective denominator");
    return {p.x.get_num(),p.y.get_num(),den,s*den};
}
static Point point(const Z&x,const Curve&cv) {
    Z sq=(cv.a*x+1)*(cv.b*x+1)*(cv.c*x+1),y;
    mpz_sqrt(y.get_mpz_t(),sq.get_mpz_t());
    if(y*y!=sq) throw std::runtime_error("incorrect input");
    return {x*cv.d,y*cv.d,false};
}
static std::vector<Point> multiples(const Point&p,int n,const Curve&cv) {
    std::vector<Point> m(2*n+1);
    for(int k=1;k<=n;k++) {m[n+k]=add(m[n+k-1],p,cv);m[n-k]=neg(m[n+k]);}
    return m;
}
struct Stats { unsigned long vectors=0, candidates=0, integral=0, fresh=0; };
static void inspect(const Z&N,const Z&D, const Curve&cv,const std::array<Z,6>&known,Stats&stat,int a,int b,int c){
    for(int ti=0;ti<4;ti++){
        Z n,d;
        if(ti==0){n=N;d=D;}
        else {const Z&e=cv.e[ti-1];d=N-e*D;n=e*d+cv.k[ti-1]*D;}
        stat.candidates++;
        if(n==0||d==0||mpz_sgn(n.get_mpz_t())!=mpz_sgn(d.get_mpz_t()))continue;
        d*=cv.d;
        if(!mpz_divisible_p(n.get_mpz_t(),d.get_mpz_t()))continue;
        Z x=n/d;stat.integral++;
        if(std::find(known.begin(),known.end(),x)!=known.end())continue;
        Point p=point(x,cv);stat.fresh++;
        std::cout<<"FOUND "<<cv.a<<' '<<cv.b<<' '<<cv.c<<' '<<x<<' '<<(p.y/cv.d)<<" coeff "<<a<<' '<<b<<' '<<c<<" T"<<ti<<std::endl;
    }
}
static void curve_search(const Z&t,const Z&s,int n) {
    Curve cv;cv.a=1;cv.b=12*t+7;cv.c=12*t*t+19*t+8;cv.d=cv.a*cv.b*cv.c;
    cv.A=cv.a*cv.b+cv.a*cv.c+cv.b*cv.c;cv.B=cv.d*(cv.a+cv.b+cv.c);
    cv.e={-cv.a*cv.b,-cv.a*cv.c,-cv.b*cv.c};
    for(int i=0;i<3;i++)cv.k[i]=(cv.e[i]-cv.e[(i+1)%3])*(cv.e[i]-cv.e[(i+2)%3]);
    std::array<Z,6> xs{0,t,(21*t+13-3*s)/2,4*t+1,(21*t+13+3*s)/2,(16*t*t+20*t+5)*(144*t*t*t+276*t*t+157*t+24)};
    for(auto x:xs) (void)point(x,cv);
    auto m0=multiples(point(xs[0],cv),n,cv),m1=multiples(point(xs[2],cv),n,cv),m2=multiples(point(xs[3],cv),n,cv);
    std::vector<Hom> h2(2*n+1);
    for(int k=-n;k<=n;k++)if(!m2[n+k].infinity)h2[n+k]=hom(m2[n+k]);
    Stats stat;
    for(int a=0;a<=n;a++)for(int b=-(n-a);b<=n-a;b++){
        if(a==0&&b<0)continue;
        Point p=add(m0[n+a],m1[n+b],cv);Hom hp;
        if(!p.infinity)hp=hom(p);
        const int rad=n-a-std::abs(b);
        for(int c=-rad;c<=rad;c++) {
            if(a==0&&b==0&&c<=0)continue;
            ++stat.vectors;
            const Point&q=m2[n+c];
            if(p.infinity||q.infinity||p.x==q.x){
                Point r=add(p,q,cv);
                if(!r.infinity)inspect(r.x.get_num(),r.x.get_den(),cv,xs,stat,a,b,c);
                continue;
            }
            const Hom&hq=h2[n+c];
            Z x1=hp.X*hq.Z2,x2=hq.X*hp.Z2,H=x2-x1,R=hq.Y*hp.Z3-hp.Y*hq.Z3;
            Z H2=H*H,W=hp.Z2*hq.Z2,N=R*R-H2*(cv.A*W+x1+x2),D=W*H2;
            inspect(N,D,cv,xs,stat,a,b,c);
        }
    }
    std::cout<<"t "<<t<<" s "<<s<<" radius "<<n<<" vectors "<<stat.vectors<<" torsion_candidates "<<stat.candidates<<" positive_known_hits "<<stat.integral-stat.fresh<<" new "<<stat.fresh<<std::endl;
}
int main(int argc,char**argv) {
    if(argc!=3)throw std::runtime_error("usage: lattice count radius");
    int count=std::stoi(argv[1]),n=std::stoi(argv[2]);
    std::vector<std::pair<Z,Z>> v;
    for(auto [u0,s0]:std::vector<std::pair<int,int>>{{1,1},{10,2},{34,6},{109,19}}){
        Z u=u0,s=s0;
        for(int k=0;k<2*count+3;k++) {
            if(u>23 && (u-23)%33==0)v.emplace_back((u-23)/33,s);
            Z uu=23*u+132*s,ss=4*u+23*s;u=uu;s=ss;
        }
    }
    std::sort(v.begin(),v.end());
    for(int j=0;j<count;j++)curve_search(v.at(j).first,v.at(j).second,n);
}

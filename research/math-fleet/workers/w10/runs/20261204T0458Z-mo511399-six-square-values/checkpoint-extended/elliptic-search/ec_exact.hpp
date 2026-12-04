#pragma once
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
template<class Known>
static void inspect(const Z&N,const Z&D, const Curve&cv,const Known&known,Stats&stat,int a,int b,int c){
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

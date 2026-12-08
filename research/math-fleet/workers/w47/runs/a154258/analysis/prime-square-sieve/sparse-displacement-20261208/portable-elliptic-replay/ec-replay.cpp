// Affine Atkin--Morain certificate replay over Z/nZ. Every finite nonvertical
// denominator must be a unit, so the calculation reduces at every prime factor.
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
using Integer = mpz_class;
struct Point { bool infinity; Integer x, y; };
struct Curve {
    Integer n, a, b;
    unsigned long long operations = 0;
    Integer reduce(const Integer& x) const {
        Integer r; mpz_mod(r.get_mpz_t(), x.get_mpz_t(), n.get_mpz_t()); return r;
    }
    void check(const Point& p) const {
        if (!p.infinity && reduce(p.y*p.y-p.x*p.x*p.x-a*p.x-b)!=0)
            throw std::runtime_error("point off curve");
    }
    Point add(const Point& p, const Point& q) {
        ++operations;
        if (p.infinity) return q;
        if (q.infinity) return p;
        Integer d, z;
        if (p.x == q.x) {
            if (reduce(p.y+q.y)==0) return {true,0,0};
            if (p.y!=q.y) throw std::runtime_error("mixed vertical cases");
            z=3*p.x*p.x+a; d=2*p.y;
        } else { z=q.y-p.y; d=q.x-p.x; }
        Integer inv;
        if (!mpz_invert(inv.get_mpz_t(),d.get_mpz_t(),n.get_mpz_t()))
            throw std::runtime_error("nonunit denominator");
        Integer slope=reduce(z*inv), x=reduce(slope*slope-p.x-q.x);
        return {false,x,reduce(slope*(p.x-x)-p.y)};
    }
    Point mul(const Integer& k, const Point& p) {
        if(k<=0) throw std::runtime_error("invalid multiplier");
        Point accum{true,0,0};
        for(long i=mpz_sizeinbase(k.get_mpz_t(),2)-1;i>=0;--i) {
            accum=add(accum,accum);
            if(mpz_tstbit(k.get_mpz_t(),i)) accum=add(accum,p);
        }
        check(accum); return accum;
    }
};
int main() {
    try {
        std::string format;
        while (std::cin>>format) {
            Integer n,q,a,b,x,y,s=1,t;
            if (format=="R") {
                if (!(std::cin>>n>>t>>s>>a>>x>>y)) throw std::runtime_error("short raw row");
                Integer order=n+1-t;
                if(n<=2||s<1||order%s!=0||t*t>=4*n) throw std::runtime_error("invalid raw trace");
                q=order/s; b=y*y-x*x*x-a*x;
            } else if(format=="N") {
                if (!(std::cin>>n>>q>>a>>b>>x>>y)) throw std::runtime_error("short normalized row");
            } else throw std::runtime_error("unknown row");
            if(n<=2||q<=1||q>=n)throw std::runtime_error("invalid size");
            Curve c{n,a,b};
            c.a=c.reduce(a);c.b=c.reduce(b);
            Integer disc=6*(4*c.a*c.a*c.a+27*c.b*c.b);
            if(gcd(disc,n)!=1) throw std::runtime_error("singular reduction");
            Integer u=q-1, v=u*u, h=v+n;
            if(v<=n||h*h<=4*(u+2)*(u+2)*n) throw std::runtime_error("insufficient Hasse bound");
            Point p{false,c.reduce(x),c.reduce(y)};
            c.check(p);
            if(format=="R")p=c.mul(s,p);
            if(p.infinity||!c.mul(q,p).infinity) throw std::runtime_error("point order");
            std::cout<<n<<' '<<q<<' '<<c.a<<' '<<c.b<<' '<<p.x<<' '<<p.y<<' '<<c.operations<<'\n';
        }
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
    return 0;
}

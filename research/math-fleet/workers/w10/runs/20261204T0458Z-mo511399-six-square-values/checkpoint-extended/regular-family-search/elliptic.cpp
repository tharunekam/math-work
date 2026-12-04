#include <gmpxx.h>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Z=mpz_class;
using Q=mpq_class;
struct Point { Q x{0}, y{0}; bool infinity{true}; };
struct Search {
    Z a,b,c,d,A,B;
    std::array<Z,3> roots,constants;
    std::set<Z> witnesses;
    std::vector<Point> generators;
    unsigned long combinations=0;

    Search(Z a0, Z b0, Z c0): a(a0),b(b0),c(c0),d(a*b*c),A(a*b+a*c+b*c),B(d*(a+b+c)),
        roots{-a*b,-a*c,-b*c} {
        for(unsigned i=0;i<3;++i)
            constants[i]=(roots[i]-roots[(i+1)%3])*(roots[i]-roots[(i+2)%3]);
    }
    Point point(const Z& x) const {
        Z v=(a*x+1)*(b*x+1)*(c*x+1), y;
        mpz_sqrt(y.get_mpz_t(),v.get_mpz_t());
        if(y*y!=v) throw std::runtime_error("Invalid witness");
        return {Q(x*d),Q(y*d),false};
    }
    Point rational_point(const Q& x) const {
        Q square=(a*x+1)*(b*x+1)*(c*x+1);
        Z num,den;
        if(square<0)throw std::runtime_error("Invalid rational witness sign");
        mpz_sqrt(num.get_mpz_t(),square.get_num().get_mpz_t());
        mpz_sqrt(den.get_mpz_t(),square.get_den().get_mpz_t());
        Q y(num,den);
        if(y*y!=square)throw std::runtime_error("Invalid rational witness");
        return {x*d,y*d,false};
    }
    Point add(const Point&p,const Point&q) const {
        if (p.infinity) return q;
        if (q.infinity) return p;
        Q m;
        if (p.x==q.x) {
            if (p.y==-q.y) return {};
            m=(3*p.x*p.x+2*A*p.x+B)/(2*p.y);
        } else m=(q.y-p.y)/(q.x-p.x);
        Q x=m*m-A-p.x-q.x;
        return {x,m*(p.x-x)-p.y,false};
    }
    void test(const Z& n,const Z& h) {
        if (h==0 || (n>0)!=(h>0) || n==0) return;
        // n/h is the scaled X-coordinate; x=X/d must be integral.
        Z divisor=h*d;
        if (!mpz_divisible_p(n.get_mpz_t(),divisor.get_mpz_t())) return;
        Z x=n/divisor;
        if (witnesses.emplace(x).second) (void)point(x);
    }
    void inspect(const Point&p) {
        ++combinations;
        if(p.infinity)return;
        const Z& n=p.x.get_num();
        const Z& h=p.x.get_den();
        test(n,h);
        for(unsigned i=0;i<3;++i) {
            Z den=n-roots[i]*h;
            test(roots[i]*den+constants[i]*h,den);
        }
    }
    void explore(unsigned i,int left,Point p,bool nonzero) {
        if(i==generators.size()) {if(nonzero)inspect(p);return;}
        explore(i+1,left,p,nonzero);
        Point pos=p,neg=p, step=generators[i], back={step.x,-step.y,false};
        for(int j=1;j<=left;++j) {
            pos=add(pos,step); explore(i+1,left-j,pos,true);
            if(nonzero){neg=add(neg,back); explore(i+1,left-j,neg,true);}
        }
    }
};
int main() {
    std::string family,k; unsigned long n,g; int radius; Z a,b,c;
    while(std::cin>>family>>k>>a>>b>>c>>radius>>n){
        Search s(a,b,c);
        while(n--){Z x; std::cin>>x;s.witnesses.insert(x);(void)s.point(x);}
        std::cin>>g;
        while(g--){Q x;std::cin>>x;x.canonicalize();s.generators.push_back(s.rational_point(x));}
        s.explore(0,radius,{},false);
        std::cout<<family<<" "<<k<<" "<<radius<<" "<<s.combinations<<" "<<s.witnesses.size();
        for(const auto& x:s.witnesses) std::cout<<" "<<x;
        std::cout<<std::endl;
    }
}

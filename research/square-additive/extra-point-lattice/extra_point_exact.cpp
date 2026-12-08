// Recompute each modular survivor by the exact rational chord law.
#include <array>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>

using Q=mpq_class;
struct Point { bool finite=false; Q x,y; };

Q rational(const mpz_class& a,const mpz_class& b) { Q q(a,b);q.canonicalize();return q; }
Point negative(const Point& p) { return p.finite ? Point{true,p.x,-p.y} : Point{}; }
bool square(const Q& u) {
    return u>=0 && mpz_perfect_square_p(u.get_num_mpz_t()) && mpz_perfect_square_p(u.get_den_mpz_t());
}

class Curve {
    Q quadratic,linear;
public:
    Curve(Q d,Q z):quadratic(d+z),linear(d*z) {}
    Point add(const Point& a,const Point& b) const {
        if(!a.finite) return b;
        if(!b.finite) return a;
        Q slope;
        if(a.x==b.x) {
            if(a.y!=b.y || a.y==0) return {};
            slope=(3*a.x*a.x+2*quadratic*a.x+linear)/(2*a.y);
        } else {
            slope=(b.y-a.y)/(b.x-a.x);
        }
        Q x=slope*slope-quadratic-a.x-b.x;
        return {true,x,slope*(a.x-x)-a.y};
    }
    std::vector<Point> bases(const std::vector<Point>& pts,int bound) const {
        std::vector<Point> list(1);
        for(int j=0;j<4;++j) {
            std::vector<Point> multiples(2*bound+1),next;
            for(int k=1;k<=bound;++k) {
                multiples[bound+k]=add(multiples[bound+k-1],pts[j]);
                multiples[bound-k]=negative(multiples[bound+k]);
            }
            next.reserve(list.size()*multiples.size());
            for(const auto& old:list) for(const auto& m:multiples) next.push_back(add(old,m));
            list.swap(next);
        }
        return list;
    }
};

Point signedTerm(const std::vector<Point>& pts,int t) {
    if(t==0) return {};
    return t<0 ? negative(pts[-t-1]) : pts[t-1];
}

int main(int argc,char** argv) {
    if(argc!=2)return 2;
    std::ifstream inputs(argv[1]);
    int chart,gap,count;
    mpz_class A,B,U,V,W,Z;
    while(inputs>>chart>>gap>>A>>B>>U>>V>>W>>Z>>count) {
        const Q third=rational(A,B*B),fourth=rational(U,V*V),fifth=rational(W,Z*Z);
        Curve curve(gap,third);
        std::vector<Point> points;
        for(int i=0;i<count;++i) {
            mpz_class n,q,j,k;
            if(!(inputs>>n>>q>>j>>k)) return 3;
            Q x=rational(n*n,q*q),y=rational(n*j*k,q*q*q*B);
            if(y*y!=x*(x+gap)*(x+third)) return 4;
            if(i<4 && (!square(x+fourth)||!square(x+fifth))) return 5;
            points.push_back({true,x,y});
        }
        std::array<std::vector<Point>,3> base;
        for(int b=0;b<=2;++b) base[b]=curve.bases(points,b);
        std::map<std::tuple<int,int,int>,Point> mixed;
        std::map<Q,int> newCoordinates;
        std::uint64_t survivors=0,inf=0,old=0,falsePositives=0,full=0,near=0;
        std::string line;
        bool gotSummary=false;
        while(std::getline(std::cin,line)) {
            std::istringstream ls(line);
            std::string type;int id;
            if(!(ls>>type>>id) || id!=chart) return 6;
            if(type=="chart") {
                unsigned long long raw,c,prime;
                if(!(ls>>raw)) return 7;
                while(ls>>prime>>c) {}
                if(c!=survivors) return 8;
                std::cout<<"chart "<<id<<' '<<raw<<' '<<survivors<<' '<<inf<<' '<<old
                         <<' '<<falsePositives<<' '<<near<<' '<<full<<' '<<newCoordinates.size()<<'\n';
                gotSummary=true;
                break;
            }
            int a,b,c,bound,code;
            if(type!="candidate" || !(ls>>a>>b>>c>>bound>>code)) return 9;
            ++survivors;
            auto key=std::make_tuple(a,b,c);
            if(mixed.find(key)==mixed.end()) {
                mixed[key]=curve.add(curve.add(signedTerm(points,a),signedTerm(points,b)),signedTerm(points,c));
            }
            auto pt=curve.add(mixed[key],base.at(bound).at(code));
            if(!pt.finite) {++inf;continue;}
            bool known=false;
            for(int i=0;i<4;++i) if(points[i].x==pt.x)known=true;
            if(known) {++old;continue;}
            auto found=newCoordinates.find(pt.x);
            int matching;
            if(found!=newCoordinates.end()) matching=found->second;
            else {
                if(pt.y*pt.y!=pt.x*(pt.x+gap)*(pt.x+third)) return 10;
                matching=square(pt.x)+square(pt.x+gap)+square(pt.x+third)+square(pt.x+fourth)+square(pt.x+fifth);
                newCoordinates[pt.x]=matching;
                if(matching>=4) std::cout<<(matching==5 ? "full " : "near ")<<id<<' '<<pt.x<<' '
                    <<a<<' '<<b<<' '<<c<<' '<<bound<<' '<<code<<'\n';
            }
            if(matching==5) ++full;
            else if(matching==4) ++near;
            else ++falsePositives;
        }
        if(!gotSummary) return 11;
    }
    std::string tail;
    if(std::getline(std::cin,tail)) return 12;
}

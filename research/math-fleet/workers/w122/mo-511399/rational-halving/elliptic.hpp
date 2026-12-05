#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Z = mpz_class;
using Q = mpq_class;
struct Point {
    bool finite=false;
    Q x=0, y=0;
    Point()=default;
    Point(const Q& u,const Q& v):finite(true),x(u),y(v){}
    bool operator==(const Point&) const = default;
};
Point neg(const Point& p) {return p.finite?Point(p.x,-p.y):p;}
bool root(const Q& a, Q& r) {
    if(a<0 || !mpz_perfect_square_p(a.get_num_mpz_t()) || !mpz_perfect_square_p(a.get_den_mpz_t()))return false;
    r=Q(sqrt(a.get_num()),sqrt(a.get_den()));return true;
}
struct Curve {
    std::array<Q,3> e;
    Q A,B;
    Curve(Z a,Z b,Z c):e{Q(-a*b),Q(-a*c),Q(-b*c)},A(-e[0]-e[1]-e[2]),B(e[0]*e[1]+e[1]*e[2]+e[0]*e[2]){}
    Point add(const Point& p,const Point& q) const {
        if(!p.finite)return q;if(!q.finite)return p;
        Q m;
        if(p.x==q.x){
            if(p.y==-q.y)return {};
            m=(3*p.x*p.x+2*A*p.x+B)/(2*p.y);
        }else m=(q.y-p.y)/(q.x-p.x);
        Q x=m*m-A-p.x-q.x;
        return {x,m*(p.x-x)-p.y};
    }
    bool valid(const Point& p) const {
        return !p.finite || p.y*p.y==(p.x-e[0])*(p.x-e[1])*(p.x-e[2]);
    }
    bool half(const Point& p,Point& h) const {
        if(!p.finite)return false;
        std::array<Q,3> r;
        for(int i=0;i<3;++i)if(!root(p.x-e[i],r[i]))return false;
        if(r[0]*r[1]*r[2]!=-p.y)r[2]=-r[2];
        assert(r[0]*r[1]*r[2]==-p.y);
        Q term=r[0]*r[1]+r[1]*r[2]+r[0]*r[2];
        h={p.x+term,-p.y-(r[0]+r[1]+r[2])*term};
        assert(valid(h) && add(h,h)==p);return true;
    }
    bool refine(Point& p,Point& q) const {
        for(int mask: {1,2,3}){
            Point S=mask==1?p:(mask==2?q:add(p,q));
            for(int i=-1;i<3;++i){
                Point V=i<0?S:add(S,Point(e[i],0)), h;
                if(V.finite && V.y!=0 && half(V,h)){
                    if(mask==2)q=h;else p=h;
                    return true;
                }
            }
        }return false;
    }
    std::vector<Point> multiples(const Point& p,int radius) const {
        std::vector<Point> out(radius+1);
        for(int i=1;i<=radius;++i)out[i]=add(out[i-1],p);
        return out;
    }
};

#pragma once
// Good-prime images on y^2=x(x+left)(x+right) and residue masks for five square conditions.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using Word=std::uint64_t;
struct Point{int x,y;};
struct Fibre {
    int p,left,right,quadratic,linear,a,b,words,bound;
    std::vector<int> inv,ids;
    std::vector<Point> pts;
    std::array<std::vector<int>,3> multiples;
    std::array<std::vector<Word>,2> masks;
    int mod(int v)const{int r=v%p;return r<0?r+p:r;}
    int id(Point z)const{return z.x<0?0:ids[z.x*p+z.y];}
    Point add(Point u,Point v)const{
        if(u.x<0)return v;if(v.x<0)return u;
        if(u.x==v.x&&mod(u.y+v.y)==0)return {-1,0};
        int slope;
        if(u.x==v.x)slope=mod(mod(3*u.x*u.x+2*quadratic*u.x+linear)*inv[mod(2*u.y)]);
        else slope=mod(mod(v.y-u.y)*inv[mod(v.x-u.x)]);
        int z=mod(slope*slope-quadratic-u.x-v.x);return {z,mod(slope*(u.x-z)-u.y)};
    }
    Fibre(int p_,int l_,int r_,int aa,int bb,std::array<Point,3> bases,int B,Point shift):p(p_),left(l_),right(r_),quadratic((l_+r_)%p_),linear(l_*r_%p_),a(aa),b(bb),words((2*B+64)/64),bound(B),inv(p),ids(p*p,-1){
        inv[1]=1;for(int i=2;i<p;++i)inv[i]=p-p/i*inv[p%i]%p;
        pts.push_back({-1,0});std::vector<std::vector<int>> roots(p);
        for(int y=0;y<p;++y)roots[y*y%p].push_back(y);
        for(int x=0;x<p;++x){
            int v=x*((x+left)%p)%p*((x+right)%p)%p;
            for(int y:roots[v]){ids[x*p+y]=pts.size();pts.push_back({x,y});}
        }
        for(int g=0;g<3;++g){
            if(id(bases[g])<0)std::abort();auto& mul=multiples[g];mul.resize(2*B+1);
            Point z={-1,0};
            for(int j=0;j<=B;++j){
                mul[B+j]=id(z);mul[B-j]=id({z.x,mod(-z.y)});z=add(z,bases[g]);
            }
        }
        if(shift.x>=0){if(id(shift)<0)std::abort();for(int& n:multiples[0])n=id(add(pts[n],shift));}
        std::array<std::vector<char>,2> test;
        for(auto& v:test)v.resize(pts.size());
        for(unsigned i=0;i<pts.size();++i){
            const int x=pts[i].x;
            for(int sign=0;sign<2;++sign){
                if(x<0||(sign&&x==0)){test[sign][i]=true;continue;}
                const int t=sign?linear*inv[x]%p:x;
                test[sign][i]=!roots[t].empty()&&!roots[(t+left)%p].empty()&&!roots[(t+right)%p].empty()
                    &&!roots[(t+a)%p].empty()&&!roots[(t+b)%p].empty();
            }
        }
        for(auto& v:masks)v.resize(pts.size()*words);
        for(unsigned s=0;s<pts.size();++s){
            Point value=add(pts[s],pts[multiples[2][0]]);
            for(int j=0;j<=2*B;++j){
                int index=id(value);
                for(int sign=0;sign<2;++sign)if(test[sign][index])masks[sign][s*words+j/64]|=Word(1)<<(j%64);
                value=add(value,bases[2]);
            }
        }
    }
};

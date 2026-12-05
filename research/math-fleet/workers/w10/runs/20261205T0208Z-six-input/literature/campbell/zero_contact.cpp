// Exhaust all positive sixth inputs and all slopes for first five <= X in rho=0 chart.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using I=__int128_t;
using L=long long;
using U=unsigned long long;
I root(I n) {
    if(n<0)throw std::runtime_error("square root of negative");
    I f=static_cast<I>(std::sqrt(static_cast<long double>(n)));
    while((f+1)*(f+1)<=n)++f;
    while(f*f>n)--f;
    return f;
}
std::string number(I v) {
    if(!v)return "0";
    if(v<0)return "-"+number(-v);
    std::string s;
    while(v){s.push_back('0'+(int)(v%10));v/=10;}
    std::reverse(s.begin(),s.end());return s;
}
struct Totals{U five=0,slots=0,ratios=0,sumInteger=0,integrals=0,split=0,rep=0;};
I poly(I z,I a,I b,I c){return ((z-a)*z+b)*z-c;}
void solve(const std::array<L,5>& xs, Totals& st) {
    L e[6]={1};for(auto x:xs)for(int j=5;j>0;j--)e[j]+=x*e[j-1];
    ++st.five;
    for(L t=xs[4]+1;t<16*e[1];++t){
        ++st.slots;
        L p2=-64*(e[1]+t);
        L p1=16*(4*(e[2]+t*e[1])-(e[1]+t)*(e[1]+t));
        L p0=-64*(e[3]+t*e[2])-p2*p1/128;
        L E=(16384*(e[4]+t*e[3])-p1*p1-2*p2*p0)/256;
        if(!E|| (p0<0)!=(E<0)||std::abs(2*p0)<6*std::abs(E))continue;
        ++st.ratios;if(2*p0%E)continue;
        ++st.sumInteger;I A=2*p0/E;
        I K0=I(p0)*p0-16384*I(t)*e[5],K1=2*I(p0)*p1+16384*(e[5]+I(t)*e[4]),F0=I(E)*E;
        I fb=K0+2*I(E)*p1,fc=K1+2*I(E)*p2;
        if(fb<=0||fc<=0||fb%F0||fc%F0)continue;
        ++st.integrals;I B=fb/F0,C=fc/F0,disc=A*A-3*B;
        if(disc<0)continue;
        I low=1,hi=(A-root(disc)+2)/3;
        if(hi<low||poly(hi,A,B,C)<0||poly(low,A,B,C)>0)continue;
        while(low<hi){I m=(low+hi)/2;if(poly(m,A,B,C)<0)low=m+1;else hi=m;}
        I a=low;if(poly(a,A,B,C)!=0||C%a)continue;
        I h=A-a,p=C/a,q=h*h-4*p;if(q<0)continue;
        I z=root(q);if(z*z!=q||(h-z)%2)continue;
        I b=(h-z)/2,c=(h+z)/2;if(a<=0||b<=0||c<=0)continue;
        if(a==b||b==c||a==c){++st.rep;continue;}
        I marks[6]={xs[0],xs[1],xs[2],xs[3],xs[4],t};
        for(I x:marks){I y=(1+a*x)*(1+b*x)*(1+c*x),r=root(y);if(r*r!=y)throw std::runtime_error("bad split");}
        ++st.split;
        std::cout<<"{\"A\":[\""<<number(a)<<"\",\""<<number(b)<<"\",\""<<number(c)<<"\"],\"xs\":[";
        for(int i=0;i<6;i++)std::cout<<(i?",":"")<<number(marks[i]);
        std::cout<<"]}\n";
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    int X=std::stoi(argv[1]);
    if(X<5||X>48)return 2;
    Totals st;for(int a=1;a<=X;a++)for(int b=a+1;b<=X;b++)for(int c=b+1;c<=X;c++)for(int d=c+1;d<=X;d++)for(int e=d+1;e<=X;e++)solve({a,b,c,d,e},st);
    std::cout<<"{\"X\":"<<X<<",\"quintets\":"<<st.five<<",\"sixthTrials\":"<<st.slots<<",\"ratio\":"<<st.ratios<<",\"integralSum\":"<<st.sumInteger<<",\"integralSymmetric\":"<<st.integrals<<",\"integralDistinct\":"<<st.split<<",\"repeated\":"<<st.rep<<"}\n";
}

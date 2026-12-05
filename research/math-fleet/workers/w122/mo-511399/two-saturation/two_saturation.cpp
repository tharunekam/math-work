#include "elliptic.hpp"
#include <functional>
#include <string>

using FiniteKey=std::pair<Q,Q>;
std::vector<Point> torsion(const Curve& E){
    std::vector<Point> all{Point()};std::set<FiniteKey> seen;
    auto put=[&](const Point& p){if(p.finite && seen.emplace(p.x,p.y).second)all.push_back(p);};
    for(Q e:E.e)put(Point(e,0));
    for(std::size_t i=1;i<all.size();++i){
        Point v=all[i],h;if(!E.half(v,h))continue;
        put(h);for(Q e:E.e)put(E.add(h,Point(e,0)));
    }
    return all;
}
void point(const Point& h){
    if(!h.finite)std::cout<<"null";else std::cout<<"[\""<<h.x<<"\",\""<<h.y<<"\"]";
}
int main(int argc,char** argv){
    if(argc!=2)return 2;int R=std::atoi(argv[1]);Z a,b,c;int n;
    while(std::cin>>a>>b>>c>>n){
        Curve E(a,b,c);std::vector<Point> seeds(n);for(auto& P:seeds){Q x,y;std::cin>>x>>y;x.canonicalize();y.canonicalize();P={x,y};assert(E.valid(P));}
        auto ts=torsion(E);std::vector<int> reps;std::set<FiniteKey> cosets;bool have_infinity=false;
        for(std::size_t i=0;i<ts.size();++i){
            Point r=ts[i];if(r.finite?cosets.contains({r.x,r.y}):have_infinity)continue;
            reps.push_back(i);
            for(Point t:ts){Point v=E.add(r,E.add(t,t));if(v.finite)cosets.emplace(v.x,v.y);else have_infinity=true;}
        }
        assert(reps.size()==4);
        std::map<Q,std::pair<std::vector<int>,int>> words;std::vector<int> w(n);
        auto capture=[&](Point p){
            for(std::size_t k=0;k<ts.size();++k){Point z=E.add(p,ts[k]);if(z.finite)words.try_emplace(z.x,w,k);}
        };
        std::function<void(int,int,bool,Point)> gen;
        gen=[&](int i,int rem,bool active,Point p){
            if(i==n || rem==0){capture(p);return;}
            w[i]=0;gen(i+1,rem,active,p);Point q;
            for(int k=1;k<=rem;++k){q=E.add(q,seeds[i]);w[i]=k;gen(i+1,rem-k,true,E.add(p,q));if(active){w[i]=-k;gen(i+1,rem-k,true,E.add(p,neg(q)));}}
            w[i]=0;
        };
        gen(0,R,false,Point());
        std::vector<Point> sums(1U<<n);
        for(unsigned code=1;code<sums.size();++code){
            unsigned bit=__builtin_ctz(code);sums[code]=E.add(sums[code^(1U<<bit)],seeds[bit]);}
        unsigned possible=0,found=0,unresolved=0;
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],[";
        for(std::size_t i=0;i<ts.size();++i){if(i)std::cout<<",";point(ts[i]);}
        std::cout<<"],[";for(std::size_t i=0;i<reps.size();++i){if(i)std::cout<<",";std::cout<<reps[i];}
        std::cout<<"],[";bool comma=false;
        for(unsigned code=1;code<sums.size();++code)for(int k:reps){
            Point S=E.add(sums[code],ts[k]),h;
            if(!S.finite){if(comma)std::cout<<",";comma=true;std::cout<<"["<<code<<","<<k<<",null,[],-1]";++possible;++found;continue;}
            if(!E.half(S,h))continue;
            ++possible;if(comma)std::cout<<",";comma=true;std::cout<<"["<<code<<","<<k<<",";point(h);
            auto it=words.find(h.x);if(it==words.end()){++unresolved;std::cout<<",null,-1]";}else{
                ++found;std::cout<<",[";const auto& [coeff,t]=it->second;
                for(std::size_t i=0;i<coeff.size();++i){if(i)std::cout<<",";std::cout<<coeff[i];}std::cout<<"],"<<t<<"]";}
        }
        std::cout<<"],"<<unresolved<<"]\n";std::cout.flush();if(!std::cout)return 3;
    }
}

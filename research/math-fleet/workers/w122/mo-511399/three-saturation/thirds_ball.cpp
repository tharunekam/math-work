#include "elliptic.hpp"
#include <functional>
#include "new_origins.hpp"

int main(int argc,char** argv) {
    if(argc<3 || argc>5)return 2;
    bool wantOrigins=argc>=4 && std::string(argv[3])!="none";
    std::ofstream origins;if(wantOrigins)origins.open(argv[3]);
    int R=std::atoi(argv[1]),K=std::atoi(argv[2]),N;
    Z a,b,c;
    while(std::cin>>a>>b>>c>>N){
        Curve E(a,b,c);Z D=a*b*c;
        std::vector<Point> seeds;
        for(int i=0;i<N;++i){
            Q x,y;std::cin>>x>>y;x.canonicalize();y.canonicalize();if(argc==5)seeds.emplace_back(x,y);else seeds.emplace_back(Q(D*x),Q(D*y));
            assert(E.valid(seeds.back()));
        }
        int prime=0;std::set<int> original;
        if(argc==5){int k,u;std::cin>>prime>>k;for(int i=0;i<k;++i){std::cin>>u;original.insert(u);}}
        std::vector<Point> frontier;
        std::set<Q> seen;
        std::map<Q,int> depths;
        std::map<Z,std::pair<Z,int>> marks;
        auto insert=[&](std::vector<Point>& dest,const Point& p,int d){
            if(!p.finite || !seen.insert(p.x).second)return;
            if(wantOrigins){
                bool outside=false;
                if(prime && mpz_fdiv_ui(p.x.get_den_mpz_t(),prime)!=0){
                    Z den=p.x.get_den(), inv;Z m=prime;mpz_invert(inv.get_mpz_t(),den.get_mpz_t(),m.get_mpz_t());
                    Z raw=p.x.get_num()*inv;outside=!original.contains(mpz_fdiv_ui(raw.get_mpz_t(),prime));
                }
                depths[p.x]=d||outside;
            }
            Point h=p.y<0?neg(p):p;
            dest.push_back(h);
            if(p.x<=0 || p.x.get_den()!=1 || !mpz_divisible_p(p.x.get_num_mpz_t(),D.get_mpz_t()))return;
            Z x=p.x.get_num()/D,v=(1+a*x)*(1+b*x)*(1+c*x),y=sqrt(v);
            assert(y*y==v);marks[x]={y,d};
        };
        auto translates=[&](std::vector<Point>& dest,const Point& p,int d){
            insert(dest,p,d);
            for(const auto& e:E.e)insert(dest,E.add(p,Point(e,0)),d);
        };
        std::function<void(int,int,bool,const Point&)> generate;
        generate=[&](int at,int rem,bool started,const Point& p){
            if(at==N || rem==0){translates(frontier,p,0);return;}
            generate(at+1,rem,started,p);
            Point term;
            for(int k=1;k<=rem;++k){
                term=E.add(term,seeds[at]);
                generate(at+1,rem-k,true,E.add(p,term));
                if(started)generate(at+1,rem-k,true,E.add(p,neg(term)));
            }
        };
        generate(0,R,false,Point());
        std::vector<std::size_t> counts{seen.size()};
        for(int d=1;d<=K;++d){
            std::vector<Point> next;
            for(const auto& p:frontier){
                Point h;if(E.half(p,h))translates(next,h,d);
            }
            frontier=std::move(next);counts.push_back(seen.size());
        }
        if(wantOrigins)test_origins(E,depths,origins,a,b,c);
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],[";
        for(std::size_t i=0;i<counts.size();++i){if(i)std::cout<<",";std::cout<<counts[i];}
        std::cout<<"],[";bool sep=false;
        for(const auto& [x,p]:marks){if(sep)std::cout<<",";std::cout<<"["<<x<<","<<p.first<<","<<p.second<<"]";sep=true;}
        std::cout<<"]]\n";
    }
}

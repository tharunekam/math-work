#include "elliptic.hpp"
#include <functional>
#include <fstream>
#include <string>

struct ModCurve {
    int p,A,B;std::vector<int> inverse;using P=std::pair<int,int>;
    int mod(long long z)const {int t=z%p;return t<0?t+p:t;}
    P add(P v,P w)const{
        if(v.first<0)return w;if(w.first<0)return v;
        auto[x,y]=v;auto[z,t]=w;int m;
        if(x==z){if((y+t)%p==0)return {-1,0};m=mod(1LL*mod(3LL*x*x+2LL*A*x+B)*inverse[2*y%p]);}
        else m=mod(1LL*mod(t-y)*inverse[mod(z-x)]);
        int h=mod(1LL*m*m-A-x-z);return {h,mod(1LL*m*(x-h)-y)};
    }
    ModCurve(int q,const Curve& E):p(q),A(mpz_fdiv_ui(E.A.get_num_mpz_t(),q)),B(mpz_fdiv_ui(E.B.get_num_mpz_t(),q)),inverse(q){
        inverse[1]=1;for(int i=2;i<p;++i)inverse[i]=mod(-1LL*(p/i)*inverse[p%i]);
    }
    int reduce(const Q& x)const {
        int d=mpz_fdiv_ui(x.get_den_mpz_t(),p);
        if(!d)return -1;return mod(mpz_fdiv_ui(x.get_num_mpz_t(),p)*inverse[d]);
    }
    std::vector<bool> image(const std::array<int,3>& roots,int& order)const{
        std::vector<int> sq(p,-1);for(int y=0;y<p;++y)sq[mod(1LL*y*y)]=y;
        std::vector<P> coords;order=1;
        for(int x=0;x<p;++x){
            int y=sq[mod(1LL*mod(x-roots[0])*mod(x-roots[1])*mod(x-roots[2]))];
            if(y>=0){coords.push_back({x,y});order+=y==0?1:2;}
        }
        std::vector<bool> ret(p,order%3!=0);
        if(order%3==0)for(P v:coords){int z=add(add(v,v),v).first;if(z>=0)ret[z]=true;}
        return ret;
    }
};
struct Combination {std::vector<int> v;Point S;};
int main(int argc,char**argv){
    if(argc<3 || argc>5)return 2;bool monic=argc>=4 && std::string(argv[3])=="monic";std::ofstream cert;if(argc==5)cert.open(argv[4]);int R=std::atoi(argv[1]),M=std::atoi(argv[2]);
    std::vector<bool> prime(M+1,true);prime[0]=prime[1]=false;
    for(int i=2;i*i<=M;++i)if(prime[i])for(int j=i*i;j<=M;j+=i)prime[j]=false;
    Z a,b,c;int n;
    while(std::cin>>a>>b>>c>>n){
        Curve E(a,b,c);Z D=a*b*c;std::vector<Point> seeds;Q x,y;
        for(int i=0;i<n;++i){std::cin>>x>>y;x.canonicalize();y.canonicalize();if(monic)seeds.emplace_back(x,y);else seeds.emplace_back(Q(D*x),Q(D*y));assert(E.valid(seeds.back()));}
        std::map<Q,std::pair<std::vector<int>,int>> thirds;std::vector<int> word(n);
        std::vector<std::tuple<int,int,std::vector<int>,int>> proof;
        auto capture=[&](const Point&p){
            Point t=E.add(E.add(p,p),p);
            if(t.finite)thirds.try_emplace(t.x,word,-1);
            for(int k=0;k<3;++k){Point v=E.add(t,Point(E.e[k],0));if(v.finite)thirds.try_emplace(v.x,word,k);}
        };
        std::function<void(int,int,bool,const Point&)> generate;
        generate=[&](int at,int rem,bool started,const Point& p){
            if(at==n || rem==0){capture(p);return;}
            word[at]=0;generate(at+1,rem,started,p);Point inc;
            for(int k=1;k<=rem;++k){inc=E.add(inc,seeds[at]);word[at]=k;generate(at+1,rem-k,true,E.add(p,inc));
                if(started){word[at]=-k;generate(at+1,rem-k,true,E.add(p,neg(inc)));}}word[at]=0;
        };
        generate(0,R,false,Point());
        int total=0,known=0;std::vector<Combination> unresolved;
        std::vector<int> v(n);auto code=[&](const std::vector<int>& z){int i=0,u=1;for(int j:z){i+=(j+1)*u;u*=3;}return i;};
        std::function<void(int,bool,const Point&)> combos;
        combos=[&](int i,bool active,const Point& p){
            if(i==n){if(active){++total;if(!p.finite || thirds.contains(p.x)){++known;if(argc==5){if(!p.finite)proof.emplace_back(code(v),0,std::vector<int>(n),-1);else{const auto& w=thirds[p.x];proof.emplace_back(code(v),0,w.first,w.second);}}}
                else unresolved.push_back({v,p});}return;}
            v[i]=0;combos(i+1,active,p);v[i]=1;combos(i+1,true,E.add(p,seeds[i]));
            if(active){v[i]=-1;combos(i+1,true,E.add(p,neg(seeds[i])));}v[i]=0;
        };
        combos(0,false,Point());int torsprime=0,checked=0;std::vector<int> filters;
        for(int p=5;p<=M && (!unresolved.empty()||!torsprime);++p){
            if(!prime[p])continue;ModCurve C(p,E);
            std::array<int,3> e;for(int k=0;k<3;++k)e[k]=C.reduce(E.e[k]);
            if(e[0]==e[1]||e[1]==e[2]||e[0]==e[2])continue;
            int order;auto mask=C.image(e,order);++checked;
            if(order%3!=0){if(!torsprime)torsprime=p;continue;}
            auto old=unresolved.size();unresolved.erase(std::remove_if(unresolved.begin(),unresolved.end(),
                [&](const Combination& h){int z=C.reduce(h.S.x);bool bad=z>=0 && !mask[z];if(bad && argc==5)proof.emplace_back(code(h.v),p,std::vector<int>(),-1);return bad;}),unresolved.end());
            if(unresolved.size()!=old)filters.push_back(p);
        }
        if(argc==5){cert<<"[["<<a<<","<<b<<","<<c<<"],"<<torsprime<<",[";
            for(std::size_t i=0;i<proof.size();++i){if(i)cert<<",";const auto& [v,p,w,t]=proof[i];
                cert<<"["<<v<<","<<p;if(!p){cert<<",[";for(std::size_t k=0;k<w.size();++k){if(k)cert<<",";cert<<w[k];}cert<<"],"<<t;}cert<<"]";}
            cert<<"]]\n";cert.flush();if(!cert)return 5;}
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],"<<n<<","<<total<<","<<known<<","<<torsprime<<","<<checked<<",[";
        for(std::size_t i=0;i<filters.size();++i){if(i)std::cout<<",";std::cout<<filters[i];}
        std::cout<<"],[";bool comma=false;
        for(const auto& h:unresolved){if(comma)std::cout<<",";std::cout<<"[[";
            for(std::size_t k=0;k<h.v.size();++k){if(k)std::cout<<",";std::cout<<h.v[k];}
            std::cout<<"],\""<<h.S.x<<"\",\""<<h.S.y<<"\"]";comma=true;}
        std::cout<<"]]\n";std::cout.flush();if(!std::cout)return 4;
    }
}

#include "elliptic.hpp"
#include "single_general.hpp"
#include <functional>
#include <string>

int main(int argc,char**argv){
    if(argc<4 || argc>5)return 2;bool all=argc==5;unsigned cap=std::atoi(argv[3]);int R=std::atoi(argv[1]);bool remap=std::string(argv[2])!="none";std::ofstream out;if(remap)out.open(argv[2]);
    Z a,b,c;int n,t3,st,nt;
    while(std::cin>>a>>b>>c>>n>>t3>>st>>nt){
        Curve E(1,2,3);E.e={Q(a),Q(b),Q(c)};E.A=-a-b-c;E.B=a*b+a*c+b*c;
        auto read=[&](){Q x,y;std::cin>>x>>y;x.canonicalize();y.canonicalize();Point p(x,y);assert(E.valid(p));return p;};
        std::vector<Point> seeds;for(int i=0;i<n+t3;++i)seeds.push_back(read());
        std::vector<std::pair<Point,int>> tor{{Point(),0}};for(int i=0;i<nt;++i){Point T=read();int tag;std::cin>>tag;tor.push_back({T,tag});}
        std::vector<std::array<int,3>> steps(st);for(auto& s:steps)std::cin>>s[0]>>s[1]>>s[2];
        std::vector<int> word(n+t3);
        auto outside=[&](int tag){
            if(all)return true;for (int j=n; j<n+t3; ++j) if (word[j]!=0) return true;std::vector<int>w=word;
            for(auto it=steps.rbegin();it!=steps.rend();++it){
                auto [mask,k,t]=*it;if(w[k]%2)return true;
                int q=w[k]/2;w[k]=0;if(q%2 && t)tag^=1;
                for(int j=0;j<n;++j)if(mask>>j&1)w[j]+=q;
            }
            return tag!=0;
        };
        std::map<Q,int> depths;std::map<Z,Z> hits;
        auto capture=[&](Point P){
            for(const auto& [T,t]:tor){
                Point S=E.add(P,T);if(!S.finite)continue;
                bool fresh=outside(t);auto [it,ins]=depths.try_emplace(S.x,fresh);
                if(!ins){assert(it->second==fresh);continue;}
            }
        };
        std::function<void(int,int,bool,Point)> go;
        go=[&](int i,int left,bool first,Point P){
            if(i==n+t3 || left==0){capture(P);return;}
            word[i]=0;go(i+1,left,first,P);Point inc;
            for(int k=1;k<=left;++k){
                inc=E.add(inc,seeds[i]);word[i]=k;go(i+1,left-k,true,E.add(P,inc));
                if(first){word[i]=-k;go(i+1,left-k,true,E.add(P,neg(inc)));}
            }word[i]=0;
        };
        go(0,R,false,Point());std::size_t fresh=0;for(auto [x,d]:depths)fresh+=d;
        std::cout<<"[["<<a<<","<<b<<","<<c<<"],"<<depths.size()<<","<<fresh<<",[";
        bool sep=false;for(auto [x,y]:hits){if(sep)std::cout<<",";std::cout<<"["<<x<<","<<y<<"]";sep=true;}
        std::cout<<"]]\n";std::cout.flush();if(!std::cout)return 4;
        if(remap){single_origins(E,depths,out,a,b,c,cap);out.flush();if(!out)return 5;}
    }
}

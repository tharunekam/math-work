#include <tuple>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <set>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using I=std::int64_t;
using M=unsigned;
using W=std::array<I,3>;
using Triangle=std::array<W,3>;
using Rows=std::array<M,18>;
I mixed(const W& a,const W& b,const W& c,int x,int y,int z){
    return a[x]*(b[y]*c[z]+b[z]*c[y])+a[y]*(b[x]*c[z]+b[z]*c[x])+a[z]*(b[x]*c[y]+b[y]*c[x]);
}
W add(W a,W b){for(int i=0;i<3;i++)a[i]+=b[i];return a;}

struct Problem {
    unsigned full=(1u<<18)-1;
    std::array<Rows,18> link{},compatible{};
    std::array<int,18>D{};
    std::array<std::vector<M>,18> options;
    int E=0,I1=0,I2=1,limit=2;
    std::uint64_t coeffs=0,searches=0,cells=0;
    std::array<std::array<I,3>,3> weight{};
    long long cap;
    Problem(const std::string& word){
        int ix=0;for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)for(int c=b+1;c<18;c++)if(word.at(ix++)=='1'){
            E++;D[a]++;D[b]++;D[c]++;
            for(auto [i,j,k]:{std::array{a,b,c},std::array{a,c,b},std::array{b,a,c},std::array{b,c,a},std::array{c,a,b},std::array{c,b,a}})link[i][j]|=1u<<k;
        }
        if(E!=486||ix!=int(word.size()))throw std::runtime_error("skeleton");
        for(int i=0;i<18;i++){
            for(int j=0;j<18;j++)compatible[i][j]=full&~(link[i][j]|1u<<i|1u<<j);
            maximal(i,0,full^(1u<<i),0);
        }
    }
    void maximal(int i,M used,M avail,M excluded){
        if(!avail){if(!excluded)options[i].push_back(used);return;}
        int j=std::countr_zero(avail|excluded);
        for(M t=avail&~compatible[i][j];t;t&=t-1){
            M bit=t&-t;int v=std::countr_zero(bit);
            maximal(i,used|bit,avail&compatible[i][v],excluded&compatible[i][v]);
            avail^=bit;excluded|=bit;
        }
    }
    int tag(int s)const{return s==I1?0:s==I2?1:2;}
    I gain(int i,M row)const{
        const auto& w=weight[tag(i)];int a=(row>>I1)&1,b=(row>>I2)&1;
        return I(std::popcount(row)-a-b)*w[2]+a*w[0]+b*w[1];
    }
    std::pair<M,I> best(int i,M allowed)const{
        M bestrow=0;I opt=0;
        const auto& w=weight[tag(i)];
        M positive=w[2] ? full&~((1u<<I1)|(1u<<I2)) : 0;
        if(w[0])positive|=1u<<I1;
        if(w[1])positive|=1u<<I2;
        allowed&=positive;
        for(M r:options[i]){
            M s=r&allowed;I q=gain(i,s);if(q>opt){opt=q;bestrow=s;}
        }
        return {bestrow,opt};
    }
    // Does any orientation violate the coefficient bound? Intersected maximal
    // independent rows give an upper bound before enforcing antisymmetry.
    bool violates(Rows& allowed,Rows& rows,I sum){
        searches++;if(sum<=cap)return false;
        int x=-1,y=-1;I bestCost=-1;M newX=0,newY=0;I lossX=0,lossY=0;
        M matched=0;I mandatory=0;
        for(int i=0;i<18;i++)for(M t=rows[i]&~((2u<<i)-1);t;t&=t-1){
            int j=std::countr_zero(t);if(!(rows[j]>>i&1))continue;
            auto [r,a]=best(i,allowed[i]&~(1u<<j));auto [s,b]=best(j,allowed[j]&~(1u<<i));
            I u=gain(i,rows[i])-a,v=gain(j,rows[j])-b;
            M ends=(1u<<i)|(1u<<j);
            if(!(matched&ends)&&u&&v){matched|=ends;mandatory+=std::min(u,v);if(sum-mandatory<=cap)return false;}
            I criterion=100*std::min(u,v)+u+v;
            if(criterion>bestCost){bestCost=criterion;x=i;y=j;newX=r;newY=s;lossX=u;lossY=v;}
        }
        if(x<0)return true;
        M old=rows[x];allowed[x]^=1u<<y;rows[x]=newX;
        bool found=violates(allowed,rows,sum-lossX);
        rows[x]=old;allowed[x]^=1u<<y;if(found)return true;
        old=rows[y];allowed[y]^=1u<<x;rows[y]=newY;
        found=violates(allowed,rows,sum-lossY);
        rows[y]=old;allowed[y]^=1u<<x;return found;
    }
    std::map<Triangle,bool> comparison;
};

int activeId;
struct Residual : Problem {
    using Problem::Problem;
    static constexpr int arcLimit=108;
    long long pricesClosed = 0;
    bool checkArcCap(){
        cap=arcLimit;
        for(auto& r:weight)r.fill(1);
        Rows allowed{},rows{};I total=0;
        for(int i=0;i<18;i++){
            allowed[i]=full^(1u<<i);auto [r,q]=best(i,allowed[i]);rows[i]=r;total+=q;
        }
        return !violates(allowed,rows,total);
    }
    bool bound(const W& a, const W& b, const W& c) {
        ++coeffs;
        int co = std::popcount(link[I1][I2]);
        auto mass = [](const W& q){return q[0]+q[1]+16*q[2];};
        I ordinary = (E-D[I1]-D[I2]+co)*mixed(a,b,c,2,2,2)
            +(D[I1]-co)*mixed(a,b,c,0,2,2)+(D[I2]-co)*mixed(a,b,c,1,2,2)
            +co*mixed(a,b,c,0,1,2);
        I rhs = 30*mass(a)*mass(b)*mass(c)-54*ordinary;
        if(rhs<0) return false;
        std::array<std::array<I,3>,3> raw{};
        std::set<I> candidates{0};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            raw[i][j]=mixed(a,b,c,i,i,j);
            candidates.insert(raw[i][j]);
        }
        I ceiling=rhs/27;
        // Dualize only the cardinality upper bound. Every reduced arc has nonnegative price.
        std::vector<I> ordered{raw[2][2],0};
        for(auto p:candidates)if(p!=raw[2][2]&&p!=0)ordered.push_back(p);
        for(I p:ordered){
            if(p<0||arcLimit*p>ceiling)continue;
            cap=ceiling-arcLimit*p;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)
                weight[i][j]=std::max(I(0),raw[i][j]-p);
            Rows allowed{},rows{};
            I total=0;
            for(int i=0;i<18;i++){
                allowed[i]=full^(1u<<i);
                auto [r,q]=best(i,allowed[i]);rows[i]=r;total+=q;
            }
            if(!violates(allowed,rows,total)){
                pricesClosed+=p!=0;
                return true;
            }
        }
        return false;
    }
    bool coefficientCached(W a,W b,W c){
        Triangle t{a,b,c};
        for(W& q:t){I g=std::gcd(q[0],std::gcd(q[1],q[2]));for(I& x:q)x/=g;}
        std::sort(t.begin(),t.end());
        if(auto x=comparison.find(t);x!=comparison.end())return x->second;
        bool bnd=bound(t[0],t[1],t[2]);comparison.emplace(t,bnd);return bnd;
    }
    std::map<Triangle,I> exactCache;
    I exactPolar(W a,W b,W c){
        Triangle key{a,b,c};I scale=1;
        for(auto& w:key){I g=std::gcd(w[0],std::gcd(w[1],w[2]));scale*=g;for(auto& x:w)x/=g;}
        std::sort(key.begin(),key.end());if(auto u=exactCache.find(key);u!=exactCache.end())return scale*u->second;
        std::tie(a,b,c)=std::tuple{key[0],key[1],key[2]};
        int co=std::popcount(link[I1][I2]);auto mass=[](const W& v){return v[0]+v[1]+16*v[2];};
        I fixed=30*mass(a)*mass(b)*mass(c)-54*((E-D[I1]-D[I2]+co)*mixed(a,b,c,2,2,2)
            +(D[I1]-co)*mixed(a,b,c,0,2,2)+(D[I2]-co)*mixed(a,b,c,1,2,2)+co*mixed(a,b,c,0,1,2));
        I gcd=0;for(int i=0;i<3;i++)for(int j=0;j<3;j++){
            weight[i][j]=std::max(I(0),mixed(a,b,c,i,i,j));gcd=std::gcd(gcd,weight[i][j]);
        }
        if(gcd==0)gcd=1;
        for(auto& wr:weight)for(I& x:wr)x/=gcd;
        I upper=0;Rows allowed{},rows{};
        for(int i=0;i<18;i++){allowed[i]=full^(1u<<i);auto [r,w]=best(i,allowed[i]);rows[i]=r;upper+=w;}
        I low=0,high=upper;
        while(low<high){cap=low+(high-low)/2;if(violates(allowed,rows,upper))low=cap+1;else high=cap;}
        I ans=fixed-27*low*gcd;exactCache[key]=ans;
        return scale*ans;
    }
    long long virtualCells=0;
    bool virtualEnvelope(const Triangle& t){
        I v[3][3][3]{};
        for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++){
            I val=exactPolar(t[i],t[j],t[k]);
            std::array<int,3> order{i,j,k};
            do{v[order[0]][order[1]][order[2]]=val;}while(std::next_permutation(order.begin(),order.end()));
        }
        // Collect the homogeneous lower polynomial in the exponent of w.
        // Only its term linear in w can have a negative mixed coefficient here.
        for(int w=0;w<3;w++){
            int a=(w+1)%3,b=(w+2)%3;
            I ba=v[a][a][a],bb=v[a][a][b],bc=v[a][b][b],bd=v[b][b][b];
            // On x>=y substitute x=y+t; on y>=x substitute y=x+t.
            bool binary=ba>=0&&bd>=0&&ba+bb>=0&&bd+bc>=0&&
                ba+2*bb+bc>=0&&bd+2*bc+bb>=0&&ba+3*bb+3*bc+bd>=0;
            if(!binary
               ||v[w][w][w]<0||v[w][w][a]<0||v[w][w][b]<0)continue;
            I x=v[w][a][a],y=v[w][b][b],z=v[w][a][b];
            if(x>=0&&y>=0&&(z>=0||(__int128)x*y>=(__int128)z*z)){++virtualCells;
                std::cerr<<activeId<<' '<<I1<<' '<<I2<<' '<<w;
                for(const auto& p:t)for(I q:p)std::cerr<<' '<<q;
                for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++)std::cerr<<' '<<v[i][j][k];
                std::cerr<<'\n';
                return true;}
        }
        return false;
    }
    bool inspect(Triangle t,int depth){
        ++cells;bool ok=true;
        for(int i=0;i<3&&ok;i++)for(int j=i;j<3&&ok;j++)for(int k=j;k<3&&ok;k++)
            ok=coefficientCached(t[i],t[j],t[k]);
        if(ok)return true;
        if(depth>=2&&virtualEnvelope(t))return true;
        if(depth==limit){
            std::cerr<<"residual-cell "<<depth;

            for(const W& q:t)for(I x:q)std::cerr<<' '<<x;
            std::cerr<<std::endl;
            for(int i=0;i<3;i++)for(int j=i;j<3;j++)for(int k=j;k<3;k++)
                std::cerr<<i<<j<<k<<" "<<exactPolar(t[i],t[j],t[k])<<std::endl;
            return false;
        }
        auto [a,b,c]=t;W ab=add(a,b),ac=add(a,c),bc=add(b,c);
        for(const Triangle& s:{Triangle{add(a,a),ab,ac},Triangle{ab,add(b,b),bc},
                              Triangle{ac,bc,add(c,c)},Triangle{ab,ac,bc}})
            if(!inspect(s,depth+1))return false;
        return true;
    }
    bool run(int i,int j){
        I1=i;I2=j;
        for(int omitted=0;omitted<3;omitted++)for(int largest=0;largest<3;largest++)if(omitted!=largest){
            Triangle t={W{1,1,1},W{1,1,1},W{}};
            t[1][omitted]=0;t[2][largest]=1;
            if(!inspect(t,0))return false;
        }
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 2;
    std::ifstream input(argv[1]);std::vector<std::string> roster;std::string word;
    while(std::getline(input,word))roster.push_back(word);
    if(roster.size()!=16)return 3;
    std::set<int> arcChecked;int id,i,j;
    while(std::cin>>id>>i>>j){
        activeId=id;Residual p(roster.at(id));p.limit=std::stoi(argv[2]);if(i<0||j<=i||j>=18||p.limit<2||p.limit>7)return 4;
        if(arcChecked.insert(id).second&&!p.checkArcCap())return 5;
        bool ok=p.run(i,j);
        std::cout<<(ok?"closed":"remaining")<<' '<<id<<' '<<i<<' '<<j<<' '<<p.cells
            <<' '<<p.coeffs<<' '<<p.searches<<' '<<p.pricesClosed<<' '<<p.virtualCells<<std::endl;
    }
}

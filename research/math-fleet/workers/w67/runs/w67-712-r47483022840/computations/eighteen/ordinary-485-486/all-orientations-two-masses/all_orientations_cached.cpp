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
        if(E!=485||ix!=int(word.size()))throw std::runtime_error("skeleton");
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
    bool coefficient(const W& a,const W& b,const W& c){
        coeffs++;int codeg=std::popcount(link[I1][I2]);
        auto mass=[](const W& v){return v[0]+v[1]+16*v[2];};
        I ordinary=(E-D[I1]-D[I2]+codeg)*mixed(a,b,c,2,2,2)
          +(D[I1]-codeg)*mixed(a,b,c,0,2,2)+(D[I2]-codeg)*mixed(a,b,c,1,2,2)
          +codeg*mixed(a,b,c,0,1,2);
        I den=30*mass(a)*mass(b)*mass(c)-54*ordinary;
        if(den<0)return false;
        cap=den/27;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)weight[i][j]=mixed(a,b,c,i,i,j);
        I cheap=0;
        for(int i=0;i<18;i++)cheap+=best(i,full^(1u<<i)).second;
        if(cheap<=cap)return true;
        const auto initial=weight;
        const I ceiling=cap;
        // Any legal orientation has at most 108 arcs on these 485-edge skeletons.
        // Subtracting a price per arc bounds its weight by 108*price plus the
        // sum of the positive reduced weights. Only a better cheap upper bound is used.
        std::set<I> prices;
        for(const auto& row:initial)for(I w:row)if(w>0)prices.insert(w);
        for(I price:prices){
            if(108*price>ceiling)continue;
            for(int i=0;i<3;i++)for(int j=0;j<3;j++)
                weight[i][j]=std::max(I(0),initial[i][j]-price);
            cap=ceiling-108*price;
            Rows a0{},r0{};I upper=0;
            for(int i=0;i<18;i++){
                a0[i]=full^(1u<<i);auto [r,w]=best(i,a0[i]);r0[i]=r;upper+=w;
            }
            if(upper<=cap)return true;
            // At the background price, every weighted arc touches a marked colour.
            // This small conflict graph can safely be solved exactly.
            if(price==initial[2][2]&&!violates(a0,r0,upper))return true;
        }
        cap=ceiling;weight=initial;
        Rows allow{},rows{};I total=0;
        for(int i=0;i<18;i++){allow[i]=full^(1u<<i);auto [r,n]=best(i,allow[i]);rows[i]=r;total+=n;}
        return !violates(allow,rows,total);
    }
    std::map<Triangle,bool> comparison;
    bool knownCoefficient(W a,W b,W c){
        Triangle key{a,b,c};
        for(auto& v:key){
            I g=std::gcd(std::gcd(v[0],v[1]),v[2]);
            for(auto& x:v)x/=g;
        }
        std::sort(key.begin(),key.end());
        if(auto it=comparison.find(key);it!=comparison.end())return it->second;
        bool ok=coefficient(key[0],key[1],key[2]);
        comparison.emplace(key,ok);
        return ok;
    }
    bool cell(const Triangle& v,int depth){
        cells++;bool ok=true;
        for(int i=0;i<3&&ok;i++)for(int j=i;j<3&&ok;j++)for(int k=j;k<3&&ok;k++)ok=knownCoefficient(v[i],v[j],v[k]);
        if(ok||depth==limit)return ok;
        W a=v[0],b=v[1],c=v[2],ab=add(a,b),ac=add(a,c),bc=add(b,c);
        for(const Triangle& t:{Triangle{add(a,a),ab,ac},Triangle{ab,add(b,b),bc},Triangle{ac,bc,add(c,c)},Triangle{ab,ac,bc}})
            if(!cell(t,depth+1))return false;
        return true;
    }
    bool pair(int i,int j){
        I1=i;I2=j;comparison.clear();
        for(int s=0;s<3;s++)for(int l=0;l<3;l++)if(s!=l){
            Triangle v={W{1,1,1},W{1,1,1},W{0,0,0}};v[1][s]=0;v[2][l]=1;
            if(!cell(v,0))return false;
        }return true;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    std::ifstream input(argv[1]);int start=std::stoi(argv[2]),stop=std::stoi(argv[3]),index=0,depth=std::stoi(argv[4]);std::string line;
    while(index<stop&&std::getline(input,line)){
        if(index<start){index++;continue;}
        Problem p(line);p.limit=depth;int good=0;
        for(int i=0;i<18;i++)for(int j=i+1;j<18;j++){
            if(p.pair(i,j))good++;else std::cout<<"remaining "<<index<<" "<<i<<" "<<j<<"\n";
        }
        std::cout<<"summary "<<index<<" "<<good<<" "<<p.cells<<" "<<p.coeffs<<" "<<p.searches<<std::endl;
        index++;
    }
}

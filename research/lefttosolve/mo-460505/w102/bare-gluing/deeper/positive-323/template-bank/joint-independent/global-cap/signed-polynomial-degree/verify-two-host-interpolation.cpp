// c++ -std=c++17 -O2 verify-two-host-interpolation.cpp -o /tmp/twohosts
// /tmp/twohosts native-support-19.tsv native-support-29.tsv
#define W102_HOST_REUSE
#include "verify-host-interpolation.cpp"
#include <set>

using Ten=std::array<int,10>;
struct Local {int id;Ten value;};
using Groups=std::map<Ten,std::vector<Local>>;

Groups readGroups(const char* filename,const std::map<int,int>& original,int target){
    std::ifstream file(filename);if(!file)throw std::runtime_error("input not accessible");
    std::set<int> ids;Groups result;
    for(std::string line;std::getline(file,line);){
        std::istringstream fields(line);Local row{};Ten axis{};
        if(!(fields>>row.id)||!ids.insert(row.id).second)throw std::runtime_error("invalid row ID");
        int extra=0;
        for(int j=0;j<13;++j){
            int x,t;if(!(fields>>x>>t))throw std::runtime_error("invalid signed table");
            if(auto it=original.find(x);it!=original.end()){
                if(it->second!=t)throw std::runtime_error("wrong original sign");
            }else{
                if(extra>=10)throw std::runtime_error("too many additional axes");
                axis[extra]=x;row.value[extra++]=t;
            }
        }
        if(extra!=10||!std::is_sorted(axis.begin(),axis.end()))throw std::runtime_error("bad extra axes");
        result[axis].push_back(row);
    }
    if(static_cast<int>(ids.size())!=target)throw std::runtime_error("wrong number of signed native models");
    return result;
}

struct Newton {
    std::array<int,20> z{};
    int length;
    std::array<std::array<int,20>,20> inverse{};
    const FastField& f;
    Newton(const FastField& field,const std::vector<int>& axis):length(static_cast<int>(axis.size())),f(field){
        for(int i=0;i<length;++i)z[i]=f.square[axis[i]];
        for(int k=1;k<length;++k)for(int j=k;j<length;++j)
            inverse[k][j]=f.div(1,f.sub(z[j],z[j-k]));
    }
    std::array<int,20> coefficients(std::array<int,20> a) const{
        for(int k=1;k<length;++k)for(int j=length-1;j>=k;--j)
            a[j]=f.mult(f.sub(a[j],a[j-1]),inverse[k][j]);
        return a;
    }
    int evaluate(const std::array<int,20>& c,int y) const{
        int v=c[length-1];
        for(int j=length-2;j>=0;--j)v=f.add(c[j],f.mult(v,f.sub(y,z[j])));
        return v;
    }
};

int main(int argc,char** argv){
    if(argc!=3)throw std::runtime_error("supply both native TSV files");
    for(int n=0;n<order;++n){
        int r=n;for(int j=0;j<7;++j){digits[n][j]=r%3;r/=3;}
    }
    const auto original=originalData();
    const Groups L=readGroups(argv[1],original,515), R=readGroups(argv[2],original,696);
    std::vector<int> plain(order*order);
    for(int a=0;a<order;++a)for(int b=0;b<order;++b)
        plain[a*order+b]=(a+b)%3+3*plain[a/3*order+b/3];
    for(int p=1;p<order;++p)if(irreducible(p)){
        Field slow(p);FastField f(slow,plain);Table anchors{{0,0}};
        for(auto [x,t]:original)anchors.emplace_back(f.square[x],t);
        const auto weights=f.weights(anchors);
        std::array<int,order> base{},van{};
        for(int x=0;x<order;++x)if(x==f.smaller[x]){
            auto v=f.interpolate(anchors,weights,f.square[x]);
            base[x]=base[f.minus[x]]=v.first;van[x]=van[f.minus[x]]=v.second;
        }
        std::array<int,5> count{};std::map<int,int> hits;
        for(const auto& [left,a]:L)for(const auto& [right,b]:R){
            std::vector<int> joint(left.begin(),left.end());Ten posRight{};
            int li=-1,ri=-1;
            for(int j=0;j<10;++j){
                auto it=std::find(left.begin(),left.end(),right[j]);
                if(it==left.end()){posRight[j]=static_cast<int>(joint.size());joint.push_back(right[j]);}
                else{
                    if(li>=0)throw std::runtime_error("unaccounted multi-axis intersection");
                    li=static_cast<int>(it-left.begin());ri=j;posRight[j]=li;
                }
            }
            Newton basis(f,joint);
            using Coeff=std::array<int,20>;
            std::vector<Coeff> aPoly,bPoly;
            for(const auto& row:a)if(li<0||row.value[li]==0){
                Coeff u{};for(int k=0;k<10;++k)u[k]=f.div(f.sub(row.value[k],base[left[k]]),van[left[k]]);
                aPoly.push_back(basis.coefficients(u));
            }
            for(const auto& row:b)if(ri<0||row.value[ri]==0){
                Coeff u{};for(int k=0;k<10;++k)if(k!=ri)u[posRight[k]]=f.div(f.sub(row.value[k],base[right[k]]),van[right[k]]);
                bPoly.push_back(basis.coefficients(u));
            }
            count[0]+=static_cast<int>(a.size()*b.size()-aPoly.size()*bPoly.size());
            for(const Coeff& v:aPoly)for(const Coeff& w:bPoly){
                if(li<0&&f.add(v[19],w[19])){++count[1];continue;}
                ++count[li<0?3:2];
                Coeff c{};for(int j=0;j<basis.length;++j)c[j]=f.add(v[j],w[j]);
                auto value=[&](int x){return f.add(base[x],f.mult(van[x],basis.evaluate(c,f.square[x])));};
                bool impossible=false;
                for(int x=1;x<order&&!impossible;++x)if(x==f.smaller[x]&&!original.count(x)){
                    const int t=value(x);if(!t)continue;
                    for(int y:{f.add(x,t),f.sub(x,t)})if(value(y)!=t){
                        ++hits[x];impossible=true;break;
                    }
                }
                if(!impossible)++count[4];
            }
        }
        std::cout<<p;for(auto v:count)std::cout<<' '<<v;
        for(auto [x,v]:hits)std::cout<<' '<<x<<':'<<v;
        std::cout<<'\n';
    }
}

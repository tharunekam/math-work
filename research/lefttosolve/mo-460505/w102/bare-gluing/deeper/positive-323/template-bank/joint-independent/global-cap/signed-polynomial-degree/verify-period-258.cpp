// c++ -O3 -std=c++17 verify-period-258.cpp -o period258
// ./period258 support19.tsv support29.tsv first_modulus last_modulus
// Reuse exactly the same versioned Newton/table implementation as the degree-256 census.
#define main w102_unused_previous_census
#include "verify-two-host-interpolation.cpp"
#undef main
#include <cstdint>
#include <functional>
using Coeff=std::array<int,20>;
using Values=std::array<uint16_t,order>;

template<class Eval>
int firstConflict(const FastField& f,const std::vector<int>& axes,const Eval& eval){
    for(int x:axes){
        int t=eval(x);
        if(t && (eval(f.add(x,t))!=t || eval(f.sub(x,t))!=t)) return x;
    }
    return -1;
}

int main(int argc,char**argv){
    if(argc!=5)throw std::runtime_error("provide both TSVs and inclusive modulus bounds");
    int lo=std::stoi(argv[3]),hi=std::stoi(argv[4]);
    if(lo<1||lo>hi||hi>=order)throw std::runtime_error("invalid interval");
    for(int n=0;n<order;++n){int z=n;for(int i=0;i<7;++i){digits[n][i]=z%3;z/=3;}}
    const auto original=originalData();
    const Groups L=readGroups(argv[1],original,515),R=readGroups(argv[2],original,696);
    std::vector<int> plain(order*order);
    for(int x=0;x<order;++x)for(int y=0;y<order;++y)
        plain[x*order+y]=(x+y)%3+3*plain[(x/3)*order+y/3];
    for(int p=lo;p<=hi;++p)if(irreducible(p)){
        Field slow(p); FastField f(slow,plain);
        Table anchors{{0,0}};for(auto [x,t]:original)anchors.emplace_back(f.square[x],t);
        const auto weights=f.weights(anchors);
        Values base{},van{};std::vector<int> all,free;
        for(int x=0;x<order;++x)if(x==f.smaller[x]){
            all.push_back(x);if(x&&!original.count(x))free.push_back(x);
            auto [y,w]=f.interpolate(anchors,weights,f.square[x]);
            base[x]=base[f.minus[x]]=y;van[x]=van[f.minus[x]]=w;
        }
        int incompatible=0,unique=0,pencils=0;
        uint64_t uniqueFailed=0,parameterFailed=0,remaining=0;
        std::map<int,uint64_t> at;
        for(const auto& [left,la]:L)for(const auto& [right,ra]:R){
            std::vector<int> joint(left.begin(),left.end()); Ten rightPos{};
            int li=-1,ri=-1;
            for(int j=0;j<10;++j){
                auto it=std::find(left.begin(),left.end(),right[j]);
                if(it==left.end()){rightPos[j]=joint.size();joint.push_back(right[j]);}
                else{
                    if(li>=0)throw std::runtime_error("unexpected repeated physical axis");
                    rightPos[j]=li=it-left.begin();ri=j;
                }
            }
            Newton n(f,joint);
            std::vector<Coeff> lp,rp;
            for(const auto& m:la)if(li<0||m.value[li]==0){
                Coeff u{};for(int j=0;j<10;++j)u[j]=f.div(f.sub(m.value[j],base[left[j]]),van[left[j]]);
                lp.push_back(n.coefficients(u));
            }
            for(const auto& m:ra)if(ri<0||m.value[ri]==0){
                Coeff u{};for(int j=0;j<10;++j)if(j!=ri)u[rightPos[j]]=f.div(f.sub(m.value[j],base[right[j]]),van[right[j]]);
                rp.push_back(n.coefficients(u));
            }
            incompatible+=la.size()*ra.size()-lp.size()*rp.size();
            if(lp.empty()||rp.empty())continue;
            if(li<0){
                for(const Coeff& a:lp)for(const Coeff& b:rp){
                    ++unique;Coeff c{};for(int j=0;j<20;++j)c[j]=f.add(a[j],b[j]);
                    auto eval=[&](int x){return f.add(base[x],f.mult(van[x],n.evaluate(c,f.square[x])));};
                    const int d=firstConflict(f,free,eval);
                    if(d<0){++remaining;continue;}
                    ++at[d];++uniqueFailed;
                }
                continue;
            }
            // The 19 new nodes give one line of residual polynomials of degree <=19.
            // For every geometric pair compute its common nullspace once.
            Values nulls{};
            for(int x:all){
                int c=van[x];for(int y:joint)c=f.mult(c,f.sub(f.square[x],f.square[y]));
                nulls[x]=nulls[f.minus[x]]=c;
            }
            int q=0;for(int x:free)if(nulls[x]){q=x;break;}
            if(!q)throw std::runtime_error("the parameter is unobservable");
            const int qWeight=nulls[q];
            for(auto& v:nulls)v=f.div(v,qWeight);
            auto partial=[&](const std::vector<Coeff>& polys,bool includeBase){
                std::vector<Values> data(polys.size());
                for(size_t i=0;i<polys.size();++i)for(int x:all){
                    int y=f.mult(van[x],n.evaluate(polys[i],f.square[x]));
                    if(includeBase)y=f.add(base[x],y);
                    data[i][x]=data[i][f.minus[x]]=y;
                }
                return data;
            };
            auto lvals=partial(lp,true),rvals=partial(rp,false);
            for(const Values& a:lvals)for(const Values& b:rvals){
                ++pencils;
                Values zero{};for(int x:all)zero[x]=zero[f.minus[x]]=f.add(a[x],b[x]);
                for(int t=0;t<order;++t){
                    const int h=f.sub(t,zero[q]);
                    auto eval=[&](int x){return f.add(zero[x],f.mult(h,nulls[x]));};
                    int d=q;
                    if(!t || (eval(f.add(q,t))==t && eval(f.sub(q,t))==t))
                        d=firstConflict(f,free,eval);
                    if(d<0){++remaining;continue;}
                    ++at[d];++parameterFailed;
                }
            }
        }
        if(incompatible!=36661||unique!=312656||pencils!=9123)throw std::runtime_error("geometric partition mismatch");
        if(uniqueFailed+parameterFailed+remaining!=uint64_t(unique)+uint64_t(pencils)*order)
            throw std::runtime_error("incomplete physical classification");
        std::cout<<p<<' '<<incompatible<<' '<<unique<<' '<<pencils<<' '<<uniqueFailed<<' '<<parameterFailed<<' '<<remaining;
        for(auto [d,c]:at)std::cout<<' '<<d<<':'<<c;
        std::cout<<std::endl;
    }
}

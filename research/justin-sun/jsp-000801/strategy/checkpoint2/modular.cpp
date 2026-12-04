#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <filesystem>
#include <map>
#include <numeric>
#include <string>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;using Base=array<int,5>;
int mod;
int odd_inv(int a){
    uint32_t x=uint32_t(a);
    for(int i=0;i<5;++i)x*=2u-uint32_t(a)*x;
    return int(x&uint32_t(mod-1));
}
Base canonical(Base b){
    Base best{mod,mod,mod,mod,mod};
    for(int v:b){int s=odd_inv(v); Base t{};
        for(int j=0;j<5;++j){int y=int((int64_t(s)*b[j])&(mod-1));t[j]=min(y,mod-y);}
        sort(t.begin(),t.end());best=min(best,t);
    }
    return best;
}
bool diss(const vector<int>&a){
    array<int,64>s{};int z=1;
    for(int x:a){for(int j=0;j<z;++j)s[j+z]=(s[j]+x)&(mod-1);z*=2;}
    sort(s.begin(),s.begin()+z);
    return adjacent_find(s.begin(),s.begin()+z)==s.begin()+z;
}
struct Filter{
    Base base;
    array<int,56>x{};
    array<Mask,56>e{};
    vector<int>p;
    explicit Filter(Base b):base(b),p(b.begin(),b.end()){
        int n=0;
        for(int z=1;z<243;++z){
            int nz=0,first=0,y=0,tmp=z;
            for(int j=0;j<5;++j){
                int v=tmp%3;tmp/=3;if(v==2)v=-1;
                if(v){++nz;if(!first)first=v;y+=v*base[j];}
            }
            if(first==1 && (nz==3||nz==5))x[n++]=y&(mod-1);
        }
        if(n!=56)abort();
        Mask all=(Mask(1)<<n)-1;
        for(int i=0;i<n;++i)e[i]=all^(Mask(1)<<i);
        for(int omit=0;omit<5;++omit){
            vector<int>t;for(int j=0;j<5;++j)if(j!=omit)t.push_back(base[j]);
            if(!diss(t))continue;
            vector<int>ss{0};
            for(int v:t){auto old=ss;
                for(int u:old){ss.push_back((u+v)&(mod-1));ss.push_back((u-v)&(mod-1));}}
            sort(ss.begin(),ss.end());ss.erase(unique(ss.begin(),ss.end()),ss.end());
            auto has=[&](int a){return binary_search(ss.begin(),ss.end(),a&(mod-1));};
            for(int i=0;i<n;++i)if(!has(x[i])){
                for(int j=0;j<i;++j)if(!has(x[j])&&!has(x[i]+x[j])&&!has(x[i]-x[j])){
                    e[i]&=~(Mask(1)<<j);e[j]&=~(Mask(1)<<i);
                }
            }
        }
    }
    int colors(Mask a){
        int k=0;while(a){++k;Mask z=a;while(z){
            int i=countr_zero(z);auto b=Mask(1)<<i;a^=b;z&=~b&~e[i];}}
        return k;
    }
    bool extend(int y){
        int n=p.size();
        for(int a=5;a<n;++a)for(int b=0;b<a-3;++b)for(int c=b+1;c<a-2;++c)
        for(int d=c+1;d<a-1;++d)for(int f=d+1;f<a;++f)
        if(diss({p[a],p[b],p[c],p[d],p[f],y}))return false;
        return true;
    }
    bool dfs(Mask a,int rem){
        if(rem==0)return true;
        if(popcount(a)<rem||colors(a)<rem)return false;
        while(popcount(a)>=rem){
            int i=countr_zero(a);a&=a-1;Mask next=a&e[i];
            if(popcount(next)+1<rem||colors(next)+1<rem)continue;
            if(!extend(x[i]))continue;
            p.push_back(x[i]);
            if(dfs(next,rem-1))return true;
            p.pop_back();
        }
        return false;
    }
    bool possible(){
        return dfs((Mask(1)<<56)-1,13);
    }
};
struct WeightedFilter{
    vector<int> p,x,w;
    array<Mask,64> edges{};
    int initial=0;
    explicit WeightedFilter(Base b){
        map<int,int> counts;
        auto fold=[](int n){n&=mod-1;return min(n,mod-n);};
        for(int code=1;code<243;++code){
            int nz=0,first=0,num=0,z=code;
            for(int a:b){int c=z%3;z/=3;if(c==2)c=-1;if(c){++nz;if(!first)first=c;num+=c*a;}}
            if(first==1 && nz%2)++counts[fold(num)];
        }
        sort(b.begin(),b.end());
        for(int a:b)if(p.empty()||p.back()!=a){p.push_back(a);initial+=counts[a];counts.erase(a);}
        vector<pair<int,int>> groups;
        for(auto [v,c]:counts)groups.emplace_back(-c,v);sort(groups.begin(),groups.end());
        for(auto [c,v]:groups){x.push_back(v);w.push_back(-c);}
    }
    bool appendable(int y){
        int n=p.size();if(n<5)return true;
        // Each five-set of previously selected residue representatives must fail to extend.
        static vector<int> stamps;
        static int serial=0;
        if(int(stamps.size())<mod)stamps.resize(mod);
        array<int,64>sums{};
        for(int a=0;a+4<n;++a)for(int b=a+1;b+3<n;++b)for(int c=b+1;c+2<n;++c)
        for(int d=c+1;d+1<n;++d)for(int e=d+1;e<n;++e){
            if(serial>=2000000000){fill(stamps.begin(),stamps.end(),0);serial=0;}
            ++serial;int z=1;stamps[0]=serial;bool independent=true;
            for(int u:{p[a],p[b],p[c],p[d],p[e],y}){
                for(int i=0;i<z;++i){
                    int v=(sums[i]+u)&(mod-1);sums[i+z]=v;
                    if(stamps[v]==serial){independent=false;break;}stamps[v]=serial;
                }
                if(!independent)break;
                z*=2;
            }
            if(independent)return false;
        }
        return true;
    }
    int weight(Mask a){
        int acc=0;while(a){int i=countr_zero(a);a&=a-1;acc+=w[i];}return acc;
    }
    int colored(Mask a){
        int result=0;
        while(a){
            Mask z=a;int top=0;
            while(z){
                int i=countr_zero(z);Mask v=Mask(1)<<i;
                top=max(top,w[i]);a^=v;z&=~v&~edges[i];
            }
            result+=top;
        }
        return result;
    }
    bool dfs(Mask a,int need){
        if(need<=0)return true;
        if(a==0||colored(a)<need)return false;
        while(a){
            int i=countr_zero(a);a&=a-1;
            Mask next=a&edges[i];
            if(w[i]+colored(next)>=need && appendable(x[i])){
                p.push_back(x[i]);
                if(dfs(next,need-w[i]))return true;
                p.pop_back();
            }
            if(weight(a)<need)break;
        }
        return false;
    }
    bool possible(){
        if(initial>=18)return true;
        int n=x.size(),k=p.size();
        // Cheap successful completion with five or fewer distinct residue classes.
        int t=initial;for(int i=0;i<n && i<5-k;++i)t+=w[i];
        if(t>=18)return true;
        Mask valid=(Mask(1)<<n)-1;
        for(int i=0;i<n;++i)if(!appendable(x[i]))valid&=~(Mask(1)<<i);
        if(initial+weight(valid)<18)return false;
        for(int i=0;i<n;++i)edges[i]=valid&~(Mask(1)<<i);
        // Block pairs for which four basis classes already force modular dimension six.
        // The signed-span test avoids one subset-sum sort per pair.
        for(int a=0;a+3<k;++a)for(int b=a+1;b+2<k;++b)for(int c=b+1;c+1<k;++c)for(int d=c+1;d<k;++d){
            vector<int>f{p[a],p[b],p[c],p[d]};if(!diss(f))continue;
            vector<int>ss{0};for(int v:f){auto old=ss;for(int u:old){ss.push_back((u+v)&(mod-1));ss.push_back((u-v)&(mod-1));}}
            static vector<int>stamp;static int id=0;if(int(stamp.size())<mod)stamp.resize(mod);
            if(id==2000000000){fill(stamp.begin(),stamp.end(),0);id=0;}++id;
            for(int y:ss)stamp[y]=id;
            auto has=[&](int y){return stamp[y&(mod-1)]==id;};
            for(int i=0;i<n;++i)if(!has(x[i]))
            for(int j=0;j<i;++j)if(!has(x[j])&&!has(x[i]+x[j])&&!has(x[i]-x[j])){
                edges[i]&=~(Mask(1)<<j);edges[j]&=~(Mask(1)<<i);
            }
        }
        return dfs(valid,18-initial);
    }
};
bool two_small_rows(const Base& b){
    // The independently colored rank-one quotient graphs force two independent
    // primitive rows in [-3,3]^5 for an actual odd 18-element obstruction.
    // Here b[0]=1, all coordinates are odd, and mod>6.
    static vector<int> heads,stamp; static int gen=0;
    if(int(heads.size())<mod){heads.resize(mod);stamp.resize(mod);}
    if(gen==2000000000){fill(stamp.begin(),stamp.end(),0);gen=0;}++gen;
    int next[49],id=0;
    for(int i=-3;i<=3;++i)for(int j=-3;j<=3;++j){
        int v=(i*b[1]+j*b[2])&(mod-1);
        next[id]=stamp[v]==gen?heads[v]:-1;heads[v]=id++;stamp[v]=gen;
    }
    Base first{};bool found=false;
    for(int k=-3;k<=3;++k)for(int l=-3;l<=3;++l){
        int z=k*b[3]+l*b[4];
        for(int x=-3;x<=3;++x){
            int v=(-z-x)&(mod-1);if(stamp[v]!=gen)continue;
            for(int n=heads[v];n>=0;n=next[n]){
                Base r{x,n/7-3,n%7-3,k,l};int s=0,g=0,m=0,init=0;
                for(int a:r){if(!init)init=a;s+=a;g=gcd(g,abs(a));m=max(m,abs(a));}
                if(init<=0||g!=1||(s&1)||m<2)continue;
                if(found && r!=first)return true;
                first=r;found=true;
            }
        }
    }
    return false;
}
void line(ostream& f,const Base& b){
    f<<b[0]<<" "<<b[1]<<" "<<b[2]<<" "<<b[3]<<" "<<b[4]<<"\n";
}
bool get(istream& f,Base& b){
    return bool(f>>b[0]>>b[1]>>b[2]>>b[3]>>b[4]);
}
int main(int argc,char**argv){
    if(argc<3)return 1;
    int depth=atoi(argv[1]);string dir=argv[2];filesystem::create_directories(dir);
    {
        ofstream seed(dir+"/level1.tsv");line(seed,{1,1,1,1,1});
    }
    for(int k=2;k<=depth;++k){
        mod=1<<k;int half=mod/2;string stem=dir+"/level"+to_string(k);
        if(filesystem::exists(stem+".tsv")){
            cout<<"resumed modulus="<<mod<<endl;continue;
        }
        long long parent=0,checked=0,accepted=0,offset=0;
        Base lex_cut{-1,-1,-1,-1,-1};
        if(filesystem::exists(stem+".state")){
            ifstream f(stem+".state");f>>parent>>checked>>accepted>>offset;get(f,lex_cut);
            if(!f || !filesystem::exists(stem+".stream"))return 3;
            filesystem::resize_file(stem+".stream",offset);
        } else {
            ofstream out(stem+".stream");
            // Import a complete prefix of the archived lexicographic implementation.
            if(filesystem::exists(stem+".partial")){
                ifstream old(stem+".partial");int yes;Base b;
                while(old>>yes && get(old,b)){
                    lex_cut=b;++checked;if(yes){line(out,b);++accepted;}
                }
                cout<<"imported checked="<<checked<<" accepted="<<accepted<<endl;
            }
        }
        ifstream input(dir+"/level"+to_string(k-1)+".tsv");
        if(!input)return 4;
        ofstream good(stem+".stream",ios::app);
        auto save=[&](){
            good.flush();ofstream f(stem+".state.tmp");
            f<<parent<<" "<<checked<<" "<<accepted<<" "<<good.tellp()<<" ";line(f,lex_cut);
            f.close();filesystem::rename(stem+".state.tmp",stem+".state");
        };
        save();
        auto started=chrono::steady_clock::now();Base b;
        for(long long i=0;i<parent;++i)if(!get(input,b))return 5;
        while(get(input,b)){
            set<Base> local;
            for(int mask=0;mask<16;++mask){
                Base c=b;for(int j=1;j<5;++j)if(mask>>(j-1)&1)c[j]=half-c[j];
                local.insert(canonical(c));
            }
            // Different canonical parents have disjoint sets of canonical children.
            for(const auto& c:local)if(c>lex_cut){
                ++checked;
                if(mod<=64||((mod<1024||two_small_rows(c))&&WeightedFilter(c).possible())){line(good,c);++accepted;}
            }
            ++parent;
            if(parent%128==0)save();
            if(parent%8192==0)cout<<"modulus="<<mod<<" parents="<<parent<<" checked="<<checked<<" survivors="<<accepted<<endl;
        }
        save();good.close();filesystem::rename(stem+".stream",stem+".tsv");filesystem::remove(stem+".state");
        cout<<"modulus="<<mod<<" complete parents="<<parent<<" candidates="<<checked<<" survivors="<<accepted<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-started).count()<<endl;
    }
    return 0;
}

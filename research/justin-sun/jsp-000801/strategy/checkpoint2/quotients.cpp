#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Row=array<int,5>;
using Mat=array<Row,4>;
long long det3(int a,int b,int c,int d,int e,int f,int g,int h,int i){
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g);
}
int minor4(const Mat&m,int omit){
    array<int,4> c{};
    int n=0;for(int i=0;i<5;++i)if(i!=omit)c[n++]=i;
    long long v=0;
    for(int j=0;j<4;++j){
        array<int,3> t{};int k=0;for(int a:c)if(a!=c[j])t[k++]=a;
        int x=t[0],y=t[1],z=t[2];
        v+=((j%2)?-1:1)*m[0][c[j]]*det3(m[1][x],m[1][y],m[1][z],m[2][x],m[2][y],m[2][z],m[3][x],m[3][y],m[3][z]);
    }
    return abs(v);
}
vector<int> signed_span(const vector<int>&v){
    vector<int> s{0};for(int x:v){
        size_t n=s.size();s.resize(3*n);
        for(size_t i=0;i<n;++i){s[n+i]=s[i]+x;s[2*n+i]=s[i]-x;}
    }
    sort(s.begin(),s.end());s.erase(unique(s.begin(),s.end()),s.end());return s;
}
bool diss(const vector<int>&v){
    vector<int>s{0}; for(int x:v){
        size_t n=s.size();s.resize(2*n);
        for(size_t i=0;i<n;++i)s[n+i]=s[i]+x;
    }
    sort(s.begin(),s.end());return adjacent_find(s.begin(),s.end())==s.end();
}
int threshold=18;
struct Sample {
    vector<int>d,x,witness;
    array<Mask,64>edges{};
    int maxdegree=0;
    long long cliquenodes=0,corenodes=0;
    void setup(){
        auto span=signed_span(d);
        for(int a:span)if(a>0&&(a&1)&&!binary_search(d.begin(),d.end(),a)) x.push_back(a);
        const int n=x.size();for(int i=0;i<n;++i)edges[i]=(Mask(1)<<n)-1-(Mask(1)<<i);
        vector<char> present(2*span.back()+1);int base=span.back();
        for(int omitted:d){
            vector<int>four;for(int p:d)if(p!=omitted)four.push_back(p);
            auto s=signed_span(four);for(int t:s)present[t+base]=1;
            auto has=[&](int t){return abs(t)<=base && present[t+base];};
            for(int i=0;i<n;++i){
                if(has(x[i]))continue;
                for(int j=0;j<n;++j){
                    if(!has(x[j])&&!has(x[j]-x[i])&&!has(x[j]+x[i])) edges[i]&=~(Mask(1)<<j);
                }
            }
            for(int t:s)present[t+base]=0;
        }
        for(int i=0;i<n;++i)for(int j=0;j<i;++j){
            if(!(edges[j]>>i&1)||!(edges[i]>>j&1)){edges[j]&=~(Mask(1)<<i);edges[i]&=~(Mask(1)<<j);}
        }
        for(int i=0;i<n;++i)maxdegree=max(maxdegree,popcount(edges[i]));
    }
    // An independent color class can contribute at most one vertex to a clique.
    int colors(Mask a) const {
        int count=0;
        while(a){
            ++count;Mask avail=a;
            while(avail){
                int i=countr_zero(avail);Mask b=Mask(1)<<i;
                a^=b;avail&=~b&~edges[i];
            }
        }
        return count;
    }
    // Before appending a vertex, enforce all constraints of size six involving it
    // and at least two exterior vertices. Edges ensure the remaining constraints.
    bool extend(const vector<int>&p,int y){
        int n=p.size();
        for(int e=5;e<n;++e)for(int a=0;a<e-3;++a)for(int b=a+1;b<e-2;++b)
        for(int c=b+1;c<e-1;++c)for(int d=c+1;d<e;++d)
            if(diss({p[a],p[b],p[c],p[d],p[e],y}))return false;
        return true;
    }
    bool dfs(Mask a, vector<int>&p) {
        ++cliquenodes;
        int rem=threshold-p.size();
        if(rem==0){witness=p;return true;}
        if(popcount(a)<rem || colors(a)<rem)return false;
        while(popcount(a)>=rem){
            int i=countr_zero(a);a&=a-1;Mask next=a&edges[i];
            if(popcount(next)+1<rem || colors(next)+1<rem)continue;
            ++corenodes;
            if(!extend(p,x[i]))continue;
            p.push_back(x[i]);
            if(dfs(next,p))return true;
            p.pop_back();
        }
        return false;
    }
    bool run(){
        setup();
        if(maxdegree+1<threshold-5)return false;
        auto p=d;
        return dfs((Mask(1)<<x.size())-1,p);
    }
};
int main(int argc,char**argv){
    if(argc==4 && string(argv[1])=="enumerate"){
        int H=atoi(argv[2]);threshold=atoi(argv[3]);
        auto start=chrono::steady_clock::now();
        long long tested=0,skipped=0;
        for(int a=1;a<=H;a+=2)for(int b=a+2;b<=H;b+=2)
        for(int c=b+2;c<=H;c+=2)for(int d=c+2;d<=H;d+=2)for(int e=d+2;e<=H;e+=2){
            if(gcd(gcd(gcd(a,b),gcd(c,d)),e)!=1)continue;
            Sample sample;sample.d={a,b,c,d,e};
            if(!diss(sample.d))continue;
            // Covered by the separate exact [1,127] run whenever threshold >= 15.
            if(threshold>=15 && a+b+c+d+e<=127){++skipped;continue;}
            ++tested;
            if(sample.run()){
                cout<<"hit ";for(int v:sample.witness)cout<<v<<" ";cout<<"\n";return 0;
            }
        }
        cout<<"enumerated odd basis maximum="<<H<<" threshold="<<threshold
            <<" tested="<<tested<<" bounded_skips="<<skipped<<" hit=0 seconds="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
        return 0;
    }
    if(argc==8 && string(argv[1])=="basis"){
        threshold=atoi(argv[2]);
        Sample sample;
        for(int i=3;i<8;++i)sample.d.push_back(atoi(argv[i]));
        sort(sample.d.begin(),sample.d.end());
        if(!diss(sample.d))return 2;
        bool found=sample.run();
        cout<<"fixed basis threshold="<<threshold<<" found="<<found<<" visited="<<sample.cliquenodes<<"\n";
        for(int v:sample.witness)cout<<v<<" ";cout<<"\n";return 0;
    }
    if(argc<3)return 1;
    int tries=atoi(argv[1]),seed=atoi(argv[2]),mode=argc>3?atoi(argv[3]):0;
    if(argc>4)threshold=atoi(argv[4]);
    auto start=chrono::steady_clock::now();
    mt19937 rng(seed);
    set<Row>tested;
    int admitted=0,max_height=0,max_deg=0;long long core=0,dfs=0;
    for(int tt=0;tt<tries;++tt){
        Mat m{};Row d{};
        if(mode==3){
            for(auto&v:d)v=2*(rng()%90)+1;
        } else {
            for(int i=0;i<4;++i){
                auto&row=m[i];
                do{
                    row={};
                    if(mode==0){
                        int steps=4+2*(rng()%6);
                        for(int k=0;k<steps;++k)row[rng()%5]+=(rng()&1)?1:-1;
                    } else if(mode==1){
                        int r=2+rng()%5;int n=r-(r&1);
                        for(int k=0;k<n;++k){
                            Row rep{};
                            do{for(auto&v:rep)v=int(rng()%3)-1;}
                            while(!(abs(accumulate(rep.begin(),rep.end(),0))&1));
                            for(int j=0;j<5;++j)row[j]+=rep[j];
                        }
                    } else{
                        for(auto&v:row)v=int(rng()%7)-3;
                        if(accumulate(row.begin(),row.end(),0)%2)row[0]++;
                    }
                }while(count(row.begin(),row.end(),0)==5);
            }
            for(int i=0;i<5;++i)d[i]=minor4(m,i);
        }
        int g=0;for(int v:d)g=gcd(g,v);if(!g)continue;
        for(auto&v:d)v/=g;
        sort(d.begin(),d.end());
        if(any_of(d.begin(),d.end(),[](int x){return !(x%2);})||adjacent_find(d.begin(),d.end())!=d.end())continue;
        if(accumulate(d.begin(),d.end(),0)<=127||!tested.insert(d).second)continue;
        Sample s;s.d=vector<int>(d.begin(),d.end());if(!diss(s.d))continue;
        ++admitted;max_height=max(max_height,d.back());
        bool hit=s.run();
        max_deg=max(max_deg,s.maxdegree);core+=s.corenodes;dfs+=s.cliquenodes;
        if(hit){
            cout<<"hit\n";for(int v:s.witness)cout<<v<<" ";cout<<"\n";break;
        }
    }
    cout<<"tries="<<tries<<" seed="<<seed<<" mode="<<mode<<" threshold="<<threshold<<" admitted="<<admitted<<" maxbase="<<max_height<<" maxdegree="<<max_deg<<" tested_prefixes="<<dfs<<" heavy="<<core<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<"\n";
}

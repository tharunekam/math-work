#define main rank_one_driver
#include "smallrows.cpp"
#undef main
#include <set>
#include <map>
#include <fstream>
#include <unordered_map>
struct Triple{
    const Graph& g;
    unordered_map<Z,int> covers;
    vector<int> one;
    vector<vector<int>> two;
    int lookup(Z z)const{auto it=covers.find(abs(z));return it==covers.end()?0:it->second;}
    Triple(const Graph&graph,Base d):g(graph){
        int bit=0;
        for(int a=0;a<5;a++)for(int b=a+1;b<5;b++)for(int c=b+1;c<5;c++){
            for(int x=-1;x<=1;x++)for(int y=-1;y<=1;y++)for(int z=-1;z<=1;z++)
                covers[abs(x*d[a]+y*d[b]+z*d[c])]|=1<<bit;
            bit++;
        }
        int n=g.x.size();one.resize(n);two.assign(n,vector<int>(n));
        for(int i=0;i<n;i++){
            one[i]=lookup(g.x[i]);
            for(int j=0;j<i;j++)two[i][j]=two[j][i]=lookup(g.x[i]+g.x[j])|lookup(g.x[i]-g.x[j]);
        }
    }
    bool good(int i,int j,int k){
        int covered=one[i]|one[j]|one[k]|two[i][j]|two[i][k]|two[j][k];if(covered==1023)return true;
        Z x=g.x[i],y=g.x[j],z=g.x[k];
        covered|=lookup(x+y+z)|lookup(x+y-z)|lookup(x-y+z)|lookup(-x+y+z);
        return covered==1023;
    }
    vector<int> chosen,best;
    int colors(Mask a)const{
        int c=0;while(a){++c;Mask z=a;while(z){int i=countr_zero(z);auto b=Mask(1)<<i;a^=b;z&=~b&~g.edges[i];}}
        return c;
    }
    void search(Mask a){
        if(chosen.size()>best.size())best=chosen;
        while(a&&chosen.size()+colors(a)>best.size()){
            int i=countr_zero(a);a&=a-1;Mask next=a&g.edges[i];
            for(int j:chosen){
                Mask z=next;while(z){int k=countr_zero(z);z&=z-1;if(!good(i,j,k))next&=~(Mask(1)<<k);}
            }
            chosen.push_back(i);search(next);chosen.pop_back();
        }
    }
};
using Wedge=array<int,10>;
Wedge canonical_wedge(const Wedge& w){
    int q[5][5]{},p[5]{0,1,2,3,4},index=0;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){q[i][j]=w[index++];q[j][i]=-q[i][j];}
    Wedge best;best.fill(1000);
    do{
        for(int mask=0;mask<16;++mask){
            Wedge z{};index=0;int sign=1;bool first=false;
            for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
                int a=q[p[i]][p[j]];
                if(((mask>>i)^(mask>>j))&1)a=-a;
                if(a&&!first){first=true;sign=a>0?1:-1;}
                z[index++]=sign*a;
            }
            best=min(best,z);
        }
    }while(next_permutation(p,p+5));
    return best;
}
struct Higher{
    const Graph&g;Base d;
    // Coverage of a fixed choice of remaining basis elements by a signed exterior sum.
    unordered_map<Z,int> masks[5];
    vector<int>chosen,best;int stage;
    Higher(const Graph&g,Base d,int stage):g(g),d(d),stage(stage){
        for(int h=0;h<=3;++h){
            int k=0;for(int r=0;r<32;++r)if(popcount(unsigned(r))==h){
                vector<Z>span{0};for(int j=0;j<5;++j)if(r>>j&1){
                    auto old=span;for(auto a:old){span.push_back(a+d[j]);span.push_back(a-d[j]);}}
                for(Z a:span)masks[h][abs(a)]|=1<<k;k++;
            }
        }
    }
    bool good(unsigned long long part,int t){
        const int h=6-t,total=h==0?1:h==1?31:1023;
        int covered=0;auto &table=masks[h];
        // Enumerate the 2^t subset sums of the t exterior values. A difference
        // between two unequal subset labels represents exactly a nonzero signed expression.
        array<Z,64>s{};int n=1;
        while(part){
            int i=countr_zero(part);part&=part-1;
            for(int j=0;j<n;j++)s[n+j]=s[j]+g.x[i];
            for(int j=n;j<2*n;++j)for(int k=0;k<n;++k){
                auto it=table.find(abs(s[j]-s[k]));if(it!=table.end())covered|=it->second;
                if(covered==total)return true;
            }
            n*=2;
        }
        return false;
    }
    int colors(Mask a)const{
        int c=0;while(a){++c;Mask z=a;while(z){int i=countr_zero(z);auto b=Mask(1)<<i;a^=b;z&=~b&~g.edges[i];}}
        return c;
    }
    bool select(Mask curr,int left,Mask taken,int t){
        if(!left)return good(taken,t);
        while(popcount(curr)>=left){
            auto b=curr&-curr;curr^=b;
            if(!select(curr,left-1,taken|b,t))return false;
        }
        return true;
    }
    void search(Mask a,Mask old){
        if(chosen.size()>best.size())best=chosen;
        while(a&&chosen.size()+colors(a)>best.size()){
            int i=countr_zero(a);Mask v=Mask(1)<<i;a^=v;Mask next=a&g.edges[i];
            for(int t=3;t<=stage;++t){
                if(popcount(old)<t-2)break;Mask z=next;
                while(z){Mask b=z&-z;z^=b;
                    if(!select(old,t-2,b|v,t))next&=~b;}
            }
            chosen.push_back(i);search(next,old|v);chosen.pop_back();
        }
    }
};
int main(int argc,char**argv){
    int stage=argc>1?atoi(argv[1]):4;ofstream index;if(argc>2)index.open(argv[2]);
    using Wedge=array<int,10>;
    vector<Row> first,second;
    for(int id=0;id<16807;id++){
        Row r{};int t=id,g=0,sum=0,m=0,firstval=0;
        for(auto&x:r){x=t%7-3;t/=7;g=gcd(g,abs(x));m=max(m,abs(x));sum+=x;if(!firstval)firstval=x;}
        if(firstval<0||g!=1||sum%2||m<2)continue;
        second.push_back(r);
        if(r[0]>=0 && is_sorted(r.begin(),r.end()))first.push_back(r);
    }
    set<Wedge> visited;
    long long feasible=0,remain=0;int top=0,pre=0;map<Wedge,int> orbits;
    array<int,65>hist{};
    for(auto r:first)for(auto s:second){
        Wedge w{};int g=0,orient=0,idx=0;
        for(int a=0;a<5;++a)for(int b=a+1;b<5;++b){
            int z=r[a]*s[b]-r[b]*s[a];
            w[idx++]=z;g=gcd(g,abs(z));if(!orient&&z)orient=z>0?1:-1;
        }
        if(!g)continue;
        for(auto&z:w)z=z/g*orient;
        if(!visited.insert(w).second)continue;
        int Q[5][5]{},aa=-1,bb=-1;idx=0;
        for(int a=0;a<5;++a)for(int b=a+1;b<5;++b){
            Q[a][b]=w[idx++];Q[b][a]=-Q[a][b];
            if(aa<0&&Q[a][b]){aa=a;bb=b;}
        }
        Base d{};Z radix=1;
        for(int i=0;i<5;++i)if(i!=aa&&i!=bb){
            d[i]=Q[aa][bb]*radix;d[aa]-=Q[i][bb]*radix;d[bb]-=Q[aa][i]*radix;radix*=337;
        }
        Graph G;if(!G.build(d))continue;
        ++feasible;G.search((Mask(1)<<G.x.size())-1);int size=G.best.size();
        if(size>=13){
            ++pre;auto key=canonical_wedge(w);
            auto hit=orbits.find(key);
            if(hit!=orbits.end())size=hit->second;
            else{
                if(index){for(int z:r)index<<z<<" ";for(int z:s)index<<z<<" ";for(int z:key)index<<z<<" ";index<<"\n";}
                if(stage>=3){Triple triple(G,d);triple.search((Mask(1)<<G.x.size())-1);size=triple.best.size();}
                if(size>=13 && stage>3){Higher hi(G,d,stage);hi.search((Mask(1)<<G.x.size())-1,0);size=hi.best.size();}
                orbits[key]=size;
            }
        }
        ++hist[size];top=max(top,size);
        if(size>=13){
            ++remain;if(remain<=6){
                cout<<"case "<<size<<" r";for(auto v:r)cout<<" "<<v;cout<<" s";for(auto v:s)cout<<" "<<v;cout<<endl;
            }
        }
    }
    cout<<"first="<<first.size()<<" second="<<second.size()<<" distinct_wedges="<<visited.size()<<" nondegenerate="<<feasible<<" max="<<top<<" with_pair13="<<pre<<" exterior_stage="<<stage<<" residue_coordinate_cases="<<remain<<" orbits_tested="<<orbits.size()<<endl;
    for(int i=0;i<=64;++i)if(hist[i])cout<<"ext="<<i<<" occurs="<<hist[i]<<"\n";
    for(auto [key,n]:orbits)if(n>=13){cout<<"orbit "<<n<<" ";for(int z:key)cout<<z<<" ";cout<<"\n";}
    return 0;
}

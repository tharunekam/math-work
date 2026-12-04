#define main rank_one_driver
#include "smallrows.cpp"
#undef main
#include <set>
int main(){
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
    long long feasible=0,remain=0;int top=0;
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
            d[i]=Q[aa][bb]*radix;d[aa]-=Q[i][bb]*radix;d[bb]-=Q[aa][i]*radix;radix*=167;
        }
        Graph G;if(!G.build(d))continue;
        ++feasible;G.search((Mask(1)<<G.x.size())-1);int size=G.best.size();
        ++hist[size];top=max(top,size);
        if(size>=13){
            ++remain;if(remain<=6){
                cout<<"case "<<size<<" r";for(auto v:r)cout<<" "<<v;cout<<" s";for(auto v:s)cout<<" "<<v;cout<<endl;
            }
        }
    }
    cout<<"first="<<first.size()<<" second="<<second.size()<<" distinct_wedges="<<visited.size()<<" nondegenerate="<<feasible<<" max="<<top<<" with13="<<remain<<endl;
    for(int i=0;i<=64;++i)if(hist[i])cout<<"ext="<<i<<" occurs="<<hist[i]<<"\n";
    return 0;
}

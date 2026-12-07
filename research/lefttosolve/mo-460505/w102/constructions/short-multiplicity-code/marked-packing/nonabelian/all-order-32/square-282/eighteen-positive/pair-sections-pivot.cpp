#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187;
using Mask=bitset<N>;
int plusT[N][N],neg[N],ray[N];
int sec(int a,int b){return ray[plusT[a][b]];}
struct Plane{
    array<int,4> v;Mask points,shorts;
    explicit Plane(array<int,4>marks):v(marks){
        sort(v.begin(),v.end());for(int p:v)points[p]=shorts[p]=1;
        for(int i=0;i<4;i++)for(int j=0;j<i;j++){points[sec(v[i],v[j])]=1;points[sec(v[i],neg[v[j]])]=1;}
    }
    bool compatible(const Plane&B)const{
        Mask common=points & B.points;return common.count()<=1 && (common&~(shorts&B.shorts)).none();
    }
};
struct Solve{
    int id,word,dim;array<int,18>K;
    vector<Plane> fixed;
    Mask original,banned;
    vector<pair<int,int>>missing;
    vector<vector<Plane>>options;
    uint64_t paired=0,cap=0,passed=0;int pivot=0,candidate=0;
    ofstream &out;
    Solve(const vector<array<int,4>>&bs,const array<int,18>&corners,int i,int u,int r,ofstream&o):id(i),word(u),dim(r),K(corners),out(o){
        original.reset();for(int p:K)original[p]=1;
        for(int a=0;a<18;a++)for(int b=0;b<a;b++){banned[sec(K[a],K[b])]=banned[sec(K[a],neg[K[b]])]=1;}
        for(auto q:bs){for(int&v:q)v=K[v];fixed.emplace_back(q);}
        for(int a=0;a<5;a++)for(int b=0;b<a;b++){
            bool complete=false;for(auto&P:fixed)complete|=P.shorts[K[a]]&&P.shorts[K[b]];
            if(!complete)missing.emplace_back(a,b);
        }
        if(missing.size()!=2)throw logic_error("requires eight complete two-maximum signed hosts");
        
    }
    vector<Plane> generate(int a,int b)const{
        vector<Plane>result;
        for(int x=1;x<N;x++)if(ray[x]==x&&x!=a&&x!=b&&!banned[x]){
            for(int i:{a,neg[a]})for(int j:{b,neg[b]}){
                int y=ray[plusT[plusT[i][j]][x]];if(y<=x||y==a||y==b||banned[y])continue;
                Plane P({a,b,x,y});
                if(P.points.count()!=13 || (P.points&original&~P.shorts).any())continue;
                if(original[x]&&original[y])continue;
                bool ok=true;for(int h=0;h<5;h++)if(K[h]==x||K[h]==y)ok=false;
                for(auto&F:fixed)if(!P.compatible(F)){ok=false;break;}
                if(ok)result.push_back(P);
            }
        }
        return result;
    }
    bool possible(const vector<const Plane*>&planes,bool final){
        vector<int>v(K.begin(),K.end());
        for(auto P:planes)for(int x:P->v)if(find(v.begin(),v.end(),x)==v.end())v.push_back(x);
        if(candidate){if(find(v.begin(),v.end(),candidate)!=v.end())return false;v.push_back(candidate);}
        Mask marked;for(int x:v)marked[x]=1;
        for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)if(marked[sec(v[i],v[j])]||marked[sec(v[i],neg[v[j]])])return false;
        int n=v.size();array<unsigned,5> omitted{};vector<unsigned>pairedAt(v.size());vector<int>used(v.size());
        Mask ordinary;
        for(auto P:planes){if((P->points & marked)!=P->shorts)return false;ordinary|=P->points&~P->shorts;
            unsigned centers=0;for(int h=0;h<5;h++)if(P->shorts[v[h]])centers|=1<<h;
            for(int u=0;u<n;u++)if(P->shorts[v[u]]){pairedAt[u]|=centers;used[u]++;}
        }
        if(pivot){
            if(marked[pivot]||ordinary[pivot])return false;Mask radial;radial[pivot]=1;
            for(int p:v)for(int w:{sec(pivot,p),sec(pivot,neg[p])}){
                if(marked[w]||ordinary[w])return false;radial[w]=1;
            }
            ordinary|=radial;
        }
        if(final)cap++;
        struct Edge{int h,u;};vector<Edge>edges;map<int,vector<int>>owned;vector<pair<int,int>>clauses;
        for(int h=0;h<5;h++)for(int u=0;u<n;u++)if(h!=u&&!(pairedAt[u]>>h&1)){
            int k=edges.size();edges.push_back({h,u});
            for(int p:{sec(v[h],v[u]),sec(v[h],neg[v[u]])}){
                if(ordinary[p])omitted[h]|=(1u<<u);
                if(final){
                    for(int prev:owned[p])clauses.emplace_back(prev,k);
                    owned[p].push_back(k);
                }
            }
            if(__builtin_popcount(omitted[h])>2)return false;
        }
        if(!final)return true;
        auto check=[&](auto&&self,size_t pos,array<unsigned,5>off)->bool{
            for(;pos<clauses.size();pos++){
                auto[a,b]=clauses[pos];auto A=edges[a],B=edges[b];
                if((off[A.h]>>A.u&1)||(off[B.h]>>B.u&1))continue;
                for(auto e:{A,B})if(__builtin_popcount(off[e.h])<2){auto o=off;o[e.h]|=1u<<e.u;if(self(self,pos+1,o))return true;}
                return false;
            }
            for(int u=5;u<n;u++){
                int masks=0;for(int h=0;h<5;h++)if(!(pairedAt[u]>>h&1)&&!(off[h]>>u&1))masks|=1<<h;
                if(used[u]+__builtin_popcount(unsigned(masks))<=(u<18?3:9))continue;
                for(int h=0;h<5;h++)if((masks>>h&1)&&__builtin_popcount(off[h])<2){
                    auto o=off;o[h]|=1u<<u;if(self(self,pos,o))return true;
                }
                return false;
            }
            return true;
        };
        return check(check,0,omitted);
    }
    void extend(const Plane&A,const Plane&B,int index){
     vector<const Plane*>ps;for(auto&P:fixed)ps.push_back(&P);ps.push_back(&A);ps.push_back(&B);
     Mask support;for(int x:K)support[x]=1;for(int x:A.v)support[x]=1;for(int x:B.v)support[x]=1;
     int np=0,possiblep=0,total=0;
     for(int z=1;z<N;z++)if(ray[z]==z && !support[z]){
        pivot=z;candidate=0;if(!possible(ps,true))continue;np++;vector<int>domain;
        for(int y=1;y<N;y++)if(ray[y]==y && y!=z && !support[y]){
           candidate=y;if(possible(ps,true))domain.push_back(y);
        }
        total+=domain.size();if(domain.size()+support.count()<39)continue;possiblep++;
        out<<index<<' '<<id<<' '<<word<<' '<<z<<' '<<support.count()<<' '<<domain.size();for(int y:domain)out<<' '<<y;out<<endl;
     }
     cout<<index<<' '<<id<<' '<<word<<' '<<support.count()<<' '<<np<<' '<<possiblep<<' '<<total<<endl;
    }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)plusT[a][b]=(a%3+b%3)%3+3*plusT[a/3][b/3];
 for(int a=0;a<N;a++){neg[a]=plusT[a][a];ray[a]=min(a,neg[a]);}
 ifstream f(argv[1]),data(argv[2]);ofstream out(argv[3]);int n;vector<vector<array<int,4>>>bs;
 while(f>>n){vector<array<int,4>>q(n);for(auto&r:q)for(int&v:r)f>>v;bs.push_back(q);}
 int i,k,index=0;while(data>>i>>k){array<int,18>K;for(int&v:K)data>>v;array<int,4>X,Y;for(int&v:X)data>>v;for(int&v:Y)data>>v;Solve s(bs[i],K,i,k,7,out);s.extend(Plane(X),Plane(Y),index++);}
}

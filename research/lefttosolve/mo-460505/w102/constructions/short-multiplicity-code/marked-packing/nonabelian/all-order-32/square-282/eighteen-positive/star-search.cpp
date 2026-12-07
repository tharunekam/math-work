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
    uint64_t paired=0,cap=0,passed=0;int pivot=0,candidate=0;vector<int> additional;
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
        for(int c:additional){if(find(v.begin(),v.end(),c)!=v.end())return false;v.push_back(c);}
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
};
struct Star{
 Solve&g;int h;vector<const Plane*> base;vector<Plane> options;
 vector<int> pool,old;Mask marked,served;vector<const Plane*> path;vector<vector<int>> touch;
 uint64_t visits=0,tested=0;uint64_t limit;bool found=false;ofstream&out;
 Star(Solve&gs,int high,const Plane&A,const Plane&B,vector<int>domain,ofstream&o,uint64_t budget):g(gs),h(g.K[high]),pool(move(domain)),limit(budget),out(o){
  for(auto&P:g.fixed)base.push_back(&P);base.push_back(&A);base.push_back(&B);
  for(int x:g.K)marked[x]=true;
  for(auto p:base){marked|=p->shorts;if(p->shorts[h])served|=p->shorts;}
  Mask dir=marked;for(int v:pool)dir[v]=1;dir&=~served;
  for(int k=0;k<5;k++)dir[g.K[k]]=0;
  for(int x=1;x<N;x++)if(marked[x]&&dir[x])old.push_back(x);
  vector<int>v;for(int x=1;x<N;x++)if(dir[x])v.push_back(x);
  path=base;
  for(size_t i=0;i<v.size();i++)for(size_t j=0;j<i;j++)for(int a:{h,neg[h]})for(int b:{v[j],neg[v[j]]}){
   int w=ray[plusT[plusT[a][b]][v[i]]];if(w<=v[i]||!dir[w])continue;
   Plane p({h,v[i],v[j],w});if(p.points.count()!=13)continue;
   bool ok=true;for(auto q:base)if(!p.compatible(*q)){ok=false;break;}if(!ok)continue;
   path.push_back(&p);if(g.possible(path,true))options.emplace_back(move(p));path.pop_back();
  }
  touch.resize(old.size());for(size_t i=0;i<old.size();i++)for(size_t p=0;p<options.size();p++)if(options[p].shorts[old[i]])touch[i].push_back(p);
 }
 bool assemble(Mask known,int start){
  if(known.count()==39){
   out<<"pivot "<<g.pivot<<" center "<<h<<" marks";for(int v=1;v<N;v++)if(known[v])out<<' '<<v;out<<endl;
   for(auto p:path){out<<"quad";for(int v:p->v)out<<' '<<v;out<<endl;}
   found=true;return true;
  }
  for(int i=start;i<int(pool.size());i++)if(!known[pool[i]]){
   int y=pool[i];g.additional.push_back(y);
   if(g.possible(path,true)){known[y]=1;if(assemble(known,i+1))return true;known[y]=0;}
   g.additional.pop_back();
  }
  return false;
 }
 void walk(vector<int>avail,Mask known,unsigned skip){
  if(found||visits>=limit)return;visits++;
  int chosen=int(path.size()-base.size());
  if(known.count()>39||int(known.count())+3*(8-chosen)+2<39)return;
  if(chosen==8){if(39-known.count()<=2)assemble(known,0);return;}
  Mask used;for(size_t k=base.size();k<path.size();k++)used|=path[k]->shorts;
  int pick=-1,minn=100000;
  for(int k=0;k<int(old.size());k++)if(!(skip>>k&1)&&!used[old[k]]){
   int cnt=0;for(int j:avail)cnt+=options[j].shorts[old[k]];
   if(cnt<minn){pick=k;minn=cnt;}
  }
  vector<int>choices;
  for(int x:avail)if(pick<0||options[x].shorts[old[pick]])choices.push_back(x);
  stable_sort(choices.begin(),choices.end(),[&](int a,int b){return (options[a].shorts&marked).count()>(options[b].shorts&marked).count();});
  for(int t:choices){auto& opt=options[t];bool blocked=false;
   for(int k=0;k<int(old.size());k++)if((skip>>k&1)&&opt.shorts[old[k]])blocked=true;
   if(blocked)continue;path.push_back(&opt);tested++;
   if(g.possible(path,true)){
    vector<int>next;for(int i:avail)if((pick>=0||i>t)&&i!=t&&opt.compatible(options[i]))next.push_back(i);
    walk(move(next),known|opt.shorts,skip);
   }
   path.pop_back();if(found||visits>=limit)return;
  }
  if(pick>=0&&__builtin_popcount(skip)<2)walk(move(avail),known,skip|(1u<<pick));
 }
 void run(){vector<int>v;for(size_t i=0;i<options.size();i++)v.push_back(i);cout<<"root "<<h<<' '<<options.size()<<' '<<old.size()<<endl;walk(move(v),marked,0);cout<<"status "<<visits<<' '<<tested<<' '<<found<<endl;}
};
int main(int argc,char**argv){
 if(argc!=8)return 2;
 for(int a=0;a<N;a++)for(int b=0;b<N;b++)plusT[a][b]=(a%3+b%3)%3+3*plusT[a/3][b/3];
 for(int a=0;a<N;a++){neg[a]=plusT[a][a];ray[a]=min(a,neg[a]);}
 ifstream f(argv[1]),arrays(argv[2]),dom(argv[3]);ofstream out(argv[7]);int n;vector<vector<array<int,4>>>bs;while(f>>n){vector<array<int,4>>q(n);for(auto&r:q)for(int&v:r)f>>v;bs.push_back(q);}
 int src,id,k,z,m,count;vector<int>d;
 for(int i=0;i<=stoi(argv[4]);i++){dom>>src>>id>>k>>z>>m>>count;d.resize(count);for(int&y:d)dom>>y;}
 array<int,18>K;array<int,4>X,Y;int a,b;for(int i=0;i<=src;i++){arrays>>a>>b;for(int&v:K)arrays>>v;for(int&v:X)arrays>>v;for(int&v:Y)arrays>>v;}
 if(a!=id||b!=k)abort();Solve s(bs[id],K,id,k,7,out);s.pivot=z;Plane A(X),B(Y);Star star(s,stoi(argv[5]),A,B,move(d),out,stoull(argv[6]));star.run();
}

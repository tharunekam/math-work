// Match translated triples directly, avoiding repeated pair-by-pair alignment.
// For classes <150000 consider every new triple. Above that boundary the
// independent two-conditional-point search owns triples with two or more new entries.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
constexpr int N=2187, F=3481;
using Vec=vector<int>;

template<class T> vector<T> binary(const string& path, size_t count){
    vector<T> a(count); ifstream f(path,ios::binary);
    f.read(reinterpret_cast<char*>(a.data()),count*sizeof(T));
    if(!f||f.peek()!=EOF)throw runtime_error("unexpected binary size: "+path);
    return a;
}

struct Placed {int fragment,anchor,next;};
int main(int argc,char**argv){
    if(argc!=5)throw runtime_error("Usage: scan work-directory signed-mask start-row end-row");
    const string w=argv[1];int lo=stoi(argv[3]),hi=stoi(argv[4]);assert(0<=lo&&lo<hi&&hi<=F);
    auto key=binary<uint32_t>(w+"/after-labels.bin",N*F);
    auto state=binary<uint8_t>(w+"/after-flags.bin",N*F), mask=binary<uint8_t>(argv[2],(N*N+7)/8);
    for(int c:{2329,18266,21944,26377,30640,30934,32811})state[c]=2;
    ifstream geom(w+"/geometry.bin",ios::binary);
    array<int16_t,N> D;array<uint8_t,N> nonshort;
    geom.read((char*)D.data(),2*N);geom.read((char*)nonshort.data(),N);
    vector<int16_t>A(N*N);array<int,N>neg,rep;
    for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x*N+y]=(x+y)%3+3*A[x/3*N+y/3];
    auto add=[&](int x,int y){return int(A[x*N+y]);};
    for(int x=0;x<N;x++){neg[x]=add(x,x);rep[x]=min(x,neg[x]);}
    auto sub=[&](int x,int y){return add(x,neg[y]);};
    auto bit=[&](int d,int t){const int k=d*N+t;return (mask[k/8]>>(k%8))&1;};
    for(int d=1;d<N;d++){if(bit(d,0))nonshort[d]=1;if(D[d]>0)nonshort[rep[d]]=nonshort[rep[D[d]]]=1;}
    auto nonlinear=[&](int x,int y,int z){
        int t=add(x,add(y,z));for(int d:{rep[sub(x,y)],rep[sub(x,z)],rep[sub(y,z)]})
            if((D[d]>=0&&D[d]!=t)||(!t&&nonshort[d])||bit(d,t))return true;
        return t&&D[rep[t]]==0;
    };
    auto oriented=[&](int x,int y,int z){int a=sub(y,x),b=sub(z,x);return min(a,b)*N+max(a,b);};
    vector<Vec> pos(F);for(int f=0;f<F;f++)for(int x=0;x<N;x++)if(state[key[f*N+x]]==1)pos[f].push_back(x);
    Vec heads(N*N,-1);vector<Placed> atlas;
    for(int f=0;f<F;f++){auto &p=pos[f];for(int i=2;i<int(p.size());i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
        int a=p[i],b=p[j],c=p[k],codes[]={oriented(a,b,c),oriented(b,c,a),oriented(c,a,b)};
        int vals[]={a,b,c},m=min({codes[0],codes[1],codes[2]});
        for(int t=0;t<3;t++)if(codes[t]==m){atlas.push_back({f,vals[t],heads[m]});heads[m]=atlas.size()-1;}
    }}
    ofstream out(w+"/known-triples-"+to_string(lo)+".txt");long long hashes=0,hits=0;int rejected=0;
    for(int f=lo;f<hi;f++){
        vector<pair<int,int>> open;for(int z=0;z<N;z++){int c=key[f*N+z];if(!state[c])open.emplace_back(c,z);}
        sort(open.begin(),open.end());
        for(int i=0,j;i<int(open.size());i=j){int c=open[i].first;j=i+1;while(j<int(open.size())&&open[j].first==c)j++;
            if(state[c])continue;
            Vec all=pos[f];const int fixed=all.size();
            for(int n=i;n<j;n++)all.push_back(open[n].second);
            bool found=false;
            for(int a=fixed;a<int(all.size())&&!found;a++)for(int b=1;b<a&&!found;b++)for(int k=0;k<b&&!found;k++){
                if(c>=150000&&b>=fixed)continue;
                int x=all[a],y=all[b],z=all[k];
                int code[]={oriented(x,y,z),oriented(y,z,x),oriented(z,x,y)},v[]={x,y,z};
                int m=min({code[0],code[1],code[2]});hashes++;
                if(heads[m]<0)continue;
                for(int o=0;o<3&&!found;o++)if(code[o]==m)for(int q=heads[m];q>=0;q=atlas[q].next){
                    const auto &p=atlas[q];int h=p.fragment,s=sub(v[o],p.anchor);if(h==f&&!s)continue;
                    hits++;int common[4],nc=0;for(int u:all){int t=key[h*N+sub(u,s)];if(t==c||state[t]==1){common[nc++]=u;if(nc==4)break;}}
                    if(nc<3||(nc==3&&!nonlinear(common[0],common[1],common[2])))continue;
                    int side=-1,pt=-1;if(f==h&&s&&nonshort[rep[s]]){side=2;pt=rep[s];}
                    if(side<0)for(int u:all)if(state[key[h*N+sub(u,s)]]==2){side=0;pt=u;break;}
                    if(side<0)for(int u:pos[h])if(state[key[f*N+add(u,s)]]==2){side=1;pt=u;break;}
                    if(side<0)continue;
                    out<<c<<" "<<f<<" "<<h<<" "<<s<<" "<<side<<" "<<pt<<" "<<nc;
                    for(int n=0;n<nc;n++)out<<" "<<common[n];out<<"\n";out.flush();state[c]=2;found=true;rejected++;break;
                }
            }
        }
    }
    cout<<lo<<" "<<hi<<" "<<hashes<<" triple keys "<<hits<<" positive alignments "<<rejected<<" excluded classes\n";
}

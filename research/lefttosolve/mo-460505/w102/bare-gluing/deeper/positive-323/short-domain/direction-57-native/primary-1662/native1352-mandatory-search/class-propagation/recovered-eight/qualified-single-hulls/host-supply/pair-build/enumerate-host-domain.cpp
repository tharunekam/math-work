// Enumerate every vector three-space, with all local partition types allowed by
// the 27-point plane lemma. The output is 13 little-endian u16 point indices
// per surviving space, independent of how many native orientations it permits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187;
uint16_t sumv[N][N], negv[N], rep[N], proj[N];
int fixedSum[N], powers[8]={1,3,9,27,81,243,729,2187};
vector<uint8_t> mask;
vector<uint16_t> carriers(N*N);
array<int,N> forcedPlane;
bool useForced=false;
uint64_t intersectionRemoved=0;
vector<int> local;
struct Block {int hole, support; array<int,3> arms;};
struct Pattern {int shortMask; array<int,3> blocks;};
vector<Block> blocks;
vector<Pattern> patterns;
uint64_t total=0, basic=0, compatible=0, fixedLongPlanes=0;
uint64_t shortExcluded[14]={},capBefore[14]={};
bool allowed(int a,int s){
    int index=a*N+s;
    return (fixedSum[a]<0||fixedSum[a]==s) && !(mask[index>>3]&(1<<(index%8)));
}
void localPatterns(){
    set<int> lines;
    for(int a=1;a<27;a++)if(rep[a]==a)local.push_back(a);
    for(int a:local)for(int b:local)if(a<b){
        int m=0;
        for(int x:{a,b,(int)rep[sumv[a][b]],(int)rep[sumv[a][negv[b]]]})
            m|=1<<(lower_bound(local.begin(),local.end(),x)-local.begin());
        lines.insert(m);
    }
    for(int l:lines)for(int i=0;i<13;i++)if(l&(1<<i)){
        Block b{i,l,{}};
        int k=0;
        for(int j=0;j<13;j++)if(j!=i && (l&(1<<j)))b.arms[k++]=j;
        if(k!=3)throw runtime_error("invalid projective line");
        blocks.push_back(b);
    }
    for(int a=0;a<52;a++)for(int b=a+1;b<52;b++)for(int c=b+1;c<52;c++){
        int used=0;
        for(int j:{a,b,c})used|=blocks[j].support^(1<<blocks[j].hole);
        if(__builtin_popcount((unsigned)used)!=9)continue;
        bool allOpen=true;
        for(int l:lines){
            bool opened=false;
            for(int j:{a,b,c}){
                auto& t=blocks[j];
                if(l!=t.support && (l & (t.support^(1<<t.hole))))opened=true;
            }
            if(!opened){allOpen=false;break;}
        }
        if(allOpen)patterns.push_back({8191^used,{a,b,c}});
    }
    if(lines.size()!=13 || blocks.size()!=52 || patterns.size()!=468)throw runtime_error("local counts");
}
#include "host-domains-arc.hpp"

void screen(const array<int,3>& gen,ofstream& out){
    total++;
    int xyz[27];
    for(int t=0;t<27;t++){
        int d=t,v=0;
        for(int g:gen){int a=d%3;d/=3;if(a)v=sumv[v][a==1?g:negv[g]];}
        xyz[t]=v;
    }
    array<int,13> dirs;
    for(int i=0;i<13;i++)dirs[i]=rep[xyz[local[i]]];
    if(useForced){
        int intersection=0;bool meetsLong=false;
        for(int a:dirs)if(forcedPlane[a]>=0){intersection++;if(forcedPlane[a]==1)meetsLong=true;}
        if(intersection!=13 && (intersection>1 || meetsLong)){intersectionRemoved++;return;}
    }
    int shorts=0,knownLong=0;
    for(int i=0;i<13;i++){
        int a=dirs[i],s=fixedSum[a];
        if(allowed(a,0))shorts|=1<<i;
        if(s>0){
            if(find(dirs.begin(),dirs.end(),rep[s])==dirs.end())return;
            knownLong++;
        }
    }
    basic++;
    capBefore[knownLong]++;
    if(__builtin_popcount((unsigned)shorts)<4)return;
    int ok[52];
    for(int j=0;j<52;j++){
        auto b=blocks[j];
        bool pos=true,neg=true;
        int s=dirs[b.hole];
        for(int i:b.arms){pos=pos&&allowed(dirs[i],s);neg=neg&&allowed(dirs[i],negv[s]);}
        ok[j]=int(pos)+2*int(neg);
    }
    int viableShorts=0;
    uint64_t usedBlocks=0;
    Types types;
    for(int k=0;k<468;k++){
        const auto& p=patterns[k];
        if((p.shortMask&~shorts) || !ok[p.blocks[0]] || !ok[p.blocks[1]] || !ok[p.blocks[2]])continue;
        if(jointScreen)types.set(k);
        viableShorts|=p.shortMask;
        for(int j:p.blocks)usedBlocks|=uint64_t(1)<<j;
    }
    if(!usedBlocks)return;
    if(jointScreen){retainCandidate(dirs,ok,types);return;}
    compatible++;
    if(knownLong)fixedLongPlanes++;
    shortExcluded[knownLong]++;
    for(int i=0;i<13;i++)if(viableShorts&(1<<i))carriers[N*dirs[i]]++;
    for(int j=0;j<52;j++)if(usedBlocks&(uint64_t(1)<<j)){
        auto& b=blocks[j];
        int s=dirs[b.hole];
        for(int i:b.arms){
            if(ok[j]&1)carriers[N*dirs[i]+s]++;
            if(ok[j]&2)carriers[N*dirs[i]+negv[s]]++;
        }
    }
    for(int d:dirs){
        int v=proj[d];
        char bytes[2]={static_cast<char>(v&255),static_cast<char>(v>>8)};
        out.write(bytes,2);
    }
}
int main(int argc,char**argv){
    if(argc!=10)throw runtime_error("usage: enumerate-host-domain mask.bin signed-axes.txt allowed.u16 carriers.u16 [proved-unique-host.txt [--joint-hosts]]");
    ifstream source(argv[1],ios::binary); mask=vector<uint8_t>((istreambuf_iterator<char>(source)),{});
    if(mask.size()!=(N*N+7)/8)throw runtime_error("wrong signed mask");
    for(int a=0;a<N;a++)for(int b=0;b<N;b++)sumv[a][b]=(a+b)%3+3*sumv[a/3][b/3];
    int n=0;
    fill(begin(fixedSum),end(fixedSum),-1);
    for(int a=0;a<N;a++){negv[a]=sumv[a][a];rep[a]=min<int>(a,negv[a]);if(a&&a==rep[a])proj[a]=n++;}
    ifstream roots(argv[2]);int a,s;
    while(roots>>a>>s){if(a!=rep[a]||fixedSum[a]!=-1||s<0||s>=N)throw runtime_error("wrong signed root");fixedSum[a]=s;}
    if(!roots.eof()||n!=1093)throw runtime_error("invalid signed root table");
    if(string(argv[6])!="--joint-hosts")throw runtime_error("expected --joint-hosts");
    jointScreen=true;
    loadExactBank(argv[7],argv[8]);
    if(argc>=6){
        useForced=true;forcedPlane.fill(-1);
        ifstream cert(argv[5]);int d,kind,size=0,shorts=0;
        while(cert>>d>>kind){
            if(d<=0 || d>=N || rep[d]!=d || forcedPlane[d]>=0 || (kind!=0&&kind!=1))throw runtime_error("bad forced host");
            forcedPlane[d]=kind;size++;if(!kind)shorts++;
        }
        if(!cert.eof() || size!=13 || shorts!=4)throw runtime_error("wrong forced host size");
    }
    loadPairTable(argv[9]);
    localPatterns();ofstream out(argv[3],ios::binary);
    if(!out)throw runtime_error("could not open output");
    for(int a=0;a<7;a++)for(int b=a+1;b<7;b++)for(int c=b+1;c<7;c++){
        array<int,3> piv={a,b,c};vector<pair<int,int>> cells;
        for(int i=0;i<3;i++)for(int j=piv[i]+1;j<7;j++)if(j!=b&&j!=c)cells.emplace_back(i,j);
        int max=1;for(auto e:cells)max*=3;
        for(int k=0;k<max;k++){
            array<int,3> gen={powers[a],powers[b],powers[c]};int t=k;
            for(auto [i,j]:cells){gen[i]+=t%3*powers[j];t/=3;}
            screen(gen,out);
        }
    }
    if(jointScreen)propagateObligations(out);
    cerr<<"exact rows "<<exactRowsRead<<" physical required spaces "<<exactRequiredSpaces
        <<" removed unavailable "<<absentExactSpaces<<" exact supported models "<<exactModelsHit
        <<" unsigned type deletions "<<inputLabelsPruned<<"\n";
    cerr<<"companion-inconsistent unsigned types "<<deletedPairTypes<<" rejected exact models "<<deletedNativeModels<<"\n";
    if(total!=925771 || !out)throw runtime_error("incorrect Grassmann enumeration or output");
    ofstream counts(argv[4],ios::binary);
    if(!counts)throw runtime_error("cannot write carrier counts");
    for(int v:carriers){char z[2]={static_cast<char>(v&255),static_cast<char>(v>>8)};counts.write(z,2);}
    if(!counts)throw runtime_error("could not write all signed counts");
    cout<<"{\"universe\":"<<total<<",\"intersection_removed\":"<<intersectionRemoved<<",\"basic\":"<<basic<<",\"allowed\":"<<compatible<<",\"contains_prescribed_long\":"<<fixedLongPlanes<<",\"allowed_by_prescribed_long_count\":[";
    for(int i=0;i<14;i++)cout<<(i?",":"")<<shortExcluded[i];
    cout<<"],\"basic_by_prescribed_long_count\":[";
    for(int i=0;i<14;i++)cout<<(i?",":"")<<capBefore[i];
    cout<<"],\"joint_rounds\":[";
    for(size_t i=0;i<arcRounds.size();i++){
        auto r=arcRounds[i];cout<<(i?",":"")<<"["<<r[0]<<","<<r[1]<<","<<r[2]<<"]";
    }
    cout<<"]}\n";
    return 0;
}

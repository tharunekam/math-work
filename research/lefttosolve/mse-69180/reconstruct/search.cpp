#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
constexpr int vertices=57, ne=171, capacity=180;
int n,m;
array<array<int,2>,ne> graph;
vector<vector<int>> code;
array<vector<int>,capacity> incident;
vector<unsigned char> legal;
vector<vector<unsigned char>> bad;
vector<vector<int>> conflict;
vector<int> crossCount;
vector<int> p,elite;
array<int,ne> active;
mt19937 gen;
int best=1000000;
void scoreSave(int s,const string& file){
    if(s>=best)return;
    best=s;elite=p;
    cerr<<"best "<<s<<'\n';
    ofstream out(file);out<<s<<'\n';for(auto x:p)out<<x<<' ';out<<'\n';
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    ifstream in(argv[1],ios::binary);int dims[3];in.read((char*)dims,sizeof dims);n=dims[0];m=dims[1];if(n<vertices||n>capacity||m!=n*(n-1)/2||dims[2]!=ne)return 2;
    code.assign(n,vector<int>(n));legal.resize(m);bad.assign(m,vector<unsigned char>(m));conflict.resize(m);crossCount.resize(m);p.resize(n);
    in.read((char*)&graph,sizeof graph);for(auto &v:code)in.read((char*)v.data(),4*n);
    in.read((char*)legal.data(),m);for(auto &v:bad)in.read((char*)v.data(),m);if(!in)return 3;
    for(int i=0;i<ne;i++)for(int v:graph[i])incident[v].push_back(i);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(bad[i][j])conflict[i].push_back(j);
    gen.seed(atoi(argv[3]));
    for(int trial=0;trial<300;trial++){
        iota(p.begin(),p.end(),0);
        if(trial%5 && !elite.empty()){
            p=elite;for(int j=0;j<2+trial%7;j++)swap(p[gen()%vertices],p[gen()%n]);
        }else shuffle(p.begin(),p.end(),gen);
        fill(crossCount.begin(),crossCount.end(),0);int s=0;
        for(int i=0;i<ne;i++){
            auto [a,b]=graph[i];int e=active[i]=code[p[a]][p[b]];
            s+=crossCount[e]+5*!legal[e];for(int j:conflict[e])++crossCount[j];
        }
        for(int t=0;t<80000;t++){
            if(!s){scoreSave(s,argv[2]);return 0;}
            int u=gen()%vertices, v=gen()%n;
            if(gen()%4!=0){
                for(int z=0;z<30;z++){int g=gen()%ne;if(crossCount[active[g]] || !legal[active[g]]){u=graph[g][gen()&1u];break;}}
            }
            if(u==v)continue;
            int touched[12],old[12],next[12],k=0;
            for(int i:incident[u])if(graph[i][0]!=v&&graph[i][1]!=v)touched[k++]=i;
            for(int i:incident[v])if(graph[i][0]!=u&&graph[i][1]!=u)touched[k++]=i;
            swap(p[u],p[v]);int ds=0;
            for(int j=0;j<k;j++){
                auto [a,b]=graph[touched[j]];old[j]=active[touched[j]];next[j]=code[p[a]][p[b]];
                ds+=crossCount[next[j]]-crossCount[old[j]]+5*(int(legal[old[j]])-int(legal[next[j]]));
            }
            for(int j=0;j<k;j++)for(int l=0;l<k;l++){
                ds-=bad[old[j]][next[l]];
                if(j<l)ds+=bad[old[j]][old[l]]+bad[next[j]][next[l]];
            }
            double temp=(trial%5==0?1.7:.7)*exp(-3.5*t/80000.);
            if(ds<=0||generate_canonical<double,32>(gen)<exp(-ds/temp)){
                s+=ds;for(int j=0;j<k;j++){
                    for(int q:conflict[old[j]])--crossCount[q];
                    for(int q:conflict[next[j]])++crossCount[q];
                    active[touched[j]]=next[j];
                }
                scoreSave(s,argv[2]);
            }else swap(p[u],p[v]);
        }
    }
}

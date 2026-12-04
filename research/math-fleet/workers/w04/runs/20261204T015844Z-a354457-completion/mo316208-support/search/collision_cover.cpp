// Keep exact row counts while moving through overlapping neutral rows. Accept only a true path forest.
#include <algorithm>
#include <array>
#include <chrono>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
struct Row{int type;vector<int> columns;vector<pair<int,int>> edges;};
vector<Row> rows;vector<int> bytype[9],bycol[9][320];int count_slot[320]={};vector<int> selected,last_move;mt19937 gen;int primary,nc,nv,highN;
void insert(int id,int delta){for(int c:rows[id].columns)count_slot[c]+=delta;}
int collisions(){int s=0;for(int c=0;c<nc;++c)s+=max(0,count_slot[c]-1);return s;}
int local_cost(int id,const vector<int>&weight){int z=0;for(int c:rows[id].columns){if(c<highN)z+=count_slot[c]?16*count_slot[c]:-weight[c];else if(count_slot[c])z+=34*count_slot[c];}return z;}
vector<int> cycle_rows(){
    vector<int> nxt(nv,-1),tag(nv,-1);for(int j=0;j<selected.size();++j)for(auto[a,b]:rows[selected[j]].edges){nxt[a]=b;tag[a]=j;}
    vector<int> stamp(nv,-1);for(int start=0;start<nv;start++){if(stamp[start]>=0)continue;int u=start;while(u>=0 && stamp[u]<0){stamp[u]=start;u=nxt[u];}if(u>=0&&stamp[u]==start){vector<int>ids;int v=u;do{ids.push_back(tag[v]);v=nxt[v];}while(v!=u);return ids;}}return {};
}
vector<int> sample_profile(int q){int ordinary=100-5*q;vector<array<int,3>> possible;for(int a=0;a*3<=ordinary;a++)for(int b=0;a*3+b*4<=ordinary;b++)if((ordinary-a*3-b*4)%5==0)possible.push_back({a,b,(ordinary-a*3-b*4)/5});auto p=possible[gen()%possible.size()];vector<int> types={6};for(int i=0;i<q;i++){types.push_back(7);types.push_back(8);}for(int k=0;k<3;k++)for(int j=0;j<p[k];j++)types.push_back(3+k);shuffle(types.begin(),types.end(),gen);return types;}
int main(int argc,char**argv){
    if(argc!=7)return 2;ifstream file(argv[1]);ofstream log(argv[2]);int seconds=stoi(argv[3]),qlo=stoi(argv[4]),qhi=stoi(argv[5]),seed=stoi(argv[6]);gen.seed(seed);int nr;file>>nc>>primary>>nv>>nr;highN=primary-1;
    for(int i=0;i<nr;i++){int id,kind,n;file>>id>>kind>>n;Row row;row.type=kind==0?n/2:5+kind;for(int j=0;j<n;j++){int c;file>>c;row.columns.push_back(c);bycol[row.type][c].push_back(i);}file>>n;for(int j=0;j<n;j++){int a,b;file>>a>>b;row.edges.emplace_back(a,b);}bytype[row.type].push_back(i);rows.push_back(row);}
    int best=1000,actual=0;unsigned long long total=0,restarts=0;auto until=chrono::steady_clock::now()+chrono::seconds(seconds);
    while(chrono::steady_clock::now()<until){int q=qlo+gen()%(qhi-qlo+1);vector<int> types=sample_profile(q),weight(highN,9);selected.clear();fill(count_slot,count_slot+nc,0);++restarts;
        for(int type:types){int pick=-1,bscore=100000;auto &cand=bytype[type];for(int j=0;j<min(600,(int)cand.size());++j){int id=cand[gen()%cand.size()];int v=local_cost(id,weight)*8+(gen()%24);if(v<bscore){pick=id;bscore=v;}}selected.push_back(pick);insert(pick,1);}last_move.assign(selected.size(),-1000);int local_best=collisions(),stale=0;
        for(int step=0;step<100000;step++){
            if((++total%128)==0&&chrono::steady_clock::now()>=until)break;int damage=collisions();vector<int> repair;
            if(damage<=best){bool logit=damage<best; if(damage==0){++actual;repair=cycle_rows();logit=true;}if(logit){best=damage;log<<"{\"q\":"<<q<<",\"damage\":"<<damage<<",\"acyclic\":"<<((damage==0&&repair.empty())?"true":"false")<<",\"iteration\":"<<total<<",\"row_ids\":[";for(int i=0;i<selected.size();i++)log<<(i?",":"")<<selected[i];log<<"]}\n";log.flush();}if(damage==0&&repair.empty()){cout<<"complete\n";return 0;}}
            if(damage<local_best){local_best=damage;stale=0;}else ++stale;if(stale>14000)break;
            if(stale>0&&stale%300==0){for(int c=0;c<highN;++c){if(count_slot[c]==0)weight[c]=min(55,weight[c]+2);else weight[c]=max(8,weight[c]-1);}}
            if(repair.empty())for(int j=0;j<selected.size();j++){bool hit=false;for(int c:rows[selected[j]].columns)if(count_slot[c]>1){hit=true;break;}if(hit&&step-last_move[j]>2)repair.push_back(j);}
            int j=(repair.empty()||gen()%20==0)?gen()%selected.size():repair[gen()%repair.size()];int old=selected[j],type=rows[old].type;insert(old,-1);
            vector<int> empty;for(int c=0;c<highN;++c)if(!count_slot[c]&&!bycol[type][c].empty())empty.push_back(c);
            int pick=-1,bscore=100000;bool noise=gen()%100<4;auto consider=[&](int id){if(id==old)return;int score=local_cost(id,weight)*16+(gen()%(noise?290:54));if(score<bscore){bscore=score;pick=id;}};
            if(!empty.empty())for(int n=0;n<min(3,(int)empty.size());n++){int c=empty[gen()%empty.size()];auto &ls=bycol[type][c];if(ls.size()<120)for(int id:ls)consider(id);else for(int t=0;t<120;++t)consider(ls[gen()%ls.size()]);}
            auto &all=bytype[type];for(int n=0;n<35;++n)consider(all[gen()%all.size()]);if(pick<0)pick=old;selected[j]=pick;insert(pick,1);last_move[j]=step;
        }
    }
    cout<<"best="<<best<<" integral="<<actual<<" moves="<<total<<" restarts="<<restarts<<'\n';
}

#include <bits/stdc++.h>
using namespace std; using U=uint64_t; using W=bitset<192>; using V=array<int,3>;
vector<W> opts,coexist; vector<vector<W>> choices; unordered_map<W,int> fail; U nodes,limit;
int dfs(W u,int b){
 if(++nodes>limit)return -1; if(u.none())return 1; if(!b)return 0;
 auto it=fail.find(u);if(it!=fail.end()&&it->second>=b)return 0;
 int hist[193]={};for(const W&m:opts)++hist[(m&u).count()];int gain=0,left=b;
 for(int i=192;i>0&&left;i--){int n=min(left,hist[i]);gain+=n*i;left-=n;}
 if(gain<(int)u.count()){fail[u]=max(fail[u],b);return 0;}
 W rem=u;int n=0;while(rem.any()){size_t j=192;int degree=193;for(size_t i=rem._Find_first();i<192;i=rem._Find_next(i)){int x=(coexist[i]&rem).count();if(x<degree){degree=x;j=i;}}assert(j<192);rem&=~coexist[j];if(++n>b){fail[u]=max(fail[u],b);return 0;}}
 size_t j=192;for(size_t i=u._Find_first();i<192;i=u._Find_next(i))if(j==192||choices[i].size()<choices[j].size())j=i;assert(j<192);
 vector<W> q;for(const W&m:choices[j]){W k=m&u;if(find(q.begin(),q.end(),k)==q.end())q.push_back(k);}vector<W> best;for(const W&m:q){bool dom=false;for(const W&k:q)if(k!=m&&(m&k)==m){dom=true;break;}if(!dom)best.push_back(m);}stable_sort(best.begin(),best.end(),[](const W&a,const W&c){return a.count()>c.count();});for(const W&m:best){int z=dfs(u&~m,b-1);if(z!=0)return z;}fail[u]=max(fail[u],b);return 0;
}
int det(V a,V b,V c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
int main(int argc,char**argv){assert(argc==2);limit=stoull(argv[1]);vector<V> pts;vector<int> pg,ex,fs;vector<U> fm;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});assert(pts.size()==13);for(int m=0;m<8192;m++){if(__builtin_popcount(m)==3){vector<V> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);(det(q[0],q[1],q[2])%3?ex:pg).push_back(m);}if(__builtin_popcount(m)==5)fs.push_back(m);}assert(pg.size()==52&&ex.size()==234&&fs.size()==1287);for(int f:fs){U m=0;for(int i=0;i<52;i++)if((f&pg[i])==pg[i])m|=1ull<<i;assert(m);fm.push_back(m);}
 vector<pair<U,U>> seeds={{803191,468},{2376055,1404},{2638199,2808},{2900087,1404},{2900279,2808},{2900311,5616},{19153015,2808},{19415159,5616},{19677299,1404},{19677301,2808},{1109428660,5616},{1109429168,1404},{13157600269,156},{1100587502001,1404},{1100587502008,468},{1100618959284,2808},{1100621056432,702}};
 U excluded=0,feasible=0,unknown=0,exlabels=0,flabels=0,ulabels=0,sumNodes=0;
 for(auto [d,orb]:seeds){assert(__builtin_popcountll(d)==10);vector<int> rows;for(int i=0;i<1287;i++)if(!(fm[i]&~d))rows.push_back(fs[i]);assert(rows.size()<192);vector<W> raw;for(int e:ex){W m;for(int j=0;j<(int)rows.size();j++)if((e&rows[j])==e)m.set(j);if(m.any()&&find(raw.begin(),raw.end(),m)==raw.end())raw.push_back(m);}opts.clear();for(const W&m:raw){bool dom=false;for(const W&k:raw)if(m!=k&&(m&k)==m){dom=true;break;}if(!dom)opts.push_back(m);}choices.assign(rows.size(),{});coexist.assign(rows.size(),{});for(size_t j=0;j<rows.size();j++)coexist[j].set(j);for(const W&m:opts)for(size_t j=m._Find_first();j<192;j=m._Find_next(j)){choices[j].push_back(m);coexist[j]|=m;}nodes=0;fail.clear();W initial;for(size_t j=0;j<rows.size();j++)initial.set(j);int result=dfs(initial,15);sumNodes+=nodes;if(result==0){++excluded;exlabels+=orb;}else if(result==1){++feasible;flabels+=orb;}else{++unknown;ulabels+=orb;}cout<<"seed="<<d<<" orbit="<<orb<<" rows="<<rows.size()<<" status="<<result<<" nodes="<<nodes<<endl;}
 assert(excluded+feasible+unknown==17&&exlabels+flabels+ulabels==39702);cout<<"budget=15 limit="<<limit<<" excluded="<<excluded<<" feasible="<<feasible<<" unknown="<<unknown<<" exlabels="<<exlabels<<" flabels="<<flabels<<" ulabels="<<ulabels<<" nodes="<<sumNodes<<endl;
}

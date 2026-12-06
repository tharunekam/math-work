from pathlib import Path
import hashlib
src = Path('w67_pg_six_screen.cpp').read_text()
assert hashlib.sha256(src.encode()).hexdigest() == '890a0b7b8431c7761f680160ac6380f4ae503b93d9b7da13191233d4089e0d20'
old = src[src.index('vector<W> opts;'):src.index('int main()')]
new = '''vector<W> opts; vector<vector<W>> choices; vector<W> coexist; unordered_map<W,int,Hash> fail; U nodes,packCuts,topCuts; const U limit=2000;
// Greedy packing: no one remaining triple can cover two selected rows.
int pack(W u,int b){int count=0;while(u){int j=-1,m=129;for(W w=u;w;w&=w-1){U lo=(U)w;int i=lo?__builtin_ctzll(lo):64+__builtin_ctzll((U)(w>>64));int n=pc(coexist[i]&u);if(n<m){j=i;m=n;}}assert(j>=0);u&=~coexist[j];if(++count>b)return count;}return count;}
// 0 = proven impossible, 1 = explicit cover exists, 2 = resource cutoff.
int dfs(W u,int b){if(++nodes>limit)return 2;if(!u)return 1;if(b==0)return 0;auto it=fail.find(u);if(it!=fail.end()&&it->second>=b)return 0;int hist[129]={},j=-1;for(W m:opts)++hist[pc(m&u)];int g=0,left=b;for(int i=128;i>0&&left;i--){int n=min(left,hist[i]);g+=n*i;left-=n;}if(g<pc(u)){++topCuts;fail[u]=max(fail[u],b);return 0;}if(pack(u,b)>b){++packCuts;fail[u]=max(fail[u],b);return 0;}
for(int i=0;i<(int)choices.size();i++)if((u>>i&1)&&(j<0||choices[i].size()<choices[j].size()))j=i;vector<W> q;for(W m:choices[j])q.push_back(m&u);sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());vector<W> best;for(W m:q){bool dom=false;for(W k:q)if(k!=m&&(m&k)==m){dom=true;break;}if(!dom)best.push_back(m);}sort(best.begin(),best.end(),[](W a,W c){return pc(a)>pc(c);});for(W m:best){int r=dfs(u&~m,b-1);if(r)return r;}fail[u]=max(fail[u],b);return 0;}
'''
src = src.replace(old,new)
old = 'choices.assign(rows.size(),{});for(W m:opts)for(int j=0;j<(int)rows.size();j++)if(m>>j&1)choices[j].push_back(m);'
new = 'choices.assign(rows.size(),{});coexist.assign(rows.size(),0);for(int j=0;j<(int)rows.size();j++)coexist[j]=W(1)<<j;for(W m:opts)for(int j=0;j<(int)rows.size();j++)if(m>>j&1){choices[j].push_back(m);coexist[j]|=m;}'
assert old in src
src = src.replace(old,new).replace('if(r)cout<<"case "','cout<<"case "').replace('<<" maxRows="<<maxRows', '<<" maxRows="<<maxRows<<" packCuts="<<packCuts<<" topCuts="<<topCuts')
Path('w67_pg_six_packing.cpp').write_text(src)

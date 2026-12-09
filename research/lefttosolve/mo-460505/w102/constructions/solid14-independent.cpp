#include <bits/stdc++.h>
using namespace std;using M=uint64_t;using V=array<int,4>;
int pop(M x){return __builtin_popcountll(x);} M bit(int i){return M(1)<<i;}
V canon(V a){for(int x:a)if(x){if(x==2)for(int&y:a)y=(3-y)%3;break;}return a;}
V sum(V a,V b,int k){for(int i=0;i<4;i++)a[i]=(a[i]+k*b[i]+3)%3;return canon(a);}
vector<V> p;map<V,int> id;vector<M> lines;M full;long long countcap[11],success[11],eligible[11];
struct Solver{vector<M> edge,big;int n,need;bool tail(M r,int k){if(!k)return true;if(pop(r)<3*k)return false;int pivot=-1,least=1000;for(M z=r;z;z&=z-1){int i=__builtin_ctzll(z),cnt=0;for(M f:big)if((f&r)==f&&(f&bit(i)))cnt++;if(cnt<least){least=cnt;pivot=i;}if(!cnt)break;}for(M f:big)if((f&r)==f&&(f&bit(pivot))&&tail(r^f,k-1))return true;return pop(r)>3*k&&tail(r^bit(pivot),k);}
 bool choose(M r,int j,int used){if(used>=need){++eligible[n];if(tail(r,14-used))return true;}if(used==14)return false;M unionmask=0;for(int k=j;k<(int)edge.size();k++)if((r&edge[k])==edge[k])unionmask|=edge[k];if(used+pop(unionmask)/2<need)return false;for(int k=j;k<(int)edge.size();k++)if((edge[k]&r)==edge[k]&&choose(r^edge[k],k+1,used+1))return true;return false;}
};
void visit(M s,int first){int n=pop(s);++countcap[n];if(n>=7){Solver a;a.n=n;a.need=42-(40-n);for(M l:lines){M f=l&~s;(pop(f)==2?a.edge:a.big).push_back(f);}if(a.choose(full^s,0,0))++success[n];}for(int i=first;i<40;i++)if(!(s&bit(i))){M t=s|bit(i);bool ok=true;for(int j=0;j<40&&ok;j++)if(s&bit(j)){M others=bit(id.at(sum(p[i],p[j],1)))|bit(id.at(sum(p[i],p[j],2)));if(others&s)ok=false;}if(ok)visit(t,i+1);}}
int main(){for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++){V v{a,b,c,d};if(v!=V{}&&canon(v)==v){id[v]=p.size();p.push_back(v);}}assert(p.size()==40);full=bit(40)-1;set<M> l;for(int i=0;i<40;i++)for(int j=i+1;j<40;j++)l.insert(bit(i)|bit(j)|bit(id.at(sum(p[i],p[j],1)))|bit(id.at(sum(p[i],p[j],2))));lines.assign(l.begin(),l.end());assert(lines.size()==130);M axes=0;for(int i=0;i<4;i++){V v{};v[i]=1;axes|=bit(id.at(v));}visit(axes,0);for(int n=4;n<=10;n++)cout<<n<<" "<<countcap[n]<<" "<<success[n]<<" "<<eligible[n]<<"\n";}

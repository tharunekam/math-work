#include "canonical-ten-geometry.hpp"
using Kern=array<int,3>;
int dot9(int a,int b){int s=0;for(int i=0;i<9;i++){s+=(a%3)*(b%3)*(i==8?2:1);a/=3;b/=3;}return s%3;}
Kern normal(Kern r){
 int p=0;for(int j=0;j<9&&p<3;j++){
  int i=p;while(i<3&&!digit(r[i],j))i++;if(i==3)continue;
  swap(r[i],r[p]);if(digit(r[p],j)==2)r[p]=opposite[r[p]];
  for(int k=0;k<3;k++)if(k!=p){int c=digit(r[k],j);if(c)r[k]=sum(r[k],c==1?opposite[r[p]]:r[p]);}p++;
 }return r;
}
int main(){
 prepare();ifstream in("standard-ten.txt");vector<pair<int,int>> labels;vector<Shape> cases;int id,sign,n,rank,disc;
 while(in>>id>>sign>>n>>rank>>disc){Shape s;for(auto& b:s.blocks)for(int& v:b)in>>v;s.coords.resize(n);for(int&v:s.coords){in>>v;v=rep(v);}
  if(rank==9&&id!=11){if(disc!=2)throw runtime_error("rank nine form");labels.push_back({id,sign});cases.push_back(s);}}
 vector<int> iso;for(int a=1;a<19683;a++)if(a==rep(a)&&!dot9(a,a))iso.push_back(a);
 vector<uint32_t> ok(19683);
 for(int j=0;j<(int)cases.size();j++)for(int a:iso){
  Shape S=cases[j];for(int&v:S.coords)v=rep(quotient(a,v));
  array<bool,N> scratch{};if(protected_points(S,scratch))ok[a]|=1u<<j;}
 int Niso=iso.size(),w=(Niso+63)/64;vector<vector<uint64_t>> orth(Niso,vector<uint64_t>(w));
 for(int ia=0;ia<Niso;ia++)for(int ib=ia+1;ib<Niso;ib++)if(!dot9(iso[ia],iso[ib]))orth[ia][ib/64]|=1ull<<(ib%64);
 vector<set<Kern>> kernels(cases.size());
 for(int ia=0;ia<Niso;ia++){int a=iso[ia];if(!ok[a])continue;
  for(int bw=0;bw<w;bw++)for(uint64_t bs=orth[ia][bw];bs;bs&=bs-1){
   int ib=64*bw+__builtin_ctzll(bs),b=iso[ib];auto C=secant(a,b);if(C[0]<b||C[1]<b)continue;
   uint32_t line=ok[a]&ok[b]&ok[C[0]]&ok[C[1]];if(!line)continue;
   for(int cw=bw;cw<w;cw++)for(uint64_t bits=orth[ia][cw]&orth[ib][cw];bits;bits&=bits-1){
    int c=iso[64*cw+__builtin_ctzll(bits)];if(c==C[0]||c==C[1])continue;
    uint32_t m=line&ok[c];if(!m)continue;
    for(int v:{a,b,C[0],C[1]}){auto r=secant(c,v);if(r[0]<c||r[1]<c){m=0;break;}m&=ok[r[0]]&ok[r[1]];if(!m)break;}
    Kern K=normal({a,b,c});for(int j=0;j<(int)cases.size();j++)if(m>>j&1)if(!kernels[j].insert(K).second)throw runtime_error("duplicate physical precursor");
   }
  }
 }
 vector<set<Kern>> prev(cases.size());ifstream old("rank-nine-small-pre.bin",ios::binary);array<unsigned char,16> p;
 while(old.read((char*)p.data(),16)){int v[8];for(int i=0;i<8;i++)v[i]=p[2*i]+p[2*i+1]*256;auto it=find(labels.begin(),labels.end(),make_pair(v[0],v[1]));if(it==labels.end())throw runtime_error("different input");prev[it-labels.begin()].insert(normal({v[2],v[3],v[4]}));}
 for(int j=0;j<(int)cases.size();j++){
  if(prev[j]!=kernels[j])throw runtime_error("complete independent precursor roster differs");
  cout<<labels[j].first<<' '<<labels[j].second<<' '<<kernels[j].size()<<'\n';}
}

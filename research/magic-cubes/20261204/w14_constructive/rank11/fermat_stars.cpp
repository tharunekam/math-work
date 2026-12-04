#define main archived_supported_main
#include "supported_axes.cpp"
#undef main
int main(int argc,char** argv){
 if(argc!=2)return 1;ifstream f(argv[1]);int n;f>>n;vector<mpq_class> u(n);for(auto& q:u){mpz_class a,b,c,d;f>>a>>b>>c>>d;q=mpq_class(a,b);for(int t=0,v;t<12;t++)f>>v;}
 vector<int> order(n),ids(n);for(int i=0;i<n;i++)ids[i]=i;sort(ids.begin(),ids.end(),[&](int i,int j){return u[i]<u[j];});for(int i=0;i<n;i++)order[ids[i]]=i;
 vector<Local> loc;vector<vector<uint8_t>> eligible;
 vector<int> good(n);
 for(int p=2000001;*min_element(good.begin(),good.end())<25;p++)if(p%3==1&&prime(p)){
  auto t=prep(p,u);if(t.u3.empty())continue;vector<int> cnt(p);for(int v:t.u3)cnt[v]++;vector<uint8_t> ok(n);for(int i=0;i<n;i++){ok[i]=(cnt[t.u3[i]]==1);good[i]+=ok[i];}
  loc.push_back(move(t));eligible.push_back(move(ok));
 }
 cerr<<"prime tables "<<loc.size()<<" maximum prime "<<loc.back().p<<endl;
 constexpr int first=10,total=25,tern=59049;
 vector<int> key(n),next(n),head(tern*2,-1);uint64_t pairs=0,triples=0;
 for(int i=0;i<n;i++){
  array<int,total> taps;int g=0;
  for(size_t t=0;t<loc.size()&&g<total;t++)if(eligible[t][i])taps[g++]=t;if(g!=total)throw runtime_error("insufficient center-good primes");
  fill(key.begin(),key.end(),0);
  for(int s=0;s<first;s++){
   const auto& t=loc[taps[s]];auto& yy=t.u3;int a=yy[i];
   for(int j=0;j<n;j++){int d=yy[j]-a;if(d<0)d+=t.p;key[j]=3*key[j]+(d?t.ch[d]:0);}
  }
  for(int j=0;j<n;j++)if(i!=j){int h=key[j]+(order[j]<order[i]?tern:0);next[j]=head[h];head[h]=j;}
  for(int j=0;j<n;j++)if(i!=j&&next[j]>=0){
   vector<int> group;
   for(int k=next[j];k>=0;k=next[k]){
    bool ok=true;for(int s=first;s<total;s++){const auto& t=loc[taps[s]];int d=t.u3[j]-t.u3[i],e=t.u3[k]-t.u3[i];if(d<0)d+=t.p;if(e<0)e+=t.p;if(t.ch[d]!=t.ch[e]){ok=false;break;}}
    if(ok){group.push_back(k);pairs++;cout<<"pair "<<i<<' '<<j<<' '<<k<<'\n';}
   }
   for(size_t k=0;k<group.size();k++)for(size_t h=k+1;h<group.size();h++){cout<<"triple "<<i<<' '<<j<<' '<<group[k]<<' '<<group[h]<<'\n';triples++;}
  }
  for(int j=0;j<n;j++)if(i!=j)head[key[j]+(order[j]<order[i]?tern:0)]=-1;
 }
 cerr<<"positive ordinary Fermat points "<<n<<" directed differences "<<uint64_t(n)*(n-1)<<" same-side signatures "<<total<<" residual pairs "<<pairs<<" residual triples "<<triples<<'\n';
}

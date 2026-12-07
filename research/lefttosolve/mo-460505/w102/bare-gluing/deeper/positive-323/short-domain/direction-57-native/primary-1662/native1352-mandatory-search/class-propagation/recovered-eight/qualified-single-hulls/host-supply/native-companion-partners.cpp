// Screen each nonreserved native row against all mandatory host domains by original physical signs.
#define main previous_scalar_entry
#include "companion-native-arcs.cpp"
#undef main
int main(int argc,char**argv){
 require(argc==4,"usage: exports-directory physical-pairs output.tsv");
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)addv[x][y]=(x%3+y%3)%3+3*addv[x/3][y/3];
 for(int x=0;x<N;x++){invv[x]=addv[x][x];repv[x]=min<int>(x,invv[x]);}
 Bank b;b.load(argv[1]);b.ingest(argv[2]);
 ifstream in(string(argv[1])+"/rows.tsv");ofstream out(argv[3]);require(in&&out,"missing bank or output");
 vector<Row> rows;map<vector<pair<int,int>>,vector<int>> identical;array<int,M> offsets{};vector<int> slots;
 vector<Bits> hostAxis(N,b.zero);
 for(int m,id;in>>m>>id;){
  Row r{m,id,{},{}};int slot=b.begin[m]*64+offsets[m]++;slots.push_back(slot);
  for(int j=0;j<13;j++){int d,t;in>>d>>t;r.cells.emplace_back(d,t);b.put(hostAxis[d],slot);}
  int n,k;in>>n;while(n--){in>>k;r.demanded.push_back(k);}
  require(bool(in),"truncated native record");identical[r.cells].push_back(slot);rows.push_back(move(r));
 }
 vector<Bits> veto(rows.size());vector<size_t> intrinsic;
 for(size_t a=0;a<rows.size();a++){auto& r=rows[a];if(r.m==19 || r.m==7)continue;
  vector<int> qs=r.demanded;qs.insert(qs.end(),b.fixed.begin(),b.fixed.end());
  Bits hit=b.zero,one=b.zero,two=b.zero,same=b.zero;vector<int> shorts;
  for(int k:qs){
   if(!b.cache.count(k)){Bits bitmap(b.words);b.directlyBlocked(k,bitmap);b.cache.emplace(k,move(bitmap));}
   const auto& conflict=b.cache.at(k);for(int w=0;w<b.words;w++)hit[w]|=conflict[w];
   if(k%N==0)shorts.push_back(k/N);
  }
  for(int x:shorts)for(int y:shorts)if(x<y){
   for(int z:{int(repv[addv[x][y]]),int(repv[addv[x][invv[y]]])}){
    const auto& requireShort=b.get(b.signedDemand,z*N);for(int w=0;w<b.words;w++)hit[w]|=requireShort[w];
   }
  }
  for(int slot:identical.at(r.cells))b.put(same,slot);
  Bits geometric=b.zero;
  for(auto [d,t]:r.cells){const auto& inside=hostAxis[d],&otherLong=b.longIn[d];
   for(int w=0;w<b.words;w++){two[w]|=one[w]&inside[w];one[w]|=inside[w];geometric[w]|=t?inside[w]:otherLong[w];}
  }
  for(int w=0;w<b.words;w++)hit[w]|=(geometric[w]|two[w])&~same[w];
  if(hit[slots[a]/64]>>(slots[a]%64)&1)intrinsic.push_back(a);veto[a]=move(hit);
 }
 for(size_t a:intrinsic){int i=slots[a];b.live[i/64]^=1ULL<<(i%64);b.sizes[rows[a].m]--;out<<0<<" "<<rows[a].m<<" "<<rows[a].id<<" -1 1\n";}
 cerr<<"intrinsic "<<intrinsic.size()<<"\n";int wave=1;for(;;){
  vector<size_t> gone;
  for(size_t a=0;a<rows.size();a++){
   const auto& r=rows[a];int i=slots[a];if(r.m==19 || r.m==7 || !(b.live[i/64]>>(i%64)&1))continue;
   int fail=-1;
   for(int m=0;m<M;m++)if(m!=r.m){bool supported=false;
    for(int w=b.begin[m];w<b.end[m];w++)if(b.live[w]&~veto[a][w]){supported=true;break;}
    if(!supported && (fail<0 || b.sizes[m]<b.sizes[fail]))fail=m;
   }
   if(fail>=0){gone.push_back(a);out<<wave<<" "<<r.m<<" "<<r.id<<" "<<fail<<" "<<b.sizes[fail]<<"\n";}
  }
  if(gone.empty())break;
  cerr<<"wave "<<wave<<" exclusions "<<gone.size()<<"\n";
  for(size_t a:gone){int i=slots[a];b.live[i/64]^=1ULL<<(i%64);b.sizes[rows[a].m]--;}
  if(*min_element(b.sizes.begin(),b.sizes.end())==0){cerr<<"empty mandatory domain\n";break;}wave++;
 }
 for(int m=0;m<M;m++)cerr<<m<<":"<<b.sizes[m]<<(m+1==M?'\n':' ');
}

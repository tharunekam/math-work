#define main archived_incident_main
#include "incident.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=3)return 1;int h=stoi(argv[2]);ifstream f(argv[1]);int n;f>>n;vector<array<mpq_class,2>> pts(n);
 for(auto& q:pts){mpz_class a,b,c,d;f>>a>>b>>c>>d;q={mpq_class(a,b),mpq_class(c,d)};for(int i=0,v;i<12;i++)f>>v;}
 if(!f)throw runtime_error("bad positive rows");
 const int i=2,j=11;mpz_class D("13293998056584952174157235");vector<Incidence> local;
 vector<pair<int,int>> co;for(int a=-h;a<=h;a++)for(int b=-h;b<=h;b++)if((a||b)&&!(a==1&&b==0)&&!(a==0&&b==1))co.emplace_back(a,b);
 vector<vector<int16_t>> shifts;
 for(int p=61;local.size()<62;p+=6)if(prime(p)&&mpz_fdiv_ui(D.get_mpz_t(),p)){
  Incidence t;t.prepare(p,mpz_fdiv_ui(D.get_mpz_t(),p),pts);auto v=t.shifts(i,j,h,co);
  if(v[0]==p&&all_of(v.begin(),v.end(),[&](int x){return x==p;}))continue;
  shifts.emplace_back(v.begin(),v.end());local.push_back(move(t));
 }
 int nw=local[0].nw;uint64_t genuine=0,unknown=0,hits=0;
 for(size_t k=0;k<co.size();k++){
  vector<const uint64_t*> masks;
  for(size_t z=0;z<local.size();z++){auto& t=local[z];int s=shifts[z][k];if(s!=0&&s!=t.dc&&s<t.p)masks.push_back(&t.masks[s*nw]);}
  if(masks.empty()){cout<<"unresolved "<<i<<' '<<j<<' '<<co[k].first<<' '<<co[k].second<<'\n';unknown++;continue;}
  genuine++;
  for(int g=0;g<nw;g++){
   uint64_t m=masks[0][g];for(size_t z=1;m&&z<masks.size();z++)m&=masks[z][g];
   if(g==i/64)m&=~(uint64_t(1)<<(i%64));if(g==j/64)m&=~(uint64_t(1)<<(j%64));
   while(m){int r=g*64+countr_zero(m);m&=m-1;hits++;cout<<"candidate "<<i<<' '<<j<<' '<<co[k].first<<' '<<co[k].second<<' '<<r<<'\n';}
  }
 }
 cerr<<"rank11 positive rows "<<n<<" complete rank2 basis coefficient box "<<h<<" good primes "<<local.size()<<" genuinely new transverse points "<<genuine<<" unresolved "<<unknown<<" candidate corners "<<genuine*uint64_t(n-2)<<" survivors "<<hits<<'\n';
}

#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using Z=mpz_class;

Z absz(const Z& x){return x<0?-x:x;}
Z gcdz(const Z& a,const Z& b){Z g;mpz_gcd(g.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());return g;}
Z rootz(const Z& n){assert(n>=0);Z r;mpz_sqrt(r.get_mpz_t(),n.get_mpz_t());return r;}
Z lcmz(const Z& a,const Z& b){return a/gcdz(a,b)*b;}
struct Rational{
 Z n,d;
 Rational(const Z& a=0,const Z& b=1):n(a),d(b){
  assert(d!=0);if(d<0){n=-n;d=-d;}Z g=gcdz(n,d);n/=g;d/=g;
 }
 std::string key()const{return n.get_str()+"/"+d.get_str();}
};
Rational common(const Rational& a,const Rational& b){
 Z d=lcmz(a.d,b.d);return Rational(gcdz(a.n*(d/a.d),b.n*(d/b.d)),d);
}
struct Point{Z x,y,z;};
Point opposite(Point a){a.y=-a.y;return a;}
std::string point_key(const Point& a){return a.z==0?"O":a.x.get_str()+"/"+a.y.get_str()+"/"+a.z.get_str();}
Point normalized(Point a){
 if(a.z==0)return {0,1,0};
 if(a.z<0){a.z=-a.z;a.y=-a.y;}
 Z g=gcdz(a.x,a.z*a.z),r=rootz(g);
 assert(r*r==g&&a.y%(r*g)==0);
 return {a.x/g,a.y/(r*g),a.z/r};
}
struct Curve{
 Z p,q,A,B;
 std::vector<Point> torsion;
 Curve(const Z& pp,const Z& qq):p(pp),q(qq),A(-pp-qq),B(pp*qq){
  torsion={{0,1,0},{0,0,1},{p,0,1},{q,0,1}};
  std::set<std::string> known;
  for(auto& t:torsion)known.insert(point_key(t));
  for(size_t j=0;j<torsion.size();j++){
   auto hs=halves(torsion[j]);
   for(auto& h:hs)if(known.insert(point_key(h)).second){
    torsion.push_back(h);assert(torsion.size()<=16);
   }
  }
 }
 void validate(const Point& P)const{
  if(P.z==0)return;
  Z d=P.z*P.z;assert(P.y*P.y==P.x*(P.x-p*d)*(P.x-q*d));
 }
 Point add(const Point& P,const Point& Q)const{
  if(P.z==0)return Q;if(Q.z==0)return P;
  const Z&x=P.x;const Z&y=P.y;const Z&z=P.z;
  const Z&u=Q.x;const Z&v=Q.y;const Z&w=Q.z;
  Z z2=z*z,w2=w*w,U=x*w2,V=u*z2,S=y*w2*w,W=v*z2*z;
  Z h,n,X,Y,den;
  if(U==V){
   if(S==-W)return {0,1,0};
   n=3*x*x+2*A*x*z2+B*z2*z2;h=2*y;den=h*z;
   X=n*n-h*h*(2*x+A*z2);Y=n*(x*h*h-X)-y*h*h*h;
  }else{
   n=W-S;h=V-U;den=h*z*w;
   X=n*n-h*h*(U+V+A*z2*w2);Y=n*(U*h*h-X)-S*h*h*h;
  }
  return normalized({X,Y,den});
 }
 std::pair<Z,Z> add_x(const Point& P,const Point& Q)const{
  if(P.z==0)return {Q.x,Q.z*Q.z};
  if(Q.z==0)return {P.x,P.z*P.z};
  Z z2=P.z*P.z,w2=Q.z*Q.z,U=P.x*w2,V=Q.x*z2,S=P.y*w2*Q.z,W=Q.y*z2*P.z;
  Z h,n,X,den;
  if(U==V){
   if(S==-W)return {0,0};
   n=3*P.x*P.x+2*A*P.x*z2+B*z2*z2;h=2*P.y;den=h*P.z;
   X=n*n-h*h*(2*P.x+A*z2);
  }else{
   n=W-S;h=V-U;den=h*P.z*Q.z;
   X=n*n-h*h*(U+V+A*z2*w2);
  }
  return {X,den*den};
 }
 std::vector<Point> halves(const Point& P)const{
  if(P.z==0)return {{0,1,0},{0,0,1},{p,0,1},{q,0,1}};
  Z d=P.z*P.z;
  std::vector<Z> rad={P.x,P.x-p*d,P.x-q*d},rr;
  for(auto& a:rad){if(a<0)return {};Z r=rootz(a);if(r*r!=a)return {};rr.push_back(r);}
  std::vector<Point> out;std::set<std::string> known;
  for(int mask=0;mask<8;mask++){
   auto r=rr;for(int i=0;i<3;i++)if(mask&(1<<i))r[i]=-r[i];
   if(r[0]*r[1]*r[2]!=-P.y)continue;
   Z s=r[0]*r[1]+r[0]*r[2]+r[1]*r[2];
   Point h=normalized({P.x+s,-P.y-(r[0]+r[1]+r[2])*s,P.z});
   validate(h);assert(point_key(add(h,h))==point_key(P));
   if(known.insert(point_key(h)).second)out.push_back(h);
  }
  return out;
 }
 std::pair<std::string,Point> canonical(const Point& P)const{
  std::string best;Point representative=P;
  for(auto& t:torsion){
   Point a=add(P,t);if(a.z==0)return {"O",a};
   std::string k=a.x.get_str()+"/"+a.z.get_str();
   if(best.empty()||k<best){best=k;representative=a;}
  }
  if(representative.y<0)representative.y=-representative.y;
  return {best,representative};
 }
};
int clique_bound(const std::vector<std::vector<bool>>& edge,int target){
 int best=0;std::vector<int> initial;for(int i=0;i<(int)edge.size();i++)initial.push_back(i);
 auto dfs=[&](auto&&self,std::vector<int> candidates,int depth)->void{
  best=std::max(best,depth);if(best>=target)return;
  while(!candidates.empty()){
   if(depth+(int)candidates.size()<=best)return;
   int v=candidates.back();candidates.pop_back();std::vector<int> next;
   for(int u:candidates)if(edge[v][u])next.push_back(u);
   self(self,next,depth+1);if(best>=target)return;
  }
 };
 dfs(dfs,initial,0);return best;
}
int main(int argc,char**argv){
 assert(argc>=3);
 std::ifstream input(argv[1]);assert(input.good());
 std::string prefix=argv[2];
 std::ofstream receipt(prefix+"-rows.tsv"),pools(prefix+"-pools.tsv"),hits(prefix+"-hits.tsv"),skips(prefix+"-skips.tsv");
 uint64_t curves=0,totalwords=0,totalvisits=0,totaleligible=0,totaledges=0,quotients=0,skipped=0,hitmodels=0,halved=0;
 int maxclique=0;uint64_t id;Z p,q;int count;
 while(input>>id>>p>>q>>count){
  std::vector<Point> supplied(count);
  for(auto& P:supplied)input>>P.x>>P.y>>P.z;
  Curve E(p,q);for(auto&P:supplied)E.validate(P);
  std::vector<Point> generators;std::set<std::string> bases;
  for(int i=0;i<count;i++){
   Point P=supplied[i];
   if(i){
    auto hs=E.halves(P);
    if(hs.empty())hs=E.halves(E.add(P,supplied[0]));
    if(!hs.empty()){P=hs.front();halved++;}
   }
   auto [key,best]=E.canonical(P);
   if(key!="O"&&bases.insert(key).second)generators.push_back(best);
  }
  // Replacing a generator by its sum or difference with another is unimodular.
  // The naive height of its eighth multiple supplies a deterministic descent score.
  auto eighth=[&](Point P){for(int i=0;i<3;i++)P=E.add(P,P);return P;};
  auto score=[](const Point& P)->size_t{
   if(P.z==0)return 0;
   Z a=absz(P.x),b=P.z*P.z;
   return mpz_sizeinbase((a>b?a:b).get_mpz_t(),2);
  };
  std::vector<Point> multiples8;
  for(auto&P:generators)multiples8.push_back(eighth(P));
  for(int pass=0;pass<80;pass++){
   size_t best_drop=0,first=0,second=0;int sign=1;
   Point chosen;
   for(size_t i=0;i<generators.size();i++)for(size_t j=0;j<generators.size();j++)if(i!=j){
    size_t before=score(multiples8[i]);
    for(int s:{1,-1}){
     Point candidate=E.add(multiples8[i],s==1?multiples8[j]:opposite(multiples8[j]));
     size_t after=score(candidate);
     if(before>after&&before-after>best_drop){
      best_drop=before-after;first=i;second=j;sign=s;chosen=candidate;
     }
    }
   }
   if(!best_drop)break;
   Point replacement=E.add(generators[first],sign==1?generators[second]:opposite(generators[second]));
   auto canonical=E.canonical(replacement);
   if(canonical.first=="O"){
    generators.erase(generators.begin()+first);
    multiples8.erase(multiples8.begin()+first);
   }else{
    generators[first]=canonical.second;
    multiples8[first]=eighth(canonical.second);
    assert(score(multiples8[first])==score(chosen));
   }
  }
  Z scale=gcdz(p,q),pp=p/scale,qq=q/scale;
  std::map<std::string,Rational> pool;
  uint64_t words=0,visits=0;
  auto visit=[&](const Point& P){
   words++;
   for(auto&T:E.torsion){
    auto [n,d]=E.add_x(P,T);if(d==0)continue;visits++;
    if(n<=2*q*d)continue;
    Rational r(n,scale*d);
    if(pp*r.n<=qq*(qq-pp)*r.d*r.d)continue;
    pool.emplace(r.key(),r);
   }
  };
  int radius=argc>3?std::stoi(argv[3]):2;
  std::vector<std::vector<Point>> multiples(generators.size());
  for(size_t i=0;i<generators.size();i++){
   multiples[i].push_back({0,1,0});
   for(int j=1;j<=radius;j++)multiples[i].push_back(E.add(multiples[i].back(),generators[i]));
  }
  auto walk=[&](auto&&self,size_t at,int remaining,Point current,bool started)->void{
   if(at==generators.size()){visit(current);return;}
   self(self,at+1,remaining,current,started);
   for(int n=1;n<=remaining;n++){
    self(self,at+1,remaining-n,E.add(current,multiples[at][n]),true);
    if(started)self(self,at+1,remaining-n,E.add(current,opposite(multiples[at][n])),true);
   }
  };
  walk(walk,0,radius,{0,1,0},false);
  // Include the source marked points literally, even when their new word length is three.
  for(auto&P:supplied)visit(P);
  std::vector<Rational> coords;for(auto&[key,r]:pool)coords.push_back(r);
  size_t size=coords.size();std::vector<std::vector<bool>> edge(size,std::vector<bool>(size,false));
  uint64_t edges=0;
  for(size_t i=0;i<size;i++)for(size_t j=0;j<i;j++){
   auto d0=common(coords[i],coords[j]);
   if(d0.n<=qq*d0.d)continue;
   auto d1=common(Rational(coords[i].n-pp*coords[i].d,coords[i].d),Rational(coords[j].n-pp*coords[j].d,coords[j].d));
   if(d1.n<=(qq-pp)*d1.d)continue;
   edge[i][j]=edge[j][i]=true;edges++;
  }
  int clique=clique_bound(edge,6);
  maxclique=std::max(maxclique,clique);
  std::set<std::string> origins;uint64_t localquotients=0,localskips=0,localmodels=0;
  if(clique>=3){
   for(size_t i=0;i<size;i++)for(size_t j=0;j<i;j++)if(edge[i][j]){
    auto d0=common(coords[i],coords[j]);
    auto d1=common(Rational(coords[i].n-pp*coords[i].d,coords[i].d),Rational(coords[j].n-pp*coords[j].d,coords[j].d));
    Z cap0=(d0.n-1)/(qq*d0.d),cap1=(d1.n-1)/((qq-pp)*d1.d);
    bool use0=cap0<cap1;auto dc=use0?d0:d1;Z e=use0?Z(0):pp,cap=use0?cap0:cap1;
    if(cap>1000000){
     skips<<id<<" "<<coords[i].key()<<" "<<coords[j].key()<<" "<<cap<<"\n";localskips++;continue;
    }
    for(unsigned long k=1;k<=cap.get_ui();k++){
     localquotients++;Rational O(dc.n+e*k*dc.d,k*dc.d);
     if(!origins.insert(O.key()).second)continue;
     Z v0=O.n,v1=O.n-pp*O.d,v2=O.n-qq*O.d;
     assert(v2>0);Z common_multiple=lcmz(lcmz(v0,v1),v2);
     std::vector<Z> abc={common_multiple/v0,common_multiple/v1,common_multiple/v2};
     std::vector<std::pair<Z,Z>> marks;
     for(auto&Zx:coords){
      Z n=Zx.n*O.d-O.n*Zx.d,d=Zx.d*common_multiple;
      if(n<=0||n%d!=0)continue;Z x=n/d,Y=(1+abc[0]*x)*(1+abc[1]*x)*(1+abc[2]*x),y=rootz(Y);
      if(y*y==Y)marks.emplace_back(x,y);
     }
     if(marks.size()>=3){
      std::sort(marks.begin(),marks.end());localmodels++;
      hits<<id<<" "<<abc[0]<<" "<<abc[1]<<" "<<abc[2]<<" "<<marks.size();
      for(auto&[x,y]:marks)hits<<" "<<x<<" "<<y;hits<<"\n";hits.flush();
      if(marks.size()>=5)std::cerr<<"POSITIVE "<<id<<" marks="<<marks.size()<<" abc="<<abc[0]<<","<<abc[1]<<","<<abc[2]<<"\n";
     }
    }
   }
  }
  receipt<<id<<" "<<generators.size()<<" "<<E.torsion.size()<<" "<<words<<" "<<visits<<" "<<size<<" "<<edges<<" "<<clique<<" "<<localquotients<<" "<<localskips<<" "<<localmodels<<"\n";
  if(size>=3){
   pools<<id<<" "<<pp<<" "<<qq<<" "<<size;
   for(auto&r:coords)pools<<" "<<r.n<<" "<<r.d;pools<<"\n";
  }
  curves++;totalwords+=words;totalvisits+=visits;totaleligible+=size;totaledges+=edges;quotients+=localquotients;skipped+=localskips;hitmodels+=localmodels;
  if(curves%1000==0){
   receipt.flush();pools.flush();skips.flush();
   std::cerr<<"curves="<<curves<<" words="<<totalwords<<" eligible="<<totaleligible<<" edges="<<totaledges<<" maxclique="<<maxclique<<" models="<<hitmodels<<" skips="<<skipped<<"\n";
  }
 }
 std::cerr<<"DONE curves="<<curves<<" words="<<totalwords<<" visits="<<totalvisits<<" eligible="<<totaleligible<<" edges="<<totaledges<<" maxclique="<<maxclique<<" ratios="<<quotients<<" skipped="<<skipped<<" models="<<hitmodels<<" halvings="<<halved<<"\n";
}
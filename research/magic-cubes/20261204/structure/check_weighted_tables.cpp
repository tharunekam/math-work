#define main original_sieve_main
#include "../algebra/weighted_seed_sieve.cpp"
#undef main
#include <algorithm>
#include <stdexcept>

// Independent Jacobian-coordinate implementation for a=0 Weierstrass curves.
struct J{int X=1,Y=1,Z=0;};
struct Group {
 int p;
 int mul(int a,int b)const{return (a*b)%p;}
 int norm(int a)const{a%=p;return a<0?a+p:a;}
 int sq(int a)const{return mul(a,a);}
 J neg(J s)const{return {s.X,norm(-s.Y),s.Z};}
 J twice(J s)const{
   if(s.Z==0||s.Y==0)return {};
   auto [x,y,z]=s;int A=sq(x),B=sq(y),C=sq(B);
   int D=norm(2*(sq(norm(x+B))-A-C)),E=norm(3*A),F=sq(E);
   int X=norm(F-2*D),Y=norm(mul(E,norm(D-X))-8*C);
   return {X,Y,norm(2*mul(y,z))};
 }
 J add(J a,J b)const{
   if(!a.Z)return b;if(!b.Z)return a;
   int Z1=sq(a.Z),Z2=sq(b.Z),U1=mul(a.X,Z2),U2=mul(b.X,Z1);
   int S1=mul(a.Y,mul(b.Z,Z2)),S2=mul(b.Y,mul(a.Z,Z1));
   int H=norm(U2-U1),R=norm(S2-S1);
   if(!H)return R?J{}:twice(a);
   int H2=sq(H),H3=mul(H,H2),V=mul(U1,H2);
   int X=norm(sq(R)-H3-2*V),Y=norm(mul(R,norm(V-X))-mul(S1,H3));
   return {X,Y,mul(H,mul(a.Z,b.Z))};
 }
 J lift(Pt a)const{return a.x<0?J{}:J{a.x,a.y,1};}
};
int main(int argc,char**argv){
 if(argc!=5)return 2;
 int H=atoi(argv[2]),K=atoi(argv[3]),levels=atoi(argv[4]);std::ifstream in(argv[1]);
 mpq_class D;in>>D;std::array<std::array<mpq_class,2>,7> gs;for(auto& s:gs)in>>s[0]>>s[1];if(!in)return 3;
 uint64_t guards=0,partial=0;int used=0,p=6;
 while(used<levels){p++;if(p%3!=1||!prime(p))continue;
   Level T;if(!build(T,p,H,K,D,gs))continue;used++;Group g{p};int d=reduce(D,p);
   std::vector<J> pts{{}};std::vector<int> ids(p*p,-1),inverse(p),is_cube(p);
   for(int a=0;a<p;a++){is_cube[g.mul(a,g.sq(a))]=1;if(a)inverse[a]=powp(a,p-2,p);}
   for(int x=0;x<p;x++)for(int y=0;y<p;y++)if(g.sq(y)==g.norm(g.mul(g.sq(x),x)+16*g.sq(d))) {
      ids[p*x+y]=pts.size();pts.push_back({x,y,1});
   }
   auto id=[&](J a){if(!a.Z)return 0;int w=inverse[a.Z],w2=g.sq(w);
     int idx=ids[p*g.mul(a.X,w2)+g.mul(a.Y,g.mul(w,w2))];if(idx<0)throw std::runtime_error("off curve");return idx;};
   std::array<J,7> G;
   for(int i=0;i<7;i++)G[i]=g.lift({reduce(gs[i][0],p),reduce(gs[i][1],p)});
   std::vector<bool> accept(pts.size(),true);
   int inv=inverse[g.norm(G[1].Y-G[0].Y)];
   for(size_t i=1;i<pts.size();i++)accept[i]=is_cube[g.mul(g.norm(pts[i].Y-G[0].Y),inv)];
   for(size_t i=0;i<pts.size();i++)for(size_t j=0;j<pts.size();j++){
     if(bool(T.allowed[i*pts.size()+j])!=accept[id(g.add(pts[i],pts[j]))])return 4;guards++;
   }
   std::array<std::vector<J>,4> mult;
   for(int i=0;i<4;i++){mult[i].resize(2*H+1);
     for(int j=1;j<=H;j++){mult[i][H+j]=g.add(mult[i][H+j-1],G[3+i]);mult[i][H-j]=g.neg(mult[i][H+j]);}}
   for(int a=-H;a<=H;a++)for(int b=-H;b<=H;b++){
     if(T.left[(a+H)*(2*H+1)+b+H]!=id(g.add(mult[0][a+H],mult[1][b+H])))return 5;partial++;
     if(abs(b)<=K){if(T.right[(a+H)*(2*K+1)+b+K]!=id(g.add(g.add(G[0],mult[2][a+H]),mult[3][b+H])))return 6;partial++;}
   }
 }
 std::cout<<"levels "<<used<<" final_prime "<<p<<" H "<<H<<" H4 "<<K<<" full_allowed_table_cells "<<guards<<" coefficient_partial_sums "<<partial<<" mismatches 0\n";
}

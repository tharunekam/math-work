\\ The following indexing lists come from the complete graph on six labeled roots (1..6).
match43=[[[1, 2], [3, 4], [5, 6]], [[1, 2], [3, 5], [4, 6]], [[1, 2], [3, 6], [4, 5]], [[1, 3], [2, 4], [5, 6]], [[1, 3], [2, 5], [4, 6]], [[1, 3], [2, 6], [4, 5]], [[1, 4], [2, 3], [5, 6]], [[1, 4], [2, 5], [3, 6]], [[1, 4], [2, 6], [3, 5]], [[1, 5], [2, 3], [4, 6]], [[1, 5], [2, 4], [3, 6]], [[1, 5], [2, 6], [3, 4]], [[1, 6], [2, 3], [4, 5]], [[1, 6], [2, 4], [3, 5]], [[1, 6], [2, 5], [3, 4]]];
pent43=[[1, 5, 9, 11, 13], [1, 6, 8, 10, 14], [2, 4, 8, 12, 13], [2, 6, 7, 11, 15], [3, 4, 9, 10, 15], [3, 5, 7, 12, 14]];
ovals43(rr)={my(mm=vector(15,j,sum(i=1,3,rr[match43[j][i][1]]*rr[match43[j][i][2]])),pt=vector(6,j,sum(i=1,5,mm[pent43[j][i]]^3)));return([mm,pt]);}
root6r=polroots(rsix);resvals=ovals43(root6r);
matchraw=round(real(prod(i=1,15,x-resvals[1][i])));outerraw=round(real(prod(i=1,6,x-resvals[2][i])));
if(!polisirreducible(matchraw)||!polisirreducible(outerraw),error("degenerate resolvent"));
boundr=1+vecmax(abs(Vec(rsix)[2..7]));boundm=3*boundr^2;boundo=5*boundm^3;
limitCRT=2*max((1+boundm)^15,(1+boundo)^6);prodCRT=1;
{
forprime(pp=101,1000,if(poldisc(rsix)%pp,
 my(fac=factormod(rsix,pp),e=lcm(vector(matsize(fac)[1],i,poldegree(fac[i,1]))),ff=ffgen(ffinit(pp,e),'v),rr=polrootsmod(rsix,ff));
 if(#rr!=6,error("missing finite-field root"));my(v=ovals43(rr));
 if(prod(i=1,15,x-v[1][i])!=Mod(1,pp)*matchraw||prod(i=1,6,x-v[2][i])!=Mod(1,pp)*outerraw,error("bad CRT check"));
 prodCRT*=pp;if(prodCRT>limitCRT,break)));
}
if(prodCRT<=limitCRT,error("insufficient CRT bound"));
outer6=polredbest(outerraw);m15=polredbest(matchraw);
if(poldegree(outer6)!=6 || poldegree(m15)!=15,error("reduced degrees"));
outer36=polcompositum(rsix,outer6);
if(#outer36!=1||poldegree(outer36[1])!=36,error("incorrect degree36 compositum"));
raw36=outer36[1];
print("outer six ",outer6);print("matching fifteen ",m15);print("degree36 raw ",raw36);
print("resolvent CRT bound ",limitCRT," modulus ",prodCRT);

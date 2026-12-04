{for(d=1,7,if(!setsearch([1,2,7],d),next);my(E=ellinit([0,0,0,0,-432*d^2]),rk=ellrank(E),tor=elltors(E));print("class ",d," rank interval ",rk[1..2]," torsion ",tor));}
E=ellinit([0,0,0,0,-432*7^2]);G=[84,756];M=ellminimalmodel(E,&v);
print("class 7 minimal ",M[1..5]," G ",ellchangepoint(G,v));
pair(T)=[(T[2]-252)/(6*T[1]),(T[2]+252)/(6*T[1])];
{S=List();for(n=-12,12,if(!n,next);my(T=ellmul(E,G,n),r=pair(T));if(r[1]^3+7!=r[2]^3,error("wrong direct pair"));listput(S,[n,r]));nrow=0;strips=0;tr=0;
my(map=Map());foreach(Vec(S),P,foreach(Vec(S),Q,my(p=P[2],q=Q[2],scl=p[1]/q[1],r=[p[1],p[2],scl*q[2]]);if(#Set(r)!=3||vecmin(r)*vecmax(r)<=0||P[1]==-Q[1],next);
my(key=[scl,sign(r[1])]);if(!mapisdefined(map,key),mapput(map,key,List()));my(l=mapget(map,key));listput(l,[P[1],Q[1],r]);mapput(map,key,l);nrow++));foreach(Vec(map),k,my(v=Vec(mapget(map,k)));for(i=1,#v,for(j=i+1,#v,if(#Set(concat(v[i][3],v[j][3]))==6,strips++;print("strip ",v[i][1..2]," ",v[j][1..2]," scale ",k)))));print("class 7 non-opposite admissible signed rows ",nrow," distinct (scale,sign) ",#map," nondegenerate 2-row matches ",strips);}
quit;

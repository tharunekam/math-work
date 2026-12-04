{
 my(cnt=0,dd=poldisc(poly2)*poldisc(pairpoly));
 forprime(q=1009,200000,if(dd%q,my(ro=polrootsmod(poly2,q));if(#ro==6,my(pr=polrootsmod(pairpoly,q));if(#pr!=15,error("incompatible splitting"));print("SPLIT ",[q,lift(ro),lift(pr)]);cnt++;if(cnt==12,break))));
}

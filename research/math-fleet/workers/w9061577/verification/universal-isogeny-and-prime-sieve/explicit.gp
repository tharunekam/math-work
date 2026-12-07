default(parisizemax,1100000000);
default(parisize,64000000);
n=210768;e=ellinit([0,0,0,-324*n^2,2916*n^4+432*n^2]);p=[4,54*n^2-8];q=[1,1+54*n^2];
print("model=",e[1..5]," seed_on_curve=",ellisoncurve(e,p)," second_on_curve=",ellisoncurve(e,q)," negative_double=",ellneg(e,ellmul(e,p,2))==q);
em=ellminimalmodel(e,&tr);pm=ellchangepoint(p,tr);print("minimal=",em[1..5]," seed=",pm," tls=",tr," disc=",em.disc," torsion=",elltors(em)," local_2=",elllocalred(em,2)," conductor=",ellglobalred(em)[1]);
print("rank=",ellrank(em,0,[pm]));print("saturation=",ellsaturation(em,[pm],5));
quit

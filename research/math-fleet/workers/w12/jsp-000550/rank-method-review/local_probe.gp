\\ Load the unchanged upstream ell.gp before this input.
Kprobe=nfinit(y^2-2); pp=idealprimedec(Kprobe,31)[1];
fp=3*(x-1)^2*(x^2+1)+31;
DEBUGLEVEL_ell=0; LIMBIGPRIME=30; MAXPROB=0;
rp=nfqp_solublebig(Kprobe,fp,pp); rd=nfqp_soluble(Kprobe,fp,initp(Kprobe,pp));
print("zero-trial large-prime result ",rp);
print("deterministic result ",rd);
if(rp!=0 || rd!=1,error("unexpected control outcome"));
{
MAXPROB=1;
for(i=1,100,setrand(i);if(!nfqp_solublebig(Kprobe,fp,pp),print("one-trial false negative seed ",i);break));
}
fq=(x-5)^2*(3*x^2+2*x+13)+31;
MAXPROB=20;setrand(174);
r20=nfqp_solublebig(Kprobe,fq,pp);r20d=nfqp_soluble(Kprobe,fq,initp(Kprobe,pp));
print("twenty-trial seed 174 large-prime result ",r20);
print("twenty-trial control deterministic result ",r20d);
print("f(1) mod 31 ",subst(fq,x,1)%31);
if(r20!=0 || r20d!=1 || subst(fq,x,1)%31!=9,error("unexpected default trial outcome"));

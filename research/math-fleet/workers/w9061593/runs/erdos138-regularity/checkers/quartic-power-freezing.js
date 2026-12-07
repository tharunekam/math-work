"use strict";
function run() {
 const abs=x=>x<0n?-x:x, mod=(x,p)=>(x%p+p)%p,cent=(x,p)=>{const a=mod(x,p);return a*2n>p?a-p:a;};
 let differences=0,parameterChecks=0,hits=0,nontrivial=0;
 for(const P of [101n,257n,65537n])for(let h=1n;h<=7n;h++)for(let d=1n;d<=3n;d++)for(let e=1n;e<=4n;e++)for(let g=1n;g<=3n;g++)for(let n=0n;n<19n;n++){
   const F=x=>h*x**4n,df=x=>F(x+d)-F(x),de=x=>df(x+e)-df(x);
   const real=de(n+g)-de(n),linear=24n*h*d*e*g*n+12n*h*d*e*g*(d+e+g);
   if(real!==linear||mod(real-linear,P))throw Error('third difference coefficient');differences++;}
 for(let q=2n;q<34n;q++){const H=q*q,A=4n*H,B=4n*A*A,C=4n*B*B,D=8n*A*A,E=8n*B*B,F=8n*C*C,V=24n*H*D*E*F,R=16n*C*C*V**3n*q;
   if(V>(1n<<58n)*q**30n||R>q**313n||8n*V>R||D>V||E>V||F>V)throw Error('quartic finite horizon');parameterChecks++;
   for(const p of [101n,257n,65537n])for(const a of [7n,13n,29n,41n,75n]){
    let n=1n;while(n<=p&&q*abs(cent(a*n**4n,p))>p)n++;
    if(n>p||n>q**313n)throw Error('rational quartic recurrence');hits++;if(n>1n&&cent(a*n**4n,p))nontrivial++;}}
 return {thirdDifferenceIdentities:differences,exactDenominatorBudgets:parameterChecks,primeRationalFourthPowerRecurrences:hits,positiveNontrivialWitnesses:nontrivial};
}
if(typeof module!=="undefined")console.log(JSON.stringify(run(),null,2));

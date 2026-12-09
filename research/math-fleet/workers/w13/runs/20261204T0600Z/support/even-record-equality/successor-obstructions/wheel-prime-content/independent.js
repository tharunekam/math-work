function factor(n){const out=[];for(let p=2n;p*p<=n;p++){let e=0;while(n%p===0n){n/=p;e++;}if(e)out.push(e);}if(n>1n)out.push(1);return out;}
function tau(n){return factor(n).reduce((a,e)=>a*BigInt(e+1),1n);}
const qs=[3n,5n,7n,11n,13n,17n];let cases=0,local=0;
for(const q of qs){const p2=[5n,7n,11n,13n,17n,19n,23n,29n].find(p=>p!==q);
for(let a=1n;a<=10n;a++)for(let b=1n;b<=3n;b++){const s=2n**a*p2**b,t=tau(s*s),n=q*s*s+2n*t-2n;
if((n%q===0n)!==((t-1n)%q===0n))throw Error("congruence mismatch");
if((2n*a+1n)%q===0n){if(t%q!==0n||n%q===0n)throw Error("local factor failure");local++;}cases++;}}
text(JSON.stringify({cases,q_values:qs.map(Number),local_factor_exclusions:local,all_divisibility_equivalences_pass:true}));

const N=p=>452n*(504n*p*p+1n)**2n+52n;
const F=p=>[p,504n*p*p+1n,252n*p*p+1n,336n*p*p+1n,1008n*p*p+1n,12n*p-1n,12n*p+1n,1008n*p*p+11n,N(p)-1n,N(p)-3n,1008n*p*p-1n,1008n*p*p+5n,504n*p*p-1n,168n*p*p+1n,p-1n,p+1n,252n*p*p+253n];
const check=x=>{if(!x)throw Error('check failed')};
const shift=Number(N(1n)),budget=shift+2,presence=[],equality_profiles=[];
for(let c=0;c<2;c++)for(let d=0;d<2;d++){
  const m=80*(c+2)*(d+2);let k=0;while(m*2**(k+1)<=budget)k++;
  presence.push([c,d,m,k,2+c+d+k]);
}
for(let a=3;a<=5;a++)for(let b=1;b<=2;b++)for(let c=1;c<=2;c++)for(let d=1;d<=2;d++)if(2*(a+7)*(b+3)*(c+2)*(d+2)*2**17<=budget)equality_profiles.push([a,b,c,d]);
check(2*13*4*3*3*2**17>budget&&2*10*6*3*3*2**17>budget&&2*10*4*4*3*2**17>budget);
check(4*720*2**17>3*budget);
const fixed_primes=[];for(let q=budget+1;fixed_primes.length<15;q++){let ok=true;for(let d=2;d*d<=q;d++){if(q%d===0){ok=false;break}}if(ok)fixed_primes.push(q)}
const base=[[3,9,4,[[9,1],[14,1]]],[5,25,7,[[3,1],[6,1],[12,1]]],[7,49,8,[[14,1]]],[11,121,14,[[3,1]]],[13,169,3,[[1,1]]],[17,289,4,[[11,1]]],[19,19,2,[]],[23,23,3,[]],[29,29,4,[]],[31,31,4,[]],[113,12769,114,[[14,1]]]];
function checkResidue(q,m,r,w){const a=F(BigInt(r));for(let i=0;i<a.length;i++){const v=w.find(x=>x[0]===i)?.[1]??0,qe=BigInt(q)**BigInt(v);check(a[i]%qe===0n&&a[i]%(qe*BigInt(q))!==0n);check(BigInt(m)%(qe*BigInt(q))===0n)}}
for(const [q,m,r,w] of base){checkResidue(q,m,r,w);if([3,5,7,11,13].includes(q))check(N(BigInt(r))%BigInt(q===3?9:q)===0n);if(q===17)check(N(BigInt(r))%17n===15n)}
for(const q of fixed_primes)checkResidue(q,BigInt(q)**2n,q+1,[[14,1]]);
for(const a of [3,4,5]){const r=1+2**(a-1);checkResidue(2,2**a,r,[[14,a-1],[15,1]]);check(N(BigInt(r))%8n===0n)}
for(let e=1;e<6;e++)check(101n**BigInt(e)%7n!==1n);check(101n**6n%7n===1n);
for(let p=1;p<11;p++)for(let x=0;x<11;x++)check((p*p+x*x)%11!==0);
const local_residues=base.map(x=>x.slice(0,3)),degrees=33,equality_counts=[3,4,5].map(a=>2*(a+7)*4*3*3*2**17);
console.log(JSON.stringify({shift,budget,presence,equality_profiles,fixed_primes,local_residues,degrees,equality_counts}));

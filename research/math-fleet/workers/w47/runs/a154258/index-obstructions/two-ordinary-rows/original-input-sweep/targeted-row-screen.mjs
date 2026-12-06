function designOrdinarySieve(L,T,extras) {
 const F=[0n,1n];while(F.length<=T)F.push(F.at(-2)+F.at(-1));
 let A=3109993802059079597369987n,M=5246726770511988169187010n;
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function inv(a,q){let r=1n;while(a*r%q!==1n)r++;return r}
 const primes=[];for(let q=3;q<=4000;q+=2)if(!primes.some(p=>p*p<=q&&q%p===0))primes.push(q);
 const rows=[];for(let s=2;s<=L;s++)if(s%3!==0)for(let t=2;t<=T;t++)if(t%3!==0){const h=F[s]+F[t]**2n;if(gcd(((A-h)%M+M)%M,M)===1n)rows.push([s,t,h])}
 let live=rows;const stages=[{A:String(A),M:String(M),left:live.length}];
 for(let step=0;step<extras;step++){let best=null;
  for(const q of primes)if(M%BigInt(q)!==0n){const cnt=new Uint32Array(q);for(const [s,t,h]of live)cnt[Number(h%BigInt(q))]++;let r=0;for(let i=1;i<q;i++)if(cnt[i]>cnt[r])r=i;
   const score=(cnt[r]-live.length/q)/Math.log(q);if(!best||score>best.score)best={q,r,score,count:cnt[r]};
  }const q=BigInt(best.q);A+=M*(((BigInt(best.r)-A%q+q)%q)*inv(M%q,q)%q);M*=q;live=live.filter(([s,t,h])=>Number(h%q)!==best.r);
  stages.push({...best,A:String(A),M:String(M),left:live.length});
 }
 return {L,T,stages};
}
function seekRows(design,start,count,maxS=100) {
 const A=BigInt(design.A),M=BigInt(design.M),end=A+M*BigInt(start+count),F=[0n,1n];while(F.at(-1)<=end)F.push(F.at(-1)+F.at(-2));
 let T=2;while(F[T+1]**2n<=end)T++;
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 function pow(a,d,n){let v=1n;while(d>0n){if(d&1n)v=v*a%n;a=a*a%n;d>>=1n}return v}
 const trial=[3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n,61n,67n,71n,73n,79n,83n,89n,97n,101n,103n,107n,109n,113n,127n,131n,137n,139n,149n,151n,157n,163n,167n,173n,179n,181n,191n,193n,197n,199n].filter(q=>M%q!==0n);
 const wheel=trial.reduce((a,b)=>a*b,1n);
 function pr(n){if(n<3n)return false;if(gcd(n,wheel)!==1n)return trial.includes(n);let d=n-1n,s=0;while(!(d&1n)){d>>=1n;s++}
  let a=pow(2n,d,n);if(a===1n||a===n-1n)return true;for(let i=1;i<s;i++){a=a*a%n;if(a===n-1n)return true}return false}
 const rows=[];for(let s=2;s<=maxS;s++)if(s%3!==0){const list=[];for(let t=2;t<=T;t++)if(t%3!==0){const h=F[s]+F[t]**2n;const g=gcd((A-h)%M<0n?(M+(A-h)%M)%M:(A-h)%M,M);list.push([t,h,g])}rows.push([s,list.filter(([t,h,g])=>g===1n||end-h>=g&&A+M*BigInt(start)-h<=g)]);}
 let record=0,rec=[],above=[],hist={};
 for(let k=start;k<start+count;k++){const n=A+M*BigInt(k);let result=null;
  outer:for(const [s,v]of rows)for(const [t,h,g]of v){const p=n-h;if(p>2n&&(g===1n?pr(p):p===g&&pr(p))){result={k,s,t,n:String(n),p:String(p)};break outer}}
  if(!result)result={k,s:maxS+1,n:String(n),p:null};
  hist[result.s]=(hist[result.s]??0)+1;if(result.s>record){record=result.s;rec.push(result)}if(result.s>=40)above.push(result);
 }return {A:String(A),M:String(M),T,start,count,maxS,rec,above:above.sort((a,b)=>b.s-a.s).slice(0,16),hist}
}
const [L,T,factors,start,rows]=process.argv.slice(2).map(Number);
const d=designOrdinarySieve(L,T,factors);
console.log(JSON.stringify(seekRows(d.stages.at(-1),start,rows,100)));

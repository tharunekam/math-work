function quotientAudit(){
 let seed=1640349;
 const out={cases:0,scalarRankChecks:0,lowClusterChecks:0,nonemptyClusters:0,multipleClusters:0,nontrivialQuotients:0,nontrivialClusterQuotients:0,profileMultisets:0,shiftBounds:0,exceptionMassBounds:0};
 function rng(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n}
 function check(b,s){if(!b)throw Error(s)}
 function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
 function pair(x,y){return parity((((x&0x5555)<<1)^((x&0xaaaa)>>1))&y)}
 function rank(vs){let B=[],r=0;for(let x of vs){while(x){const i=31-Math.clz32(x);if(B[i])x^=B[i];else{B[i]=x;r++;break}}}return r}
 function span(B){let a=[0];for(const b of B)a=a.concat(a.map(x=>x^b));return a}
 function basis(S){let B=[];for(const s of S)if(rank(B.concat([s]))>B.length)B.push(s);return B}
 function gf4mul(a,b){let c=0;for(let i=0;i<2;i++){if(b&1)c^=a;b>>=1;a<<=1;if(a&4)a^=7}return c}
 function fieldF(x,y,m){let f=0;for(let i=0;i<m;i+=4)f^=gf4mul((x>>i)&3,(y>>(i+2))&3)^gf4mul((x>>(i+2))&3,(y>>i)&3);return f}
 function run(m,h,R,label){
  const E=Array.from({length:1<<h},(_,i)=>i),N=1<<h;
  const F=Array.from({length:m},()=>Array(m).fill(0));
  for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)F[i][j]=F[j][i]=label(i,j);
  const M=E.map(l=>F.map(row=>row.reduce((z,f,i)=>z^(pair(l,f)<<i),0)));
  const low=E.filter(l=>rank(M[l])<R),L=basis(low),LS=new Set(span(L));
  out.scalarRankChecks+=E.length;
  const LP=E.filter(l=>L.every(x=>pair(x,l)===0)),rad=basis(LP.filter(l=>LS.has(l))),T=rad.slice();
  for(let l of LP)if(rank(T.concat([l]))>T.length)T.push(l);
  const K=T.slice(rad.length),k=K.length;
  const pi=a=>K.reduce((z,l,i)=>z^(pair(a,l)<<i),0);
  check(k===h-L.length-rad.length,"quotient dimension");
  check(L.every(l=>pi(l)===0),"annihilate low span");
  for(let l of span(K))if(l){check(!LS.has(l)&&rank(M[l])>=R,"high quotient scalar");out.scalarRankChecks++}
  if(k>0)out.nontrivialQuotients++;
  for(let t=0;t<12;t++){
   const correction=M[rng(N)].slice();
   if(t%3===1){let i=rng(m),j=rng(m);if(i!==j){correction[i]^=1<<j;correction[j]^=1<<i}}
   if(t%3===2){for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)if(rng(2)){correction[i]^=1<<j;correction[j]^=1<<i}}
   const B=E.filter(l=>2*rank(M[l].map((x,i)=>x^correction[i]))<R);
   if(B.length)out.nonemptyClusters++;if(B.length>1){out.multipleClusters++;if(k>0)out.nontrivialClusterQuotients++}
   for(const l of B){check(LS.has(l^B[0])&&pi(l)===pi(B[0]),"low rank cluster projected constant");out.lowClusterChecks++}
   let counts=Array(N).fill(0);
   for(let i=0,n=1+rng(100);i<n;i++)counts[rng(N)]++;
   const profile=Array(1<<k).fill(0);for(const l of E)profile[pi(l)]+=counts[l];
   const coll=profile.reduce((z,x)=>z+x*x,0);
   const convol=profile.map((_,a)=>profile.reduce((z,x,i)=>z+x*profile[i^a],0));
   for(const v of convol){check(v<=coll,"shift correlation bound");out.shiftBounds++}
   if(B.length){
    let mass=0;for(const l of B)for(const a of E)mass+=counts[a]*counts[a^l];
    check(mass<=convol[pi(B[0])]&&mass<=coll,"exceptional full cluster mass");out.exceptionMassBounds++;
   }
   out.profileMultisets++;
  }
  out.cases++;
 }
 for(let m=4;m<=9;m++)for(let h of [2,4,6])for(let t=0;t<12;t++)run(m,h,1+rng(m),()=>rng(1<<h));
 for(let t=0;t<40;t++)run(8,4,6,(i,j)=>(fieldF(1<<i,1<<j,8)<<2)^((i===0&&j===1)?1+rng(3):0));
 return out;
}
console.log(JSON.stringify(quotientAudit()));

// Independent integer-coordinate verifier for the order-27 cap obstruction.
const V=Array.from({length:27},(_,i)=>i);
const digs=i=>[i%3,Math.floor(i/3)%3,Math.floor(i/9)];
const enc=(a,b,c)=>((a%3+3)%3)+3*((b%3+3)%3)+9*((c%3+3)%3);
function plus(i,j){const a=digs(i),b=digs(j);return enc(a[0]+b[0],a[1]+b[1],a[2]+b[2]);}
function minus(i){return enc(...digs(i).map(x=>-x));}
const rep=i=>Math.min(i,minus(i));
function sigma(i){let [a,b,c]=digs(i);return enc(a+b+c,b-c,c);}
function square(i,c){const [a,b,d]=digs(i);return enc(a*a+2*b*d*c,2*a*b+2*b*d+d*d*c,b*b+2*a*d+d*d);}
const assert=(p,msg)=>{if(!p)throw Error(msg);};
const P=V.filter(i=>i!==0&&rep(i)===i);
const Q=[];
for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)for(let k=j+1;k<P.length;k++)for(let l=k+1;l<P.length;l++){
 const q=[P[i],P[j],P[k],P[l]];
 if(!q.includes(1)||q.some(x=>!q.includes(rep(sigma(x)))))continue;
 if(q.some((x,i)=>q.slice(i+1).some(y=>q.includes(rep(plus(x,y)))||q.includes(rep(plus(x,minus(y)))))))continue;
 Q.push(q);
}
assert(Q.length===3,'quadrangles');
const O=[],seen=new Set();
for(const v of V)if(!seen.has(v)){const o=[...new Set([v,sigma(v),sigma(sigma(v))])];O.push(o);for(const x of o)seen.add(x);}
assert(O.length===11,'orbits');
for(const c of [1,2]){
 const inBad=new Set(V.filter(i=>i>0&&i<9).map(i=>minus(square(i,c))));
 const outBad=new Set(V.filter(i=>i>=9).map(i=>minus(square(i,c))));
 assert(inBad.size===4&&outBad.size===9&&[...inBad].every(i=>!outBad.has(i)),'square sets');
 for(const q of Q){
  const hist=Array(28).fill(0),sets=[];
  for(let mask=0;mask<2**O.length;mask++){
   const A=O.flatMap((o,j)=>(mask>>j)&1?o:[]);
   if(A.some((x,i)=>A.slice(i+1).some(y=>q.includes(rep(plus(x,minus(y)))))))continue;
   let bad=false;
   for(const x of A)for(const y of A)for(const z of A){
    const s=plus(plus(x,y),z);
    if(inBad.has(s)||(x!==y&&x!==z&&y!==z&&s===0))bad=true;
   }
   if(bad)continue;
   hist[A.length]++;if(A.length===4)sets.push(A);
  }
  const best=hist.findLastIndex(n=>n>0);
  let passes=0,tests=0;
  for(const A of sets)for(const B of sets)for(const C of sets){
   tests++;let ok=true;
   for(const x of A)for(const y of B)for(const z of C)if(outBad.has(plus(plus(x,y),z)))ok=false;
   if(ok)passes++;
  }
  console.log(JSON.stringify({c,q,hist:hist.slice(0,best+1),best,tests,passes}));
  assert(best===4&&passes===0,'no cap');
 }
}

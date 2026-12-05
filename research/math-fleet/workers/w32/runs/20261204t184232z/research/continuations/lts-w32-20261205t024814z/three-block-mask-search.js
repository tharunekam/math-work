function experiment(){
 const cases=[
  {side:14,blocks:[[5,13],[29,37],[101,109]],d:29},
  {side:20,blocks:[[5,13],[29,37],[101,109]],d:65},
  {side:24,blocks:[[5,13],[41,53],[193,197]],d:65},
  {side:28,blocks:[[5,13],[41,53],[193,197]],d:145},
  {side:26,blocks:[[5,13],[29,37],[101,109]],d:145},
  {side:24,blocks:[[5,13],[29,37],[101,109]],d:13},
  {side:26,blocks:[[5,13],[41,53],[193,197]],d:41}
 ];
 const norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
 function search({side,blocks,d}){
  const primes=blocks.flat(),Q=primes.reduce((a,b)=>a*b,1),N=side*side,X=2*(side-1)**2;
  const pts=Array.from({length:N},(_,i)=>[Math.floor(i/side),i%side]);
  const weights=Array.from({length:X+1},(_,s)=>s?primes.reduce((a,p)=>s%p===0?a*p:a,1):0);
  const valid=new Set(weights.map((w,i)=>w>=d?i:-1).filter(i=>i>0));
  const rows=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>valid.has(norm(pts[i],pts[j]))?1:0));
  const adj=rows.map(r=>r.reduce((a,b,i)=>b?a|(1n<<BigInt(i)):a,0n));
  const bits=Array.from({length:N},(_,i)=>1n<<BigInt(i));
  const full=(1n<<BigInt(N))-1n, center=Math.floor(side/2)*side+Math.floor(side/2);
  let seed=20261205;function rnd(){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed/2**32;}
  function ids(mask){let a=[];for(let i=0;i<N;i++)if(mask&bits[i])a.push(i);return a;}
  function count(mask){let n=0;while(mask){mask&=mask-1n;n++}return n;}
  let best=null,bestAny=null,tested=0,necessary=0;
  function inspect(A,B){
   const n=A.length;if(n<2||n!==B.length)return;
   const a=A.map(i=>pts[i]),b=B.map(i=>pts[i]);
   const S=[...new Set(a.flatMap(x=>b.map(y=>norm(x,y))))].sort((x,y)=>x-y);
   if(!S.every(s=>s>0&&weights[s]>=d)||new Set([...A,...B]).size!==2*n)throw Error("invalid");
   const blockWitness=blocks.map(block=>S.find(s=>weights[s]/block.reduce((a,p)=>s%p===0?a*p:a,1)<d)??null);
   const common=primes.filter(p=>S.every(s=>s%p===0));tested++;
   const h=S.reduce(gcd), M=S.at(-1);
   const rep=new Set();for(let x=0;x*x<=M;x++)for(let y=0;x*x+y*y<=M;y++)if(x||y)rep.add(x*x+y*y);
   const envelope=[...rep].filter(s=>weights[s]>=d).length;
   const rec={n,count:S.length,A:a,B:b,S,blockWitness,commonTaggedPrimes:common,gcd:h,maxSquared:M,scalarEnvelope:envelope,normalized:S.length*Math.sqrt(Math.log(n))/n};
   function better(r,t){return !t||r.n>t.n||(r.n===t.n&&r.count<t.count)}
   if(better(rec,bestAny))bestAny=rec;
   if(blockWitness.every(w=>w!==null)&&common.length===0){necessary++;if(better(rec,best))best=rec;}
  }
  function selectB(A,pool,n){
   const B=[],avail=ids(pool),used=new Set();
   // Greedy actual full palette minimization, not a congruence-envelope score.
   for(let j=0;j<n;j++){
    let winner=-1,score=Infinity,newVals;
    for(const b of avail){if(B.includes(b))continue;const vals=new Set(A.map(a=>norm(pts[a],pts[b])).filter(v=>!used.has(v)));if(vals.size<score){winner=b;score=vals.size;newVals=vals}}
    if(winner<0)throw Error("empty pool");
    B.push(winner);for(const v of newVals)used.add(v);
   }return B;
  }
  for(let trial=0;trial<180;trial++){
   let a0=trial<90?center:Math.floor(rnd()*N), A=[a0],pool=adj[a0],remaining=full^bits[a0];
   while(A.length<40){
    const cur=A.length;
    if(cur>=2&&count(pool)>=cur){inspect(A,selectB(A,pool,cur));if(cur<=6)inspect(A,ids(pool).slice(-cur));}
    let choices=[]; // random subset to diversify paths
    for(let k=0;k<Math.min(N,120);k++){const i=Math.floor(rnd()*N);if(!(remaining&bits[i]))continue;const narrow=pool&adj[i], c=count(narrow);if(c>=cur+1)choices.push([i,c,narrow]);}
    choices.sort((a,b)=>b[1]-a[1]);if(!choices.length)break;
    const [i,_,narrow]=choices[Math.floor(rnd()*Math.min(3,choices.length))];A.push(i);remaining^=bits[i];pool=narrow;
   }
  }
  return {side,blocks,d,crtPeriod:Q,fullSquareBound:X,tested,necessary,best,bestAny};
 }
 return cases.map(search);
}
console.log(JSON.stringify(experiment(),null,2));

function hallExperiment(){
 const pools=[[103,109,127,139,151],[1009,2017,4003,8011,16033],[103,307,1009,3001,10009],[1009,1201,1609,2017,2503,3001,4003],[103,211,307,601,1009,2017,4003]];
 const isPrime=n=>{for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>1},pop=m=>m.toString(2).replace(/0/g,"").length, norm=([x,y])=>x*x-x*y+y*y,sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 function alpha(p){let s=2*Math.ceil(Math.sqrt(p));for(let x=0;x<=s;x++)for(let y=-s;y<=s;y++)if(x*x-x*y+y*y===p)return [BigInt(x),BigInt(y)];throw p}
 let results=[];
 for(const ps of pools){
  if(ps.some(p=>p%3!==1||!isPrime(p))){results.push({ps,skipped:"not all split primes"});continue}
  let b=ps.length,h=(b+1)/2,P=ps.map(BigInt),all=(1<<b)-1,alphas=ps.map(alpha),roots=ps.map((p,i)=>{let q=BigInt(p);for(let r=0n;r<q;r++)if((r*r+r+1n)%q===0n&&(alphas[i][0]+r*alphas[i][1])%q===0n)return r;throw p}),prod=m=>P.reduce((s,p,i)=>m>>i&1?s*p:s,1n),tag=([x,y])=>P.reduce((s,p,i)=>(x+roots[i]*y)%p===0n?s|1<<i:s,0),T=Array.from({length:all+1},(_,i)=>i).filter(m=>pop(m)===h);
  const smallest=(k)=>P.slice().sort((a,b)=>a<b?-1:1).slice(0,k).reduce((a,b)=>a*b,1n);
  let cells=new Map();
  for(const t of T){let g=[1n,0n];for(let i=0;i<b;i++)if(t>>i&1)g=mul(g,alphas[i]);let C=[];for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){let xy=mul(g,[BigInt(x),BigInt(y)]);if(tag(xy)===t)C.push(xy)}C.sort((a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:a.join(",").localeCompare(b.join(",")));cells.set(t,C)}
  for(const quota of [1,2,4]){
   let A=new Map(),B=new Map();for(const t of T){const C=cells.get(t);A.set(t,C.slice(0,quota*2).filter((_,i)=>i%2===0));B.set(t,C.slice(0,quota*2).filter((_,i)=>i%2===1))}
   const allA=[...A.entries()].flatMap(([t,L])=>L.map(xy=>({t,xy}))),allB=[...B.entries()].flatMap(([t,L])=>L.map(xy=>({t,xy})));
   let X=0n,R=0n,g=0n,labels=new Set(),cov=Array(b+1).fill(0),bestPin=0;
   for(const a of [...allA,...allB]){let r=norm(a.xy);if(r>R)R=r}
   for(const a of allA){let Z=new Set();for(const z of allB){let l=norm(sub(a.xy,z.xy));if(l<=0n||l%prod(a.t&z.t)!==0n)throw "pair";labels.add(l);Z.add(l);if(l>X)X=l;g=gcd(g,l);cov[P.filter(p=>l%p===0n).length]++}bestPin=Math.max(bestPin,Z.size)}
   for(const a of allB)bestPin=Math.max(bestPin,new Set(allA.map(z=>norm(sub(a.xy,z.xy)))).size);
   const dia=L=>L.reduce((r,a)=>L.reduce((s,z)=>{let v=norm(sub(a,z));return v>s?v:s},r),0n);
   let maxD=0;for(let k=1;k<=b;k++)if(smallest(k)<=X)maxD=k;
   const choose=(n,k)=>{if(n<k)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-i+1)/i;return r};
   const q=choose(maxD,h-1);
   let side=[];
   for(const [C,O] of [[A,B],[B,A]]){
    let assignment=new Map(),allowed=new Map();for(const t of T){let delta=dia(C.get(t));allowed.set(t,Array.from({length:b},(_,i)=>i).filter(i=>(t>>i&1)&&delta<prod(t)*P[i]).map(i=>t^(1<<i)))}
    function augment(t,seen){for(const d of allowed.get(t)){if(seen.has(d))continue;seen.add(d);if(!assignment.has(d)||augment(assignment.get(d),seen)){assignment.set(d,t);return true}}return false}
    for(const t of T)augment(t,new Set());
    const hit=new Map();let total=0;for(const [d,t] of assignment){const s=T.find(s=>(s&t)===d);if(s===undefined)throw "pin";const a=O.get(s)[0],Z=new Set(C.get(t).map(z=>norm(sub(a,z))));if(Z.size!==C.get(t).length)throw "not injective";for(const l of Z){if(l%prod(d)!==0n)throw "divisor";hit.set(l,(hit.get(l)||0)+1)}total+=Z.size}
    const maxActual=Math.max(0,...hit.values());if(maxActual>q||hit.size<Math.ceil(total/q))throw "capacity";
    side.push({matched:assignment.size,total,distinct:hit.size,maxActual,lower:Math.ceil(total/q),assignments:[...assignment]});
   }
   results.push({ps,h,quota,n:allA.length,K:labels.size,bestPin,X:String(X),radius2:String(R),P:String(prod(all)),minHPlusOne:String(smallest(h+1)),maxD,q,cov,gcd:String(g),side,edges:allA.length*allB.length,pointsA:allA.map(a=>[a.t,...a.xy.map(String)]),pointsB:allB.map(a=>[a.t,...a.xy.map(String)])});
  }
 }
 return results;
}
console.log(JSON.stringify(hallExperiment(),null,2));

// Node 18+, no dependencies. Exact CRT support-template construction; all coordinates and norms below 2^53.
function main(){
const pairs=[3,5,9,6,10,12], pop=x=>x.toString(2).replace(/0/g,'').length;
const mod=(a,m)=>((a%m)+m)%m;
function inv(a,m){for(let i=1;i<m;i++)if(mod(a*i,m)===1)return i;throw Error("nonunit")}
function rt(p){for(let i=1;i<p;i++)if(i*i%p===p-1)return i;throw Error("nonsplit")}
function accepted(s,mask){return pop(s)>=3||pairs.some((p,i)=>p===s&&(mask>>i&1))}
function opp(mask){return pairs.reduce((v,p,i)=>v|((1-((mask>>pairs.indexOf(15^p))&1))<<i),0)}
function weight(ps,mask){let w=0;for(let s=0;s<16;s++)if(accepted(s,mask)){let v=1;for(let i=0;i<4;i++)if(!(s>>i&1))v*=ps[i>>1]-1;w+=v}return w}
function generators(mask){return Array.from({length:16},(_,s)=>s).filter(s=>accepted(s,mask)&&!Array.from({length:16},(_,t)=>t).some(t=>t!==s&&(t&s)===t&&accepted(t,mask)))}
function getCandidates(blocks,masks,R){
 const primes=blocks.flat(), roots=primes.map(rt), slots=primes.flatMap((p,i)=>[[p,roots[i]],[p,p-roots[i]]]);let out=new Map();
 for(const s of generators(masks[0]))for(const t of generators(masks[1])){
  const bits=s|(t<<4);let M=1,k=0,Y=1;
  for(let i=0;i<4;i++){let z=(bits>>(2*i))&3;if(!z)continue;let p=primes[i],a=z===3?0:slots[2*i+(z===2?1:0)][1];if(z===3)Y*=p;
    k+=M*mod((a-k)*inv(M%p,p),p);M*=p;
  }
  for(let y=Math.ceil(-R/Y)*Y;y<=R;y+=Y){const h=Math.floor(Math.sqrt(R*R-y*y)), r=mod(k*y,M);for(let x=r+Math.ceil((-h-r)/M)*M;x<=h;x+=M)out.set(x+","+y,[x,y])}
 }
 return [...out.values()].sort((a,b)=>a[0]*a[0]+a[1]*a[1]-b[0]*b[0]-b[1]*b[1]||a[0]-b[0]||a[1]-b[1]);
}
function hist(A,B){let h=new Map();for(let [x,y] of A)for(let [u,v] of B){let d=(x-u)**2+(y-v)**2;h.set(d,(h.get(d)||0)+1)}return h}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function optimize(A,B,pa,pb){let h=hist(A,B);for(let round=0;round<2;round++)for(let side=0;side<2;side++){let C=side?B:A,D=side?A:B,P=side?pb:pa,used=new Set([...C,...D].map(x=>x.join(",")));
 for(let i=0;i<C.length;i++){let old=C[i],best=old,bestK=h.size;const ds=z=>D.map(w=>(z[0]-w[0])**2+(z[1]-w[1])**2);
 const add=(arr,delta)=>{for(let d of arr){let k=(h.get(d)||0)+delta;if(k)h.set(d,k);else h.delete(d)}};
 add(ds(old),-1);for(let z of P.slice(0,2*C.length)){if(used.has(z.join(",")))continue;let d=ds(z);add(d,1);if(h.size<bestK){bestK=h.size;best=z}add(d,-1)}
 add(ds(best),1);used.delete(old.join(","));used.add(best.join(","));C[i]=best;
 }}return h}

let records=[],decisions=[],weights=0,crossPairs=0;
const masks=Array.from({length:64},(_,m)=>m).filter(m=>(m&1)&&!(m&32)&&pop(m)===3);
if(masks.length!==6)throw Error("six weighted maximizers");
for(const blocks of [[[5,13],[41,61]],[[5,17],[101,109]],[[13,29],[101,137]]]){
 for(let i=0;i<2;i++){let [p,q]=blocks[i], H=(q-1)**2,M=(p-1)*(q-1),t=2*(p+q-2)+1,W=t+H+2*M;
  for(let m=0;m<64;m++){let a=weight(blocks[i],m),b=weight(blocks[i],opp(m));if(a+b>2*W||a*b>W*W)throw Error("weight");if((a*b===W*W)!==masks.includes(m))throw Error("maximizer");weights++}
 }
 for(let n of [16,32,64,128]){
  let best=null,bestAny=null;
  for(let a of masks)for(let b of masks){
   let ma=[a,b],mb=ma.map(opp),R=16,pa,pb;
   for(;;){pa=getCandidates(blocks,ma,R);pb=getCandidates(blocks,mb,R);if(pa.length>=4*n&&pb.length>=4*n)break;R*=2;if(R>32768)throw Error("radius")}
   let A=[],B=[],used=new Set();for(let i=0;i<n;i++)for(const [C,P] of [[A,pa],[B,pb]]){let z=P.find(w=>!used.has(w.join(",")));C.push(z);used.add(z.join(","))}
   let h=hist(A,B),g=[...h.keys()].reduce(gcd,0);let record={blocks,n,R,ma,mb,K:h.size,g,A,B};crossPairs+=n*n;
   // Independently enumerate all n^2 ordered pairs via dot products; verify coverage and support.
   let h2=new Map();for(const [x,y] of A)for(const [u,v] of B){let d=x*x+y*y+u*u+v*v-2*(x*u+y*v);if(d<=0||!blocks.every(ps=>ps.some(p=>d%p===0)))throw Error("coverage");h2.set(d,(h2.get(d)||0)+1)}
   if(h2.size!==h.size||[...h].some(([d,k])=>h2.get(d)!==k))throw Error("hist");
   decisions.push({blocks,n,R,ma,mb,K:h.size,g});
   if(!bestAny||record.K<bestAny.K)bestAny=record;
   if(g===1&&(!best||record.K<best.K))best=record;
  }
  if(!best)throw Error("no primitive candidate");
  let {A,B,ma,mb,R}=best,pa=getCandidates(blocks,ma,R),pb=getCandidates(blocks,mb,R);let seed=best.K,h=optimize(A,B,pa,pb),g=[...h.keys()].reduce(gcd,0);
  if(g!==1){A=best.A;B=best.B;throw Error("optimization lost primitivity")}
  // BigInt independent audit of all saved winning coordinates.
  let h2=new Map();for(let a of A)for(let b of B){let [x,y]=a.map(BigInt),[u,v]=b.map(BigInt);let d=Number((x-u)*(x-u)+(y-v)*(y-v));if(d<=0||!blocks.every(ps=>ps.some(p=>d%p===0)))throw Error("winner");h2.set(d,(h2.get(d)||0)+1)}
  if(h2.size!==h.size||[...h].some(([d,k])=>h2.get(d)!==k))throw Error("winner histogram");crossPairs+=n*n;
  records.push({...best,A,B,seed,K:h.size,g,bestAny:{K:bestAny.K,g:bestAny.g},hist:[...h].sort((a,b)=>a[0]-b[0])});
 }
}
return {records,decisions,weights,crossPairs};
}

console.log(JSON.stringify(main(),null,2));

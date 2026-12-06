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
let records=[],weightChecks=0,coverChecks=0;
for(const blocks of [[[5,13],[41,61]],[[5,17],[101,109]],[[13,29],[101,137]]]){
 let opts=[];for(let a=0;a<64;a++)for(let b=0;b<64;b++){let ma=[a,b],mb=ma.map(opp),wa=weight(blocks[0],a)*weight(blocks[1],b),wb=weight(blocks[0],mb[0])*weight(blocks[1],mb[1]);opts.push({ma,mb,wa,wb});weightChecks++}
 let bestMin=opts.reduce((a,b)=>Math.min(b.wa,b.wb)>Math.min(a.wa,a.wb)?b:a);
 let bestProd=opts.reduce((a,b)=>b.wa*b.wb>a.wa*a.wb?b:a);
 let tri=pairs.reduce((v,p,i)=>v|(((p&7)===p?1:0)<<i),0),sym={ma:[tri,tri],mb:[tri,tri],wa:weight(blocks[0],tri)*weight(blocks[1],tri),wb:weight(blocks[0],tri)*weight(blocks[1],tri)};
 for(const [kind,o] of [["max-min",bestMin],["max-product",bestProd],["triangle",sym]])for(const n of [16,32,64,128]){
  let R=16,pa,pb;for(;;){pa=getCandidates(blocks,o.ma,R);pb=getCandidates(blocks,o.mb,R);if(pa.length>=4*n&&pb.length>=4*n)break;R*=2;if(R>32768)throw Error("radius limit")}
  let A=[],B=[],used=new Set();for(let i=0;i<n;i++)for(const [C,P] of [[A,pa],[B,pb]]){let z=P.find(w=>!used.has(w.join(",")));C.push(z);used.add(z.join(","))}
  let seed=hist(A,B).size;let h=optimize(A,B,pa,pb);let d=[...h.keys()].sort((a,b)=>a-b);let g=d.reduce(gcd,0);
  // Independent BigInt dot-product and divisibility recount, no support predicates.
  let recount=new Map();for(let a of A)for(let b of B){let [x,y]=a.map(BigInt),[u,v]=b.map(BigInt);let z=Number(x*x+y*y+u*u+v*v-2n*(x*u+y*v));if(z<=0)throw Error("overlap");recount.set(z,(recount.get(z)||0)+1);for(let block of blocks){if(!block.some(p=>z%p===0))throw Error("cover");coverChecks++}}
  if(recount.size!==h.size||[...h].some(([d,k])=>recount.get(d)!==k))throw Error("histogram mismatch");
  records.push({blocks,kind,n,R,ma:o.ma,mb:o.mb,wa:o.wa,wb:o.wb,seed,K:h.size,g,A,B,distances:d});
 }
}
return {records,weightChecks,coverChecks};
}

console.log(JSON.stringify(main(),null,2));

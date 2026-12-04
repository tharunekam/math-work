
function finiteBiclique(ns, allCenters, us, cap, mode) {
 const res={};let tried=0,states=0,aborted=0;
 for (const n of ns)for (const [cx,cy,kname] of allCenters) {
  const T=Math.ceil(2.7*Math.sqrt(n))+4;
  let E=[],O=[];
  for(let x=-T;x<=T;x++)for(let y=-T;y<=T;y++){
    let key=(x-cx)**2+(y-cy)**2;
    if(kname===1)key+=.035*((x-cx)**2-(y-cy)**2);
    if(kname===2)key+=.035*(x-cx)*(y-cy);
    ((x+y)%2?O:E).push({x,y,key});
  }
  E.sort((a,b)=>a.key-b.key||a.x-b.x||a.y-b.y);O.sort((a,b)=>a.key-b.key||a.x-b.x||a.y-b.y);
  for(const extra of us) {
   const m=n+extra,a=E.slice(0,m),b=O.slice(0,m);
   const idist=new Map;for(let i=0;i<m;i++)for(let j=0;j<m;j++){
    let d=(a[i].x-b[j].x)**2+(a[i].y-b[j].y)**2;
    if(!idist.has(d))idist.set(d,[]);idist.get(d).push([i,j]);
   }
   let counts=[...idist].sort((a,b)=>a[1].length-b[1].length||b[0]-a[0]);let incl=counts.slice(0,Math.min(14,counts.length));let best=res[n]?.k??Infinity;
   function solve(bad){let ea=new Int8Array(m),eb=new Int8Array(m),used=0;
    const ee=bad.flatMap(k=>idist.get(k));let ar,br;
    function step(ra,rb){if(++used>cap)return false;
     let dsA=new Uint16Array(m),dsB=new Uint16Array(m),ct=0;
     for(const [i,j] of ee)if(!ea[i]&&!eb[j]){dsA[i]++;dsB[j]++;ct++;}
     if(!ct){ar=a.filter((p,i)=>!ea[i]).slice(0,n).map(p=>[p.x,p.y]);br=b.filter((p,j)=>!eb[j]).slice(0,n).map(p=>[p.x,p.y]);return true}
     if(ra===0&&rb===0)return false;
     let maxa=0,ai=0,maxb=0,bj=0;for(let i=0;i<m;i++){if(dsA[i]>maxa){maxa=dsA[i];ai=i;}if(dsB[i]>maxb){maxb=dsB[i];bj=i;}}
     if(ct>ra*maxa+rb*maxb)return false;
     if(maxa>rb){if(!ra)return false;ea[ai]=1;const ok=step(ra-1,rb);ea[ai]=0;return ok}
     if(maxb>ra){if(!rb)return false;eb[bj]=1;const ok=step(ra,rb-1);eb[bj]=0;return ok}
     let chosen=null,bestscore=-1;for(const ij of ee){let [i,j]=ij;if(!ea[i]&&!eb[j]&&dsA[i]+dsB[j]>bestscore){chosen=ij;bestscore=dsA[i]+dsB[j]}}
     const [i,j]=chosen;
     if(ra){ea[i]=1;if(step(ra-1,rb)){ea[i]=0;return true}ea[i]=0}
     if(rb){eb[j]=1;if(step(ra,rb-1)){eb[j]=0;return true}eb[j]=0}return false
    } 
    if(!step(extra,extra)){states+=used;if(used>cap)aborted++;return false}
    states+=used;const dd=new Set;for(const p of ar)for(const q of br)dd.add((p[0]-q[0])**2+(p[1]-q[1])**2);
    if(dd.size<best){best=dd.size;res[n]={n,k:dd.size,cx,cy,kname,extra,a:ar,b:br,dist:[...dd].sort((a,b)=>a-b),bad:[...bad]}}return true;
   }
   solve([]);let needed=idist.size-best+1;if(needed<1)needed=1;
   for(let want=needed;want<=incl.length && want<=needed+2;want++){
    let lim=mode===0?4:Math.min(incl.length,want+4);if(want>lim)break;
    function walk(start,bad){if(bad.length===want){tried++;return solve(bad);}
      for(let k=start;k<=lim-(want-bad.length);k++)if(walk(k+1,[...bad,incl[k][0]]))return true;return false;}
    if(!walk(0,[]))break;
   }
  }
 } return {res,tried,states,aborted};
}


function runMultiscale(cap, seedset, qset, kinds){
 const best={},fixed={}; let tested=0, overlapped=0;
 const key=(x,y)=>(x+20000)*40001+(y+20000);
 const N=(x,y)=>x*x+y*y;
 const add=(a,b,z)=>[a[0]+z[0]*b[0]-z[1]*b[1],a[1]+z[0]*b[1]+z[1]*b[0]];
 const points=(fine,coarse,z,twist)=>{let h=new Map;for(const x of fine)for(const y of coarse){let w=add(x,twist?[-y[1],y[0]]:y,z);h.set(key(...w),w);}return [...h.values()].sort((a,b)=>N(...a)-N(...b)||a[0]-b[0]||a[1]-b[1]);};
 const spectrum=(A,B,cut)=>{const H=new Set;for(const a of A){for(const b of B)H.add(N(a[0]-b[0],a[1]-b[1]));if(H.size>cut)return null;}return [...H].sort((a,b)=>a-b);};
 const use=(A,B,desc)=>{let na=Math.min(A.length,B.length);if(na<8||na>cap)return;const setA=new Set(A.map(p=>key(...p)));if(B.some(p=>setA.has(key(...p)))){overlapped++;return;}
   let ns=[...new Set([na,...[16,25,36,49,64,81,100,121,144,196,256].filter(n=>n<na&&n>=na*.70)])];
   for(const n of ns){let a=A.slice(0,n),b=B.slice(0,n); const lim=best[n]?.k??(Math.ceil(.75*n)+3);const d=spectrum(a,b,lim);tested++;if(d&&(!best[n]||d.length<best[n].k))best[n]={n,k:d.length,desc,a,b,d};}
 };
 for(const sd of seedset){const [p,t,pm]=sd;let AA=[],BB=[];for(let x=-t;x<=t;x++)for(let y=-t;y<=t;y++){if(N(x,y)>t*t)continue;
    if((x+y)%2===0&&N(x,y)%p===0)AA.push([x,y]);
    if(Math.abs(x+y)%2===1&&((x%p===0&&y%p===0)||pm===1&&N(x,y)%p===0&&((x+2*y)%p===0)))BB.push([x,y]);
  }
  if(!AA.length||!BB.length||AA.length*BB.length>cap*2)continue;
  for(const z of qset){for(const kt of kinds){let a=points(AA,BB,z,false),b=points(BB,AA,z,kt===1);
    if(kt===2)b=b.map(([x,y])=>[-x,y]); 
    if((z[0]+z[1])%2 && kt===3)b=b.map(([x,y])=>[x+1,y]); 
    use(a,b,{p,t,pm,z,kt,n0:AA.length,m0:BB.length,potential:AA.length*BB.length});}}
 }
return {tested,overlapped,best};}

const small=finiteBiclique([9,16,18,25,36,49,64,81,100],[[0,0,0],[.5,.5,0],[.25,.5,0],[.25,.25,0]],[0,1,2,3,4,5,6],600,1);
const big=finiteBiclique([121,144,196,256],[[0,0,0],[.5,.5,0],[.25,.5,0],[.4,.5,0],[.25,.25,0],[.25,.5,1],[.25,.5,2],[.4,0,0]],[0,1,2,3,4,5,6,7,8,9],900,1);
const seeds=[];for(const p of [5,13,17])for(let t=3;t<21;t++)for(const mode of [0,1])seeds.push([p,t,mode]);
const radices=[];for(let i=0;i<=10;i++)for(let j=0;j<=i;j++)if(i*i+j*j>=2)radices.push([i,j]);
const two=runMultiscale(350,seeds,radices,[0,1,2,3]);
const save={compact:{...small.res,...big.res},sparse:[two.best[196],two.best[256]],search:{small:[small.tried,small.states,small.aborted],big:[big.tried,big.states,big.aborted],sparse:[two.tested,two.overlapped]}};
for(const o of [...Object.values(save.compact),...save.sparse]){
  const ds=new Set;const sq=p=>p[0]*p[0]+p[1]*p[1];
  for(const a of o.a)for(const b of o.b)ds.add(sq(a)+sq(b)-2*(a[0]*b[0]+a[1]*b[1]));
  const vals=[...ds].sort((a,b)=>a-b);
  if(o.a.length!==o.n||o.b.length!==o.n||new Set([...o.a,...o.b].map(z=>JSON.stringify(z))).size!==2*o.n||JSON.stringify(vals)!==JSON.stringify(o.dist??o.d))throw new Error("coordinate check failed");
}
console.log(JSON.stringify(save));

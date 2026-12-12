function replay(first,second){
 function conj(z){return [z[0],-z[1]]}
 function multiply(a,b){return [a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1]]}
 function gaussian(p){for(let y=1;y<p;y++){let x=Math.sqrt(p-y*y);if(x>0&&Number.isInteger(x)&&x<=y)return [BigInt(x),BigInt(y)];if(y*y>=p)break}throw Error("factor "+p)}
 function product(xs){let out=1n;for(const x of xs)out*=BigInt(x);return out}
 function zprod(xs){let out=[1n,0n];for(const z of xs)out=multiply(out,z);return out}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
 function pop(x){let n=0;while(x){n+=x%2;x=Math.floor(x/2)}return n}
 function bit(x,i){return Math.floor(x/(2**i))%2}
 function assert(x,msg){if(!x)throw Error(msg)}
 function add(map,k,x){if(!map.has(k))map.set(k,new Set());map.get(k).add(x)}
 function intersection(a,b){let n=0;for(const x of a)if(b.has(x))n++;return n}
 let result=[],fields=0,edgeTotal=0,tagSupport=0,blockSupport=0,firstEdges=0,secondEdges=0,formulaChecks=0;
 for(const [mode,data] of [["seed",first],["multi",second]]){
  for(const conf of data.configs)for(const control of [false,true]){
   const h=conf.h,H=2**h,dim=mode==="seed"?conf.f+1:conf.b,points=[],factors=mode==="seed"?conf.primes.map(gaussian):null;
   for(let T=0;T<H;T++){
    const R=product(conf.groups.filter((_,i)=>bit(T,i)));
    for(let j=0;j<2;j++){
     const kind=Number((j===1)!==control),s=R*BigInt(j?13:17),id=2*T+j;
     for(let u=0;u<2**dim;u++){
      let fac=[],angularKey;
      if(mode==="seed"){
       const v=Math.floor(u/2),d=(u%2===0?kind:3-kind),word=d+16*v+2**(4+conf.f)*T;
       fac=factors.map((z,i)=>bit(word,i)?conj(z):z);angularKey=word;
      }else{
       for(let i=0;i<conf.b;i++){
        const t=BigInt(conf.ts[i]),a=[2n*t,1n],b=[1n,15n*t];
        fac.push(bit(u,i)?conj(a):a,bit(u,i)^kind?conj(b):b)
       }
       for(let i=0;i<h;i++){const q=gaussian(conf.groups[i]);fac.push(bit(T,(i+1)%h)?conj(q):q)}
       for(const p of conf.buffers){const q=gaussian(p);fac.push(pop(T)%2?conj(q):q)}
       angularKey=T+":"+kind+":"+u;
      }
      const z=zprod(fac),x=s*z[0],y=s*z[1],norm=x*x+y*y;
      points.push({T,j,id,u,x,y,norm,angularKey,s})
     }
    }
   }
   const n=points.length,all=new Set(),pins=points.map(()=>new Set()),diagonal=new Set(),groups=new Map(),layers=new Map(),witness=new Map(),occ=new Map();
   let g=0n,radius=0n,edges=0;for(const a of points){if(a.norm>radius)radius=a.norm;add(occ,a.angularKey,a.id)}
   assert(new Set(points.flatMap(a=>[`${a.x},${a.y}`,`${-a.x},${-a.y}`])).size===2*n,"points");
   for(let i=0;i<n;i++)for(let j=i;j<n;j++){
    const a=points[i],b=points[j],L=a.norm+b.norm+2n*(a.x*b.x+a.y*b.y),weight=i===j?1:2;
    edges+=weight;all.add(L);pins[i].add(L);pins[j].add(L);g=gcd(g,L);
    if(a.id===b.id){
     diagonal.add(L);add(groups,a.T,L);add(layers,a.id,L);
     let d=a.u^b.u;
     if(mode==="seed"){
      if(d===1)add(witness,a.id+":0",L)
     }else{
      if(d>0&&(d&(d-1))===0)add(witness,a.id+":"+Math.log2(d),L);
      for(let k=0;k<conf.b;k++){let t=BigInt(conf.ts[k]),N=(4n*t*t+1n)*(225n*t*t+1n);assert(gcd(N,L)===(bit(d,k)?1n:N),"block");blockSupport+=weight}
     }
     for(let k=0;k<h;k++){let p=BigInt(conf.groups[k]);assert(L%(p*p)===0n?bit(a.T,k)===1:bit(a.T,k)===0,"tag");tagSupport+=weight}
    }
   }
   let overlaps=0,layerIntersections=0,maxOverlap=0;
   for(let T=0;T<H;T++){const q=intersection(layers.get(2*T),layers.get(2*T+1));layerIntersections+=q;maxOverlap=Math.max(maxOverlap,q);
    for(let k=0;k<(mode==="seed"?1:conf.b);k++){const x=witness.get(2*T+":"+k),y=witness.get((2*T+1)+":"+k);assert(x.size===1&&y.size===1,"witness size");overlaps+=intersection(x,y)}
   }
   assert([...groups.values()].reduce((s,x)=>s+x.size,0)===diagonal.size,"group separation");
   const common={control,n,K:all.size,diag:diagonal.size,edges,maxWeightedOccupancy:Math.max(...[...occ.values()].map(s=>s.size))*2**dim,subperiod:radius<product(mode==="seed"?conf.primes:[...conf.active,...conf.groups,...conf.buffers])**2n,radius2:String(radius)};
   let row;
   if(mode==="seed"){
    row={h,f:conf.f,...common,layerSum:[...layers.values()].reduce((s,x)=>s+x.size,0),layerIntersections,maxGroupOverlap:maxOverlap,overlaps,pinMin:Math.min(...pins.map(p=>p.size)),pinMax:Math.max(...pins.map(p=>p.size)),gcd:String(g),Q:String(product(conf.primes))};firstEdges+=edges;
   }else{
    const expected=H*H*3**conf.b+(H*H-H/2)*4**conf.b+H-(control?0:H*conf.b);
    assert(all.size===expected,"complete orbit envelope attained");formulaChecks++;
    row={b:conf.b,h,...common,singleOverlap:overlaps,allOverlap:layerIntersections,maxOverlap,minPin:Math.min(...pins.map(p=>p.size)),maxPin:Math.max(...pins.map(p=>p.size)),rawGcd:String(g),Q:conf.Q,primitiveAfterHalfScaling:g===4n};secondEdges+=edges;
   }
   const original=(mode==="seed"?first.results:second.rows).find(r=>r.h===h&&r.control===control&&(mode==="seed"?r.f===conf.f:r.b===conf.b));
   for(const [k,v] of Object.entries(row)){assert(original[k]===v,mode+" "+h+" "+k+" got "+v+" expected "+original[k]);fields++}
   edgeTotal+=edges;result.push({mode,...row});
  }
 }
 return {fields,edgeTotal,firstEdges,secondEdges,tagSupport,blockSupport,formulaChecks,configurations:result.length,rows:result}
}
const fs=require('node:fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/results.json','utf8')),JSON.parse(fs.readFileSync(__dirname+'/multiblock-results.json','utf8'))),null,2));

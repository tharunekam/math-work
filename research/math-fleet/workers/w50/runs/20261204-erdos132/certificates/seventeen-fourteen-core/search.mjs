// Exact rational extensions of the 14-site lattice cores of Amit and Claude, Theorem 22.
import { readFileSync } from 'node:fs';
const data = JSON.parse(readFileSync(new URL('../finite-sixteen-catalogue/lattice-shapes.json', import.meta.url),'utf8'));

function buildCores(base, h) {
  const q=(a,b)=>a*a+a*b+b*b;
  function gcd(a,b) { return b ? gcd(b,a%b) : Math.abs(a); }
  function normalize(x,y,z) {
    if (z<0) {x=-x;y=-y;z=-z;}
    const g=gcd(gcd(x,y),z);
    return [x/g,y/g,z/g];
  }
  const palette=[1,3,4,7,9,12,13];
  const byKey=new Map();const circleSets=new Map();const lineSets=new Map();
  let potential=0, exactHits=0;
  for (let i=0;i<base.length;i++) for (let j=i+1;j<base.length;j++) {
    const [a,b]=base[i],[c,d]=base[j], U=2*(c-a)+(d-b),V=(c-a)+2*(d-b);
    const collinear=base.filter(([x,y])=>(c-a)*(y-b)===(d-b)*(x-a)).length;
    lineSets.set(i+','+j,collinear);
    for (let k=j+1;k<base.length;k++) {
      const [e,f]=base[k],W=2*(e-a)+(f-b),L=e-a+2*(f-b),det=U*L-V*W;
      if (!det) continue;
      function position(aa,bb) {
        const t=aa+q(c,d)-q(a,b),u=bb+q(e,f)-q(a,b);
        return normalize(t*L-u*V,U*u-W*t,det);
      }
      const [cx,cy,cz]=position(0,0), radius=q(cx-cz*a,cy-cz*b);
      circleSets.set(i+','+j+','+k,base.filter(([x,y])=>q(cx-x*cz,cy-y*cz)===radius).length);
      for(const first of palette) for(const second of palette) for (const third of palette) {
        potential++;
        const site=position(first-second,first-third);
        if(q(site[0]-a*site[2],site[1]-b*site[2])!==first*site[2]**2) continue;
        exactHits++;byKey.set(site.join(','),site);
      }
    }
  }
  const maxCircle=Math.max(...circleSets.values()),maxLine=Math.max(...lineSets.values());
  if (maxCircle+maxLine >= h) throw Error('three noncollinear old spokes not established');
  const pool=[...byKey.values()];
  const bas=base.map(([x,y])=>[x,y,1]);
  function squared(x,y) {
    const [a,b,c]=x,[d,e,f]=y;
    const den=(c*f)**2, num=q(a*f-d*c,b*f-e*c), g=gcd(num,den);
    if(!Number.isSafeInteger(num)||!Number.isSafeInteger(den)) throw Error('rational overflow');
    return num/g+'/'+(den/g);
  }
  const old=new Set(palette.map(x=>x+'/1'));
  const all=[];
  for(let mask=0;mask<(1<<base.length);mask++) {
    const core=bas.filter((_,i)=>(mask>>i)&1);
    if(core.length!==h)continue;
    const keys=new Set(core.map(x=>x.join(',')));
    const unique=new Set();
    for(let j=0;j<h;j++)for(let i=0;i<j;i++)unique.add(squared(core[i],core[j]));
    if(unique.size!==7||[...unique].some(x=>!old.has(x)))continue;
    const options=[];
    for(const site of pool){
      if(keys.has(site.join(',')))continue;
      const next=new Set(core.map(v=>squared(site,v)).filter(d=>!old.has(d)));
      if(next.size<=1)options.push({site,novel:next.size?[...next][0]:null});
    }
    all.push({core,options});
  }
  return {poolSize:pool.length,maxCircle,maxLine,potential,exactHits,all,squared,palette:old};
}

function census(result, h, name) {
  const {all,palette,squared}=result;
  const table={};
  let leastCoreMultiplicity=Infinity;
  let visited=0, maximal=0;
  const record=(sites,novel)=>{
    visited++;
    const n=sites.length;
    if(!table[n])table[n]={marked:0,minRare:Infinity,minPeak:Infinity,maxPeak:0,profiles:{}};
    const stats=table[n], hist=new Map();
    for(let j=0;j<n;j++)for(let i=0;i<j;i++){
      const d=squared(sites[i],sites[j]);hist.set(d,1+(hist.get(d)||0));
    }
    if(hist.size>8)throw Error('extension exceeded eight labels');
    const freq=[...hist.values()].sort((a,b)=>a-b);
    if(n===h)leastCoreMultiplicity=Math.min(leastCoreMultiplicity,freq[0]);
    stats.marked++;stats.minRare=Math.min(stats.minRare,freq.filter(x=>x<=n).length);
    stats.minPeak=Math.min(stats.minPeak,freq.at(-1));stats.maxPeak=Math.max(stats.maxPeak,freq.at(-1));
    if(n>=17){const key=freq.join(',');stats.profiles[key]=(stats.profiles[key]||0)+1;}
  };
  for(const {core,options} of all) {
    function go(chosen,start,novel){
      record([...core,...chosen],novel);
      let extended=false;
      for(let i=start;i<options.length;i++){
        const option=options[i];
        let fresh=novel;
        if(option.novel&&fresh&&fresh!==option.novel)continue;
        if(option.novel)fresh=option.novel;
        let ok=true;
        for(const p of chosen){
          const d=squared(p,option.site);if(palette.has(d))continue;
          if(fresh&&fresh!==d){ok=false;break;}
          fresh=d;
        }
        if(ok){go([...chosen,option.site],i+1,fresh);extended=true;}
      }
      if(!extended)maximal++;
    }
    go([],0,null);
  }
  return {name,coreSize:h,leastCoreMultiplicity,markedCores:all.length,classifiedObserverPositions:result.poolSize,
    maxOnCircle:result.maxCircle,maxOnLine:result.maxLine,tripleAssignments:result.potential,
    consistentOrderedRadii:result.exactHits,visited,terminalBranches:maximal,table};
}

const result = ['E1','E2','F'].map(name=>census(buildCores(data[name],14),14,name));
console.log(JSON.stringify(result,null,2));

import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync(new URL('../finite-sixteen-catalogue/lattice-shapes.json',import.meta.url),'utf8'));

function buildCores(base, h, newLimit) {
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
      byKey.set([cx,cy,cz].join(','),[cx,cy,cz]);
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
  if (maxLine+2*newLimit >= h) throw Error('neither triple argument established');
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
      if(next.size<=newLimit)options.push({site,novel:[...next]});
    }
    all.push({core,options});
  }
  return {poolSize:pool.length,maxCircle,maxLine,potential,exactHits,all,squared,palette:old};
}

function classify(data, budget, maxSize=40) {
  const {all,palette,squared}=data;
  const totals={};
  let visits=0;
  for(const {core,options} of all){
    const sites=core.concat(options.map(x=>x.site));
    const ids=new Map([...palette].map((x,i)=>[x,i]));
    const get=d=>ids.has(d)?ids.get(d):(ids.set(d,ids.size),ids.size-1);
    const dist=sites.map((p,j)=>sites.slice(0,j).map(q=>get(squared(p,q))));
    const multiplicity=new Int16Array(ids.size);
    for(let j=0;j<core.length;j++)for(const i of dist[j])multiplicity[i]++;
    const chosen=core.map((_,i)=>i);
    function descend(start, colourCount) {
      const size=chosen.length;
      if(!totals[size])totals[size]={marked:0,minRare:100,minPeak:1000,maxPeak:0};
      const row=totals[size];
      let peak=0,rare=0;
      for(const f of multiplicity){
        if(f){peak=Math.max(peak,f);if(f<=size)rare++;}
      }
      row.marked++;row.minPeak=Math.min(row.minPeak,peak);
      row.maxPeak=Math.max(row.maxPeak,peak);row.minRare=Math.min(row.minRare,rare);
      visits++;
      if(size>=maxSize)return;
      for(let j=start;j<sites.length;j++){
        let added=0;
        for(const i of chosen)if(multiplicity[dist[j][i]]++===0)added++;
        if(colourCount+added<=7+budget){
          chosen.push(j);descend(j+1,colourCount+added);chosen.pop();
        }
        for(const i of chosen)multiplicity[dist[j][i]]--;
      }
    }
    descend(core.length,7);
  }
  return {templates:all.length,observers:data.poolSize,palette:7+budget,maxSize,visits,totals};
}

const budget=Number(process.argv[2]);
if(![2,3,4].includes(budget))throw Error('use number of additional labels: 2, 3, or 4');
const maxSize=process.argv.length>3?Number(process.argv[3]):40;
if(!Number.isInteger(maxSize)||maxSize<14||maxSize>40)throw Error('cap must lie in [14,40]');
const out={};
for(const name of ['E1','E2','F'])out[name]=classify(buildCores(data[name],14,budget),budget,maxSize);
console.log(JSON.stringify(out,null,2));

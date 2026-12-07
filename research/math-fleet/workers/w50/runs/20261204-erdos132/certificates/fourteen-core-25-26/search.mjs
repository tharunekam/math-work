import {readFileSync} from 'node:fs';
const bases=JSON.parse(readFileSync(new URL('../finite-sixteen-catalogue/lattice-shapes.json',import.meta.url),'utf8'));
function fourCollinearSites(base,oldLabels) {
  const q=(a,b)=>a*a+a*b+b*b, lines=new Map(), candidates=new Map(), heights=new Map();
  for(let i=0;i<base.length;i++)for(let j=0;j<i;j++){
    const [a,b]=base[i],[c,d]=base[j];
    const ix=base.map((p,k)=>(c-a)*(p[1]-b)===(d-b)*(p[0]-a)?k:-1).filter(k=>k>=0);
    if(ix.length===4)lines.set(ix.join(','),ix);
  }
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  let assignments=0;
  for(const ix of lines.values()){
    const [a,b]=base[ix[0]],[c,d]=base[ix[1]],u=c-a,v=d-b,L=q(u,v);
    for(const f of oldLabels)for(const g of oldLabels){
      const T=f-g+L,H=4*L*f-T*T;
      if(H<0)continue;
      const proj=([x,y])=>(2*u+v)*(x-a)+(u+2*v)*(y-b);
      if(!ix.every(k=>{const [x,y]=base[k];return oldLabels.some(l=>
        (f+q(x-a,y-b)-l)*2*L===T*proj(base[k]));}))continue;
      assignments++;
      heights.set(H,1+(heights.get(H)||0));
      let root=0;while(root*root<3*H)root++;
      if(root*root!==3*H)throw Error('a quadratic real extension is required');
      for(const sign of [-1,1]){
        const z=6*L,x=a*z+3*T*u-sign*root*(u+2*v),y=b*z+3*T*v+sign*root*(2*u+v);
        const d=gcd(gcd(x,y),z),p=[x/d,y/d,z/d];
        if(!ix.every(k=>oldLabels.some(r=>q(p[0]-base[k][0]*p[2],p[1]-base[k][1]*p[2])===r*p[2]*p[2])))throw Error('bad rationalized intersection');
        candidates.set(p.join(','),p);
      }
    }
  }
  return {lines:lines.size,assignments,heights:Object.fromEntries(heights),candidates:[...candidates.values()]};
}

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
  if(maxLine!==4||h!==14||newLimit!==5)throw Error('four-site boundary mismatch');
  const collinear=fourCollinearSites(base,palette);
  for(const candidate of collinear.candidates)byKey.set(candidate.join(','),candidate);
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

function highCensus(data, budget, targets) {
  const {all,palette,squared}=data, totals=Object.fromEntries(targets.map(n=>[n,{marked:0,minRare:null,minPeak:null,maxPeak:null}]));
  let branches=0,pruned=0;
  for(const {core,options} of all) {
    const sites=core.concat(options.map(v=>v.site));
    const ids=new Map([...palette].map((x,i)=>[x,i]));
    const key=d=>ids.has(d)?ids.get(d):(ids.set(d,ids.size),ids.size-1);
    const dist=sites.map((p,i)=>sites.slice(0,i).map(q=>key(squared(p,q))));
    const freq=new Int16Array(ids.size), selected=core.map((_,i)=>i);
    for(let j=0;j<core.length;j++)for(const id of dist[j])freq[id]++;
    const minN=Math.min(...targets),maxN=Math.max(...targets);
    const needNew=(j,used)=>{
      let fresh=0;const seen=[];
      for(const i of selected){const d=dist[j][i]??dist[i][j];if(!freq[d]&&!seen.includes(d)){
        seen.push(d);fresh++;if(used+fresh>7+budget)return false;}}
      return true;
    };
    function walk(pending,used){
      branches++;
      const n=selected.length;
      if(totals[n]){
        let peak=0,rare=0;
        for(const f of freq)if(f){peak=Math.max(f,peak);if(f<=n)rare++;}
        const u=totals[n];u.marked++;u.minPeak=Math.min(u.minPeak??peak,peak);
        u.maxPeak=Math.max(u.maxPeak??peak,peak);u.minRare=Math.min(u.minRare??rare,rare);
      }
      if(n>=maxN)return;
      const remaining=pending.filter(j=>needNew(j,used));
      if(n+remaining.length<minN){pruned++;return;}
      for(let i=0;i<remaining.length;i++){
        if(n+remaining.length-i<minN)break;
        const j=remaining[i];let extra=0;
        for(const k of selected)if(freq[dist[j][k]]++===0)extra++;
        selected.push(j);walk(remaining.slice(i+1),used+extra);selected.pop();
        for(const k of selected)freq[dist[j][k]]--;
      }
    }
    walk(options.map((_,i)=>i+core.length),7);
  }
  return {coreCount:all.length,branches,pruned,totals};
}

const out={};
for(const name of ['E1','E2','F'])out[name]=highCensus(buildCores(bases[name],14,5),5,[25,26]);
console.log(JSON.stringify(out,null,2));

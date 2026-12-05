import {readFileSync,writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {prepare} from './screen-bare-p1.mjs';
import {periodExactSearch} from './exact-period-ambient-search.mjs';
import {makeAmbientProbe} from './ambient-witness-cache.mjs';
import {findAmbientObstruction} from './ambient-generation.mjs';
import {periodOrbits} from './screen-period-orbits-independently.mjs';
import {closeWithFullPlanes} from './propagate-full-plane-intersections.mjs';
export function periodicSingletons(A,original,m,mask,first,rows,opts){
  const rc=opts.previous,out=rc?rc.records.slice():[],active=mask.slice();
  for(const r of out)for(const d of r.axes){const k=2187*d+r.t;active[k>>3]|=1<<(k&7);}
  const priorSeed=out.filter(r=>r.dead[0]==='ambient-hull').map(r=>r.dead[1].seed),quick=opts.makeProbe(opts.find,priorSeed);
  let step=rc?rc.next:0,round=rc?rc.round:0,budget=opts.budget,changed=rc?rc.changed:0,terminal=null;
  const filtered=rows.filter(r=>r.periods.includes(m.period));
  function probe(path){const p=path.length?{nodes:[],pending:[path],open:[]}:null;return opts.search(A,original,m,active,first,{quick,full:opts.glue||null,previous:p,budget:1}).nodes[0];}
  while(budget-->0){
    if(step===filtered.length){
      round++;step=0;
      const root=probe([]);if(root[1]==='EXCLUDED'){terminal=root[2];break;}
      if(!changed)return {period:m.period,records:out,next:0,round,changed:0,terminal:null,status:'FIXED_POINT'};
      changed=0;
    }
    const r=filtered[step++],{axes,t}=r;
    if(axes.some(d=>{const k=2187*d+t;return active[k>>3]>>(k&7)&1;}))continue;
    const n=probe([[axes[0],t]]);
    if(n[1]!=='EXCLUDED')continue;
    out.push({round,offset:step-1,axes,t,dead:n[2]});changed++;
    for(const d of axes){const k=2187*d+t;active[k>>3]|=1<<(k&7);}
    const root=probe([]);if(root[1]==='EXCLUDED'){terminal=root[2];break;}
  }
  return {period:m.period,records:out,next:step,round,changed,terminal,status:terminal?'EXCLUDED':'PENDING'};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [census,period,budget,output,prev]=process.argv.slice(2),c=prepare(),mask=Buffer.from(c.absolute);
 const models=JSON.parse(readFileSync(census)).survivors.filter(m=>[85,382,383,456,458,481].includes(m.period));
 const m=models.find(p=>p.period===Number(period)),n=Number(budget);if(!m||!output||!Number.isSafeInteger(n)||n<1)throw Error('Expected CENSUS PERIOD BUDGET OUTPUT [PRIOR]');
 for(const d of [148,1266,1297]){const k=d*2187+1834;mask[k>>3]|=1<<(k&7);}
 const rows=periodOrbits(c.A,c.initial,models,mask),previous=prev?JSON.parse(readFileSync(prev)):null;
 if(previous&&(previous.period!==m.period||previous.status!=='PENDING'))throw Error('Invalid prior');
 const z=periodicSingletons(c.A,c.initial,m,mask,c.fragments[0][1],rows,{search:periodExactSearch,makeProbe:makeAmbientProbe,find:findAmbientObstruction,glue:process.env.FULL_GLUING==='1'?closeWithFullPlanes:null,budget:n,previous});
 writeFileSync(output,JSON.stringify(z)+'\n');console.log(JSON.stringify({period:z.period,status:z.status,removed:z.records.length,next:z.next,round:z.round}));
}

import {rebuildNativeRows} from './native-quotient-enumeration.mjs';
import {ambient323} from './conditional-27-10-vector-hosts.mjs';

export function nativeSignedCrosswalk(catalogue,bank,gates) {
 const g=ambient323(),N=g.n,bytes=Math.ceil(N*N/8),stages=gates.map(()=>({counts:Array(36).fill(0),kept:bank.supports.map(o=>new Uint8Array(Math.ceil(o.domain/8))),possible:new Uint8Array(bytes),lost_rows:[]}));
 function blocked(data,d,t){const k=N*d+t;return data[k>>3]>>(k&7)&1;}
 function mark(data,d,t){const k=N*d+t;data[k>>3]|=1<<(k&7);}
 const mandatory=new Set(),point=(i,w)=>3*catalogue.rows[i].reduce((a,x)=>3*a+x,0)+(catalogue.phases[i]+w)%3;
 for(const [i,j,k]of catalogue.specification){const x=point(i,0),y=point(j,0),z=point(k,1);for(const d of [g.rep[g.sub(x,y)],g.rep[g.sub(y,z)],g.rep[g.sub(x,z)],g.rep[g.add(x,g.add(y,z))]])mandatory.add(d);}
 if(mandatory.size!==144)throw Error('native coordinate convention');
 const check=rebuildNativeRows(catalogue,bank.supports,Array.from({length:36},()=>new Set()),row=>{
  for(let j=0;j<gates.length;j++){
   const stage=stages[j],mask=gates[j];
   const obstruction=mask&&row.cells.find(([d,t])=>blocked(mask,d,t));
   if(obstruction){stage.lost_rows.push([row.support,row.id,...obstruction]);break;}
   const k=row.id-1;stage.kept[row.support][k>>3]|=1<<(k&7);stage.counts[row.support]++;
   for(const[d,t]of row.cells)mark(stage.possible,d,t);
  }
 });
 const initial=stages[0];if(initial.counts.reduce((a,b)=>a+b,0)!==60217)throw Error('catalogue total');
 for(let j=1;j<stages.length;j++){
  const prev=stages[j-1],cur=stages[j],gate=gates[j],lostShort=[],unsupported=[],raw=new Uint8Array(bytes);
  for(let d=1;d<N;d++)if(g.rep[d]===d)for(let t=0;t<N;t++)if(blocked(prev.possible,d,t)&&!blocked(cur.possible,d,t)){
   if(!t){lostShort.push(d);continue;}
   const a=[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]].sort((a,b)=>a-b);if(d!==a[0])continue;
   const law=[...a,g.rep[t]],native=law.find(q=>mandatory.has(q));if(!native)throw Error('lost native orbit with no obligatory native base intersection');
   if(!a.every(q=>blocked(prev.possible,q,t)&&!blocked(cur.possible,q,t)))throw Error('partial lost signed orbit');
   if(a.some(q=>blocked(gate,q,t))){if(!a.every(q=>blocked(gate,q,t)))throw Error('partly excluded signed orbit');continue;}
   unsupported.push([d,t,native]);for(const q of a)mark(raw,q,t);
  }
  cur.implicitly_excluded_longs=unsupported;cur.implicitly_excluded_mask=raw;cur.lost_short_cells_without_nonnative_check=lostShort;
 }
 return {stages,possible_before:check.output};
}

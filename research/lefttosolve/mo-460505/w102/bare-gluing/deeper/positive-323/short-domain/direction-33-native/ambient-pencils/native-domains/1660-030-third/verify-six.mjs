import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {childInputs,childState} from '../verify-native-domains.mjs';
import {reverseProject} from '../../reverse-all-fragments.mjs';
import {verifyMarkedLeaf} from '../../../fragment-intersection/verify-fragment-contradiction.mjs';
import {inputs as optionalInputs} from '../../../aperiodic-optional/search-optional.mjs';
import {verifyTwoHostPencil} from '../../../../double-projection/refined-native/verify-row.mjs';

function verifyComponent({add,sub,opp,rep,native,flags,primary,secondary,extra,additionalHosts,witness}) {
  const N=2187,need=(v,why)=>{if(!v)throw Error(why);};
  const T=Int16Array.from(native),H=[];
  for(const h of [primary,secondary,...additionalHosts]){
    const points=new Set([0]);for(const[d,t]of h){need(T[d]<0||T[d]===t,'signed vector compatibility');T[d]=T[opp[d]]=t;points.add(d);points.add(opp[d]);}need(points.size===27,'27-point vector plane');H.push(points);
  }
  for(const[d,t]of extra){need(T[d]<0||T[d]===t,'known scalar compatibility');T[d]=T[opp[d]]=t;}
  const [d,t]=witness.pencil,L=witness.line;
  need(T[d]===t && L.length===3 && L[0]===0 && L[1]===d && L[2]===sub(t,d) && new Set(L).size===3,'actual common line');
  const owner=new Map(); const group=x=>owner.get(x)||new Set([x]);
  for(const row of witness.events){
    const [x,y,rule,...data]=row;need(!L.includes(x)&&!L.includes(y)&&x!==y,'distinct off-line endpoints');
    if(rule===0){
      const [l]=data;need(L.includes(l)&&T[rep[sub(l,x)]]===add(l,add(x,y)),'third on line through a pencil point');
    }else if(rule===1){
      const [f,s,l,m]=data;need(l!==m&&L.includes(l)&&L.includes(m),'shared two points of common line');
      for(const z of [x,y,l,m])need(flags[f*N+sub(z,s)]===1,'translated compulsory fragment incidence');
    }else if(rule===2){
      const h=H[data[0]];need(h && [...L,x,y].every(z=>h.has(z)),'pair and entire pencil line lie in the required vector plane');
    }else if(rule===3){
      const [z]=data;need(x!==z&&!L.includes(z)&&group(x).has(z),'old off-line component justified');
      need(T[rep[sub(x,z)]]===add(x,add(y,z)),'third of a determined internal join');
    }else throw Error('unknown rule');
    const a=group(x),b=group(y);need(!a.has(y),'nonredundant witness');
    for(const u of b)a.add(u);for(const u of a)owner.set(u,a);
  }
  const proved=[...group(witness.points[0])].sort((a,b)=>a-b);
  need(JSON.stringify(proved)===JSON.stringify(witness.points)&&witness.required_pair.every(x=>proved.includes(x)),'component exceeds capacity 27 minus 3');
  return witness.events.length;
}


export function verifyPhysicalStatusPath(g,{K,flags,first,second,extra,proof,additionalHosts=[]}){const {N,add,sub,rep,opp}=g,T=Int16Array.from(g.D);for(const[d,t]of [...first,...second,...additionalHosts.flat(),...extra])T[d]=T[opp[d]]=t;const need=(b,r)=>{if(!b)throw Error(r);};const ck=verifyComponent,ver={...g,native:g.D,flags,primary:first,secondary:second,additionalHosts,extra};
 need(flags[proof.known_positive]===1&&flags[proof.known_exterior]===2,'initial positive/exterior');let active=K[proof.known_positive],joins=0;
 for(const e of proof.edges){const[i,j]=e.cells,[d,t]=e.pencil,L=[0,d,sub(t,d)];need(T[d]===t&&new Set(L).size===3,'line');const [f,w,q]=e.owners[0];for(const[o,s,u]of e.owners){need(!L.includes(u)&&flags[o*N+sub(u,s)]===1,'off-line owner');need(L.filter(l=>flags[o*N+sub(l,s)]===1).length>=2,'owner contains line');}
 let required;if(e.kind===1){need(e.owners.length===1&&Math.floor(i/N)===f&&Math.floor(j/N)===f,'owner-one same fragment');required=[add(i%N,w),add(j%N,w)];}
 else {need(e.owners.length===2,'two owners');const[h,v,p]=e.owners[1];need(Math.floor(i/N)===f&&Math.floor(j/N)===h,'translated fragment labels');if(e.kind===2){need(add(i%N,w)===add(j%N,v),'same translated physical point');required=[q,p];}else{need(e.kind===3&&add(i%N,w)===p&&add(j%N,v)===q,'cross-owner incidences');}}
 if(required){need(JSON.stringify(e.component.pencil)===JSON.stringify(e.pencil)&&JSON.stringify(e.component.line)===JSON.stringify(L)&&required.every(u=>!L.includes(u)),'same physical pencil');need(JSON.stringify(required)===JSON.stringify(e.component.required_pair),'component endpoint accounting');joins+=ck({...ver,witness:e.component});}
 const a=K[i],b=K[j];need(active===a||active===b,'unlinked physical classes');active=active===a?b:a;
 }need(active===K[proof.known_exterior],'not an exterior endpoint');return{edges:proof.edges.length,off_line_joins:joins};}


const json=file=>JSON.parse(readFileSync(new URL(file,import.meta.url)));
const hash=b=>createHash('sha256').update(b).digest('hex');
export function optionalCommon(){
 const receipt=json('../../../aperiodic-optional/optional-census.json').consequences;
 const a=optionalInputs(1660),b=optionalInputs(1664),{N,rep,add,sub}=a.G;
 const mask=Uint8Array.from(a.negative,(v,i)=>v&b.negative[i]);
 assert.equal(hash(mask),receipt.prior);
 for(const [d,t] of receipt.new_signed_families)for(const s of [d,rep[add(d,t)],rep[sub(d,t)]]){const j=N*s+t;mask[j>>3]|=1<<(j&7);}
 assert.equal(hash(mask),receipt.sha256);return mask;
}
export function thirdState(env,row,outer){
 const {g,E}=env,third=env.bank.find(c=>c.support===row.third_support&&c.id===row.third_id)?.cells;
 assert.deepEqual(third,row.third_table);
 assert.deepEqual(outer.second,row.second_table);
 let state=outer.state;
 for(const w of row.waves){state=reverseProject(g,{...state,hosts:[E.primary,outer.second,third],extra:[]});
  if(state.failure)throw Error('Original third-host waves fail early');
  assert.deepEqual([hash(new Uint8Array(state.K.buffer)),hash(state.flags)],[w.classes,w.flags]);}
 return {state,third};
}
export function verifyThird(env,outer,row,mask){
 const {g,E}=env,second=outer.second,{state,third}=thirdState(env,row,outer);
 if(row.status==='bounded'){assert.equal(row.terminal,null);return {status:'bounded',waves:row.waves.length};}
 assert.equal(row.status,'excluded');const t=row.terminal;let ck;
 if(t.reason==='status'){ck=verifyPhysicalStatusPath(g,{...state,first:E.primary,second,additionalHosts:[third],extra:[],proof:t.proof});}
 else if(t.reason==='capacity'){ck=verifyTwoHostPencil({...g,native:g.D,flags:state.flags,primary:E.primary,secondary:second,additionalHosts:[third],extra:[],witness:t.proof});}
 else if(t.reason==='translated'){
  const flags=state.flags,positive=Array.from({length:g.F},()=>[]);
  for(let j=0;j<flags.length;j++)if(flags[j]===1)positive[Math.floor(j/g.N)].push(j%g.N);
  const D=E.baseDefects.slice();for(const [d,s] of third)D[d]=D[g.opp[d]]=s;
  const G={...E,baseDefects:D,secondary:second,bare:flags,positives:positive,negative:Uint8Array.from(E.negative,(v,i)=>v|mask[i])};
  ck=verifyMarkedLeaf(G,t.proof);
 }else throw Error('Unknown contradiction kind');
 assert.deepEqual(ck,t.physical);return {status:'excluded',kind:t.reason,replay:ck};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const env=childInputs(process.argv[2],1660),c=json('../1660-030.json'),receipt=json('./six-signed-planes.json'),mask=optionalCommon(),outer=childState(env,c);
 assert.deepEqual(receipt.rows.map(r=>r.third_id),c.passed);
 for(const row of receipt.rows){assert.equal(row.native35_index,c.i);assert.deepEqual(row.parent_waves,c.old_waves);assert.equal(row.third_support,c.examined_support);console.log(JSON.stringify({id:row.third_id,...verifyThird(env,outer,row,mask)}));}
}

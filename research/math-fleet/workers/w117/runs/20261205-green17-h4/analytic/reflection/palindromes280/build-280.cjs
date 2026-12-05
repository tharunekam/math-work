'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {solveCNF,trim,pack}=require('../build-cases.cjs');
function input280(){const raw=[],cl=[],ids=[],seen=new Set();for(const [k,sign] of [[3,-1],[17,1]])for(let d=1;(k-1)*d<280;d++)for(let a=0;a+(k-1)*d<280;a++){const p=Array.from({length:k},(_,j)=>sign*(a+j*d+1));raw.push(p);const q=[...new Set(p.map(l=>Math.sign(l)*Math.min(Math.abs(l),281-Math.abs(l))))].sort((a,b)=>a-b);const h=q.join(',');if(!seen.has(h)){cl.push(q);ids.push(raw.length);seen.add(h)}}return {raw,cl,ids}}
function generate(i,dir) {
 const {cl,raw,ids}=input280(),x=131+i,added=cl.concat([[x+1]]);
 const result=solveCNF(added,140,300000);if(result.result!==20)throw Error('solver did not close case '+i);
 const p=trim(added,result),map=new Map(ids.map((n,k)=>[k+1,n]));map.set(added.length,raw.length+1);
 const words=[],lrat=[];
 for(const z of p.steps){
   const hints=z.h.map(h=>{const n=map.get(h);if(n===undefined)throw Error('unbound hint '+h);return n});
   const sourceId=raw.length+2+words.length;
   words.push('('+pack(z.c.map(l=>2*Math.abs(l)+(l<0?1:0)),9)+','+pack(hints,20)+')');
   map.set(z.id,sourceId);lrat.push(sourceId+' '+z.c.join(' ')+' 0 '+hints.join(' ')+' 0');
 }
 const declarations=[],names=[];
 for(let k=0;k<words.length;k+=80){let name='words'+Math.floor(k/80); names.push(name);declarations.push('private def '+name+' : Array (Nat × Nat) := #[\n  '+words.slice(k,k+80).join(',\n  ')+'\n]')}
 const name='Pure280Case'+i;
 const proof='import Pure280Packed\n\nnamespace Green17Mirror280.C'+i+'\nopen Std.Tactic.BVDecide.LRAT\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n'+declarations.join('\n\n')+'\nprivate def steps : Array IntAction := expand #['+names.join(',')+']\ntheorem checked : (selected '+i+').Unsat := by\n  exact check_sound steps _ (by decide +kernel)\n#print axioms checked\nend Green17Mirror280.C'+i+'\n';
 fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,name+'.lean'),proof);const text=lrat.join('\n')+'\n';fs.writeFileSync(path.join(dir,name+'.lrat'),text);
 const digest=s=>crypto.createHash('sha256').update(s).digest('hex'),meta={case:i,red:x,sourceRows:raw.length+1,steps:p.retained,positiveHints:p.hints,rawLratBytes:Buffer.byteLength(text),rawLratSHA256:digest(text),leanSourceSHA256:digest(proof)};
 fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify(meta,null,2)+'\n');console.log(JSON.stringify(meta));
}
if(require.main===module){const i=Number(process.argv[2]);if(!Number.isInteger(i)||i<0||i>=9)throw Error('central case');generate(i,process.argv[3])}

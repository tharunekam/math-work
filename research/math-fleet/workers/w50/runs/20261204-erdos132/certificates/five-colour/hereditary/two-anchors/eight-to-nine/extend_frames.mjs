function anchorsStep(models,n,shapes){
 const indices=Array.from({length:n+1},(_,i)=>i); const slot=(i,j)=>j*(j-1)/2+i;
 const eqkey=(a,e)=>a.join(',')+'|'+e.join('');
 function remove(c,i){const ids=c.s.map((_,j)=>j).filter(j=>j!==i),e=[];for(let z=1;z<ids.length;++z)for(let t=0;t<z;++t)e.push(c.e[slot(ids[t],ids[z])]);return eqkey(ids.map(j=>c.s[j]),e);}
 function catalog(m){const bank=Object.fromEntries(shapes.map(t=>[t,new Map()])),hits=Object.fromEntries(shapes.map(t=>[t,0])),repeated=Object.fromEntries(shapes.map(t=>[t,0])),roots=new Map();
 const permBySize=new Map();for(const k of [...new Set(shapes.map(t=>t.length===6?4:t.length===10?5:6))]){let specs=[];function rec(a,mask){if(a.length===k){specs.push([a.slice(),indices.slice(0,m).filter(i=>!(mask&(1<<i)))]);return;}for(let i=0;i<m;i++)if(!(mask&(1<<i))){a.push(i);rec(a,mask|(1<<i));a.pop();}}rec([],0);permBySize.set(k,specs);}
 for(const[id,w]of models[m]){const mat=Array.from({length:m},()=>Array(m).fill(-1));let h=0;for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)mat[a][b]=mat[b][a]=w[h++];
 for(const[k,specs]of permBySize.entries())for(const[A,rest]of specs){let tag='',sz=0;const hmap=[-1,-1,-1,-1,-1];for(let a=0;a<k;a++)for(let b=a+1;b<k;b++){const h=mat[A[a]][A[b]];if(hmap[h]===-1)hmap[h]=sz++;tag+=hmap[h];}
 const destination=bank[tag];if(!destination)continue;if(sz<4)throw Error('palette ambiguous');for(let h=0;h<5;h++)if(hmap[h]===-1)hmap[h]=sz++;hits[tag]++;const keyed=rest.map(x=>[A.reduce((s,a)=>s*5+hmap[mat[a][x]],0),x]).sort((a,b)=>a[0]-b[0]);const s=keyed.map(x=>x[0]);if(new Set(s).size!==s.length){repeated[tag]++;continue;}
 const e=[];for(let b=1;b<s.length;b++)for(let a=0;a<b;a++)e.push(hmap[mat[keyed[a][1]][keyed[b][1]]]);const key=eqkey(s,e);if(destination.has(key)&&destination.get(key).id!==id)throw Error('two originals share all normalized coordinates');if(!destination.has(key))destination.set(key,{s,e,id,order:[...A,...keyed.map(q=>q[1])],hmap});if(!roots.has(id))roots.set(id,[tag,[...A]]);}}
 return {bank,hits,repeated,roots};}
 const before=catalog(n),after=catalog(n+1),info={},records={};for(const tag of shapes){const bank=before.bank[tag],target=after.bank[tag],byPrefix=new Map();for(const v of bank.values()){const prefix=remove(v,v.s.length-1);if(!byPrefix.has(prefix))byPrefix.set(prefix,[]);byPrefix.get(prefix).push(v);}
 let tries=0,surv=0,pos=0;const falseRows=[],knownIds=new Set(),seen=new Set();for(const rows of byPrefix.values())for(const a of rows)for(const b of rows){const m=a.s.length;if(a.s[m-1]>=b.s[m-1])continue;for(let last=0;last<5;last++){tries++;const u={s:[...a.s,b.s[m-1]],e:[...a.e,...b.e.slice(slot(0,m-1)),last]};if(!u.s.every((_,i)=>bank.has(remove(u,i))))continue;const code=eqkey(u.s,u.e);if(seen.has(code))throw Error('duplicate generated extension');seen.add(code);surv++;if(target.has(code)){knownIds.add(target.get(code).id);pos++;}else falseRows.push([u.s,u.e.join('')]);}}
 if(pos!==target.size)throw Error(tag+' too few retained extensions: '+[pos,target.size]);records[tag]={old:[...bank.values()].map(c=>[c.s,c.e.join(''),c.id,c.order,c.hmap]),targets:[...target.values()].map(c=>[c.s,c.e.join(''),c.id,c.order,c.hmap]),falseRows};
 info[tag]={occurrences:before.hits[tag],afterOccurrences:after.hits[tag],bad:before.repeated[tag],badAfter:after.repeated[tag],source:bank.size,targets:target.size,prefixes:byPrefix.size,tries,surv,pos,badRows:falseRows.length,knownIds:[...knownIds].sort((a,b)=>a-b)};}
 return {n,shapes,uncoveredSource:models[n].filter(([id])=>!before.roots.has(id)).map(([id])=>id),uncoveredTarget:models[n+1].filter(([id])=>!after.roots.has(id)).map(([id])=>id),chosenSource:[...before.roots],info,records};
}
import { readFileSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
const [input,output]=process.argv.slice(2);
if (!input || !output) throw Error("Usage: node extend_frames.mjs inputs.json evidence.json");
const raw=readFileSync(input);
if (createHash("sha256").update(raw).digest("hex")!=="9d1befed2dd6c8eb527866ff2883861416d30991597feaab7887b9bcaaaf8087") throw Error("Source catalogue digest differs");
const data=JSON.parse(raw);
const result=anchorsStep(data.models,8,["012133","001203","012131","0111201103"]);
if (result.uncoveredSource.length || result.uncoveredTarget.length || Object.values(result.info).some(row=>row.bad || row.badAfter || row.badRows)) throw Error("Coverage, separation or output binding failed");
writeFileSync(output,JSON.stringify(result)+"\n");

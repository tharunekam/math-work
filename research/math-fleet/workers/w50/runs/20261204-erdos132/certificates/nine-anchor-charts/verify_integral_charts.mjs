import { readFileSync, readdirSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

function verifyIntegral(c){
 const tr=BigInt(c.betaTrace),co=BigInt(c.betaConstant),m=BigInt(c.distanceMultiplier),g=c.metric.map(p=>p.map(BigInt)),k=c.lens.length,budget=7-k;
 const K=(a,b)=>[(a[0]*b[0]+co*a[1]*b[1]),a[0]*b[1]+a[1]*b[0]+tr*a[1]*b[1]];
 const old=c.old.map(x=>x.map(BigInt)),lens=c.lens.map(x=>x.join(",")),key=p=>p.join(","),
  codes=new Map(lens.map((p,i)=>[p,i])),olds=new Set(old.map(key)),members=new Map(c.profiles.map((row,i)=>[key(row.p),i])),missing=new Map(c.missing.map((p,i)=>[key(p),i]));
 if(members.size!==c.profiles.length||new Set(lens).size!==k)throw Error("duplicate input: "+c.id);
 const dist=(a,b)=>{let dx=[a[0]-b[0],a[1]-b[1]],dy=[a[2]-b[2],a[3]-b[3]],l=K(g[0],K(dx,dx)),mid=K(g[1],K(dx,dy)),r=K(g[2],K(dy,dy));return [(l[0]+2n*mid[0]+r[0])*m,(l[1]+2n*mid[1]+r[1])*m];};
 let cursor=0;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)if(key(dist(old[i],old[j]))!==lens[+c.word[cursor++]])throw Error("old matrix "+c.id);

 const encoded=(x)=>x.map(BigInt);
 const mins=new Set(c.centers.map(t=>t.slice(0,3).join(",")));
 for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let h=j+1;h<9;h++){
  let v=old[j].map((a,l)=>a-old[i][l]),w=old[h].map((a,l)=>a-old[i][l]),u=K(v.slice(0,2),w.slice(2)),z=K(v.slice(2),w.slice(0,2));
  let independent=u.some((a,l)=>a!==z[l]);if(independent!==mins.has([i,j,h].join(",")))throw Error("missing noncollinear triple "+c.id);
 }
 for (const [i,j,h,pc] of c.centers){const p=encoded(pc),d=key(dist(p,old[i]));if(d!==key(dist(p,old[j]))||d!==key(dist(p,old[h])))throw Error("wrong circumcenter "+c.id)}
 for(const t of c.anchors){let [i,j,h]=t.pins,cc=t.center.map(BigInt);if(!mins.has(t.pins.join(",")))throw Error("degenerate anchor "+c.id);
  for(let f=0;f<2;f++)for(let l=0;l<k;l++){let p=(f?t.V:t.U)[l].map((x,b)=>BigInt(x)+cc[b]),v=dist(p,old[i]),w=dist(p,old[j]),g=dist(p,old[h]);for(let e=0;e<2;e++){if(v[e]-w[e]!==(f?0n:BigInt(c.lens[l][e]))||v[e]-g[e]!==(f?BigInt(c.lens[l][e]):0n))throw Error("wrong polar chart "+c.id);}}
 }
 const masks=c.anchors.map(t=>t.pins.reduce((s,i)=>s|(1<<i),0)),needed=9-2*budget+1;
 for(let mask=0;mask<512;mask++){if(mask.toString(2).replaceAll("0","").length<needed)continue;if(!masks.some(v=>(v&mask)===v))throw Error("lost chosen anchor cover "+c.id)}
 let marked=new Set(),visited=new Map(),trials=0;
 function test(p){
  trials++;const id=key(p);if(olds.has(id)||visited.has(id))return;
  const stats=Array(k).fill(0),extras=new Map();for(let j=0;j<9;j++){const val=key(dist(p,old[j])),ix=codes.get(val);if(ix!==undefined){stats[ix]++;continue}const pos=extras.get(val)||[];pos.push(j);extras.set(val,pos);if(extras.size>budget){visited.set(id,false);return}};
  const code=members.get(id);if(code===undefined)throw Error("true location missing "+c.id+" "+id);
  let want=c.profiles[code],singles=[...extras].flatMap(([v,arr])=>arr.length===1?[[missing.get(v),arr[0]]]:[]).map(q=>q.join(",")).sort();
  if(key(stats)!==key(want.old)||JSON.stringify(singles)!==JSON.stringify(want.single.map(q=>q.join(",")).sort()))throw Error("bad exact histogram or singleton "+c.id);
  marked.add(code);visited.set(id,true);
 }
 for(const t of c.centers)test(t[3].map(BigInt));for(const a of c.anchors){const center=a.center.map(BigInt),u=a.U.map(p=>p.map(BigInt)),v=a.V.map(p=>p.map(BigInt));for(let i=0;i<k;i++)for(let j=0;j<k;j++)for(let l=0;l<k;l++)test(center.map((p,h)=>p+u[i][h]-u[j][h]+v[i][h]-v[l][h]))}
 if(marked.size!==c.profiles.length)throw Error("unattained listed site "+c.id);
 return {id:c.id,trials,distinct_new_positions:visited.size,admissible:marked.size};
}

const dir=process.argv[2]||dirname(fileURLToPath(import.meta.url));
const parts=readdirSync(dir).filter(x=>/^integral-charts-[0-9]+\.jsonl$/.test(x)).sort();
const rows=parts.flatMap(p=>readFileSync(join(dir,p),"utf8").trim().split("\n").map(JSON.parse));
const checks=rows.map(verifyIntegral);
const counts=checks.reduce((a,r)=>[a[0]+r.trials,a[1]+r.distinct_new_positions,a[2]+r.admissible],[0,0,0]);
if(new Set(rows.map(r=>r.id)).size!==470||rows.length!==470||String(counts)!=="264826,165846,4947")throw Error("aggregate mismatch");
console.log(JSON.stringify({patterns:rows.length,raw_trials:counts[0],distinct_nonbase_positions:counts[1],admissible_positions:counts[2]}));

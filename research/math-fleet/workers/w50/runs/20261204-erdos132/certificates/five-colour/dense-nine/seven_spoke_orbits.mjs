/** Certify the orbit reduction on every one of the 5^7 words for the two ordinary heptads. */
import fs from 'node:fs';
import crypto from 'node:crypto';
import {fourColourSix} from './check_dense_nine.mjs';
function rootSymmetries(template){
 const n=template.n,positions=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)positions.push([i,j]);
 const index=(a,b)=>positions.findIndex(([i,j])=>i===Math.min(a,b)&&j===Math.max(a,b));
 const result=[];
 function visit(p){if(p.length<n){for(let i=0;i<n;i++)if(!p.includes(i))visit([...p,i]);return;}
  const rel=[-1,-1,-1],used=new Set;
  for(let i=0;i<positions.length;i++){const [a,b]=positions[i],src=+template.w[i],dst=+template.w[index(p[a],p[b])];
    if(rel[src]>=0){if(rel[src]!==dst)return;}
    else {if(used.has(dst))return;rel[src]=dst;used.add(dst);}}
  function rest(){let i=rel.indexOf(-1);if(i<0){for(const rare of [[3,4],[4,3]])result.push({p:[...p],col:[...rel,...rare]});return;}
   for(let c=0;c<3;c++)if(!used.has(c)){used.add(c);rel[i]=c;rest();rel[i]=-1;used.delete(c);}
  }rest();
 }
 visit([]);return result;
}
function spokeOrbits(template,group){
 const n=template.n,N=5**n,seen=new Uint8Array(N),orbits=[];
 for(let v=0;v<N;v++){if(seen[v])continue;let x=v;const w=[];for(let j=0;j<n;j++){w.push(x%5);x=Math.floor(x/5);}
   const transformed=new Map;
   group.forEach(({p,col},j)=>{let t=0;for(let i=0;i<n;i++)t+=col[w[i]]*5**p[i];
    if(!transformed.has(t))transformed.set(t,j);
   });
   if(Math.min(...transformed.keys())!==v)throw Error('incomplete permutation group');
   for(const i of transformed.keys()){if(seen[i])throw Error('overlapping orbits');seen[i]=1;}
   orbits.push({code:v,charts:[...transformed]});
 }
 return orbits;
}

function sevenWitnesses(t,orbits,bank){
 const e=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)e.push([i,j]);
 const g=Array.from({length:8},()=>Array(8).fill(-1)),h=[0,0,0];for(let i=0;i<e.length;i++){const [a,b]=e[i],c=+t.w[i];g[a][b]=g[b][a]=c;h[c]++;}
 const five=[];for(let m=0;m<128;m++){let s=[];for(let j=0;j<7;j++)if(m>>j&1)s.push(j);if(s.length===5)five.push([...s,7]);}
 const results=[];
 for(const o of orbits){let u=o.code,marks=0,cs=[...h];for(let j=0;j<7;j++){const c=u%5;u=Math.floor(u/5);g[j][7]=g[7][j]=c;if(c<3)cs[c]++;else marks++;}
   let witness=null;
   if(!marks)witness=['ordinary'];
   else if(marks>5)witness=['remaining_marks'];
   else if(cs.reduce((s,v)=>s+Math.max(0,10-v),0)>8)witness=['remaining_quota'];
   if(!witness)outer:for(let a=0;a<8;a++)for(let b=a+1;b<8;b++){let buckets=Array.from({length:25},()=>[]);
     for(let j=0;j<8;j++)if(j!==a&&j!==b){const dest=buckets[5*g[a][j]+g[b][j]];dest.push(j);if(dest.length===3){witness=['circle',a,b,...dest];break outer;}}
   }
   if(!witness)for(const sites of five){let seen=[-1,-1,-1,-1,-1],used=0,key=0;for(let a=0;a<6;a++)for(let b=a+1;b<6;b++){const c=g[sites[a]][sites[b]];if(seen[c]<0)seen[c]=used++;key=4*key+seen[c];}if(used<=4&&!bank.has(key)){witness=['six',key,...sites];break;}}
   results.push({word:o.code,orbit_size:o.charts.length,witness:witness??['viable']});
 }
 return results;
}

const [catalogue,out]=process.argv.slice(2),raw=fs.readFileSync(catalogue);
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
if(sha(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const models=raw.toString().trim().split(/\r?\n/).map(l=>{const [id,flag,n,w]=l.split(' ');return{id:+id,flag,n:+n,w};}).filter(r=>r.flag==='K');
const bank=fourColourSix(models.filter(r=>r.n===6));
fs.mkdirSync(out,{recursive:true});
for(const template of models.filter(r=>r.n===7&&!r.w.includes('3'))){
 const group=rootSymmetries(template),orbits=spokeOrbits(template,group);
 const representatives=sevenWitnesses(template,orbits,bank);
 if(orbits.reduce((n,r)=>n+r.charts.length,0)!==78125)throw Error('incomplete orbit partition');
 const viable=representatives.filter(r=>r.witness[0]==='viable');
 if((template.id===5471&&viable.length!==5)||(template.id===5483&&viable.length!==0))throw Error('wrong viable orbits');
 const files={group,representatives,charts:orbits};
 for(const [name,d] of Object.entries(files)){const src=JSON.stringify(d)+'\n';
 const dst=out+'/'+template.id+'-'+name+'.json';fs.writeFileSync(dst,src);console.log(sha(src),dst);}
}

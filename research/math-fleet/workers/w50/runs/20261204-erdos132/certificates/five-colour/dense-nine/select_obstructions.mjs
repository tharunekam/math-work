import fs from 'node:fs';
import crypto from 'node:crypto';
function coverMinima(inputs, minima) {
 const pairs=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)pairs.push([a,b]);
 const idx=(a,b)=>pairs.findIndex(([u,v])=>u===Math.min(a,b)&&v===Math.max(a,b));
 const acts=[];
 function chart(p){if(p.length===6){acts.push(pairs.map(([a,b])=>idx(p[a],p[b])));return;}
  for(let a=0;a<6;a++)if(!p.includes(a))chart([...p,a]);}
 chart([]);
 const unpack=(mask,code)=>{let word=new Int8Array(15).fill(-1);for(let e=14;e>=0;e--)if(mask>>e&1){word[e]=code&3;code>>>=2;}return word;};
 const rows=[],masks=[];
 for(const [m,ws] of Object.entries(inputs))for(const w of ws){masks.push([+m,w]);rows.push(unpack(+m,w));}
 const pos=(i,j)=>i*15+j;
 const both=[],apart=[],present=[];
 for(let i=0;i<15;i++){
   let A=0n;for(let j=0;j<rows.length;j++)if(rows[j][i]>=0)A|=1n<<BigInt(j);present[i]=A;
   for(let j=0;j<15;j++){
     let E=0n,N=0n;for(let t=0;t<rows.length;t++)if(rows[t][i]>=0&&rows[t][j]>=0){if(rows[t][i]===rows[t][j])E|=1n<<BigInt(t);else N|=1n<<BigInt(t);}
     both[pos(i,j)]=E;apart[pos(i,j)]=N;
   }
 }
 const inverse=rows.map(()=>[]),ruleIDs=[],cover=[];
 for(const [m,ws] of Object.entries(minima))for(const w of ws){
   const words=unpack(+m,w),reps=[],equal=[],diff=[];
   for(let i=0;i<words.length;i++){if(words[i]<0)continue;let old=reps[words[i]];if(old!==undefined)equal.push([old,i]);else reps[words[i]]=i;}
   for(let i=0;i<reps.length;i++)for(let j=i+1;j<reps.length;j++)diff.push([reps[i],reps[j]]);
   let union=0n;
   for(const a of acts){
     let v=present[a[reps[0]]];
     for(const [i,j] of equal){v&=both[pos(a[i],a[j])];if(!v)break;}
     if(!v)continue;
     for(const [i,j] of diff){v&=apart[pos(a[i],a[j])];if(!v)break;}
     union|=v;
   }
   const hit=[],code=union.toString(16);
   for(let end=code.length,chunk=0;end>0;end-=8,chunk++){
     let bits=parseInt(code.slice(Math.max(0,end-8),end),16)>>>0;
     while(bits){let id=32*chunk+(31-Math.clz32(bits&-bits));hit.push(id);bits=(bits&(bits-1))>>>0;}
   }
   if(!hit.length)throw Error('minimized row has no witness');
   const rule=ruleIDs.length;
   for(const id of hit)inverse[id].push(rule);
   ruleIDs.push([+m,w]);cover.push(hit);
 }
 if(inverse.some(c=>!c.length))throw Error('incomplete coverage');
 const scores=cover.map(h=>h.length),assigned=new Int32Array(rows.length).fill(-1),selected=[];
 let remaining=rows.length;
 while(remaining){
   let best=0;for(let i=1;i<scores.length;i++)if(scores[i]>scores[best])best=i;
   if(!scores[best])throw Error('uncovered rows');
   selected.push(best);
   for(const id of cover[best])if(assigned[id]<0){
      assigned[id]=best;remaining--;for(const j of inverse[id])scores[j]--;
   }
 }
 return {bank:selected.map(i=>ruleIDs[i]),lifts:masks.map(([m,w],j)=>[m,w,...ruleIDs[assigned[j]]]),total_incidence:scores.length&&cover.reduce((s,a)=>s+a.length,0),initial_inputs:rows.length,candidate_minima:ruleIDs.length};
}
function containmentWitnesses(lifts){
 const pairs=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)pairs.push([i,j]);
 const idx=(i,j)=>pairs.findIndex(([a,b])=>a===Math.min(i,j)&&b===Math.max(i,j));
 const charts=[];
 function visit(p){
   if(p.length===6){charts.push({p,edge:pairs.map(([a,b])=>idx(p[a],p[b])),encoded:p.reduce((a,x,i)=>a+x*6**i,0)});return;}
   for(let x=0;x<6;x++)if(!p.includes(x))visit([...p,x]);
 }
 visit([]);
 function expand(m,code){const r=new Int8Array(15).fill(-1);for(let i=14;i>=0;i--)if(m>>i&1){r[i]=code&3;code>>>=2;}return r;}
 return lifts.map(([observed,obsCode,small,smallCode])=>{
   const old=expand(observed,obsCode), obs=expand(small,smallCode);
   for(const {p,edge,encoded} of charts){
     const palette=new Int8Array(4).fill(-1),chosen=new Uint8Array(4);let ok=true;
     for(let i=0;i<15;i++){
       if(obs[i]<0)continue;
       const a=obs[i],b=old[edge[i]];
       if(b<0){ok=false;break;}
       if(palette[a]<0){
          if(chosen[b]){ok=false;break;}
          palette[a]=b;chosen[b]=1;
       }else if(palette[a]!==b){ok=false;break;}
     }
     if(!ok)continue;
     for(let a=0;a<4;a++)if(palette[a]<0){
       let b=0;while(chosen[b])b++;
       palette[a]=b;chosen[b]=1;
     }
     if(new Set(p).size!==6||new Set(palette).size!==4)throw Error('noninjective witness');
     for(let i=0;i<15;i++)if(obs[i]>=0&&palette[obs[i]]!==old[edge[i]])throw Error('invalid partial embedding');
     return [observed,obsCode,small,smallCode,encoded,palette.reduce((acc,x,i)=>acc+x*4**i,0)];
   }
   throw Error('failed to witness covered row');
 });
}
const [liftFile,bankFile,out]=process.argv.slice(2);
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
const source=fs.readFileSync(liftFile),candidate=fs.readFileSync(bankFile);
if(sha(source)!=='a64bf3bd50407c2ad0f56b7f4a96ca01bd41f79d85cd25365d07c95254e61be9'||sha(candidate)!=='e3c5090c3dc2f50be9155aa0b3a701d374da61bc14749d01c8e04a1c6cb326d9')throw Error('minimization inputs differ');
const inputs={};for(const [m,w] of JSON.parse(source))(inputs[m]??=[]).push(w);
const retained=coverMinima(inputs,JSON.parse(candidate));
const lifts=containmentWitnesses(retained.lifts);
if(retained.bank.length!==556||retained.total_incidence!==262917||lifts.length!==13406)throw Error('incomplete obstruction cover');
fs.mkdirSync(out,{recursive:true});
for(const [name,value] of Object.entries({'selected-obstructions.json':retained.bank,'obstruction-embedding-witnesses.json':lifts})){
 const txt=JSON.stringify(value)+'\n';fs.writeFileSync(out+'/'+name,txt);console.log(sha(txt),name);
}

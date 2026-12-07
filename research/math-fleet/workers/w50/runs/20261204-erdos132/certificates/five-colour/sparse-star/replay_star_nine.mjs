import fs from 'node:fs';
import crypto from 'node:crypto';
import path from 'node:path';

function starProofInventory(raw, chosen) {
 const rows=raw.trim().split(/\r?\n/).map(row=>row.trim().split(/\s+/)).map(([id,t,k,w])=>({id:+id,t,n:+k,w}));
 const bySize=[new Map(),new Map(),new Map(),new Map(),new Map(),new Map(),new Map()];
 function pairs(n){let a=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)a.push([i,j]);return a;}
 function graph(w,n){let g=Array.from({length:9},()=>new Int8Array(9).fill(-1));let at=0;for(let [i,j] of pairs(n))g[i][j]=g[j][i]=+w[at++];return g;}
 function perms(a,f,pos=0){if(pos===a.length){f(a);return;}for(let j=pos;j<a.length;j++){[a[pos],a[j]]=[a[j],a[pos]];perms(a,f,pos+1);[a[pos],a[j]]=[a[j],a[pos]];}}
 function entry(g,v){let names=[-1,-1,-1,-1,-1],count=0,code=0;
  for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){const c=g[v[i]][v[j]];if(names[c]===-1)names[c]=count++;if(count===5)return null;code=4*code+names[c];}return{code,names};}
 const inputs=rows.filter(t=>chosen.includes(t.id));if(inputs.length!==chosen.length||inputs.some(t=>t.t!=='F'))throw Error('obstruction source');
 for(const f of inputs){const g=graph(f.w,f.n);perms(Array.from({length:f.n},(_,i)=>i),p=>{let z=entry(g,p);if(!bySize[f.n].has(z.code))bySize[f.n].set(z.code,{id:f.id,n:f.n,names:z.names,perm:[...p]});});}
 let subs=[];for(let mask=1;mask<256;mask++){let v=Array.from({length:8},(_,i)=>i).filter(i=>mask>>i&1);v.push(8);if(v.length===5||v.length===6)subs.push(v);}subs.sort((a,b)=>a.length-b.length);
 const all=[];const totals=[];const cases=[];
 for(const root of rows.filter(r=>r.t==='K'&&r.n===8)){let g=graph(root.w,8),h=[0,0,0,0],rootTotals={id:root.id,total:0,circles:0,obstructions:0,byMarked:[0,0,0,0]};for(const c of root.w)h[+c]++;
  function circle(){for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){let first=new Int8Array(25).fill(-1),second=new Int8Array(25).fill(-1);for(let v=0;v<9;v++)if(v!==i&&v!==j){let col=5*g[i][v]+g[j][v];if(first[col]===-1)first[col]=v;else if(second[col]===-1)second[col]=v;else return [i,j,first[col],second[col],v];}}return null;}
  for(let word=0;word<390625;word++){let q=word,hist=[...h,0];for(let i=0;i<8;i++){let c=q%5;q=Math.floor(q/5);g[i][8]=g[8][i]=c;hist[c]++;}
   const marked=hist[4];if(marked<1||marked>3||hist.slice(0,4).some(x=>x<marked)||hist.slice(0,4).filter(x=>x>=10).length<3)continue;
   rootTotals.total++;rootTotals.byMarked[marked]++;
   const cir=circle();if(cir){const[a,b,i,j,k]=cir;if(new Set(cir).size!==5||g[a][i]!==g[a][j]||g[a][i]!==g[a][k]||g[b][i]!==g[b][j]||g[b][i]!==g[b][k])throw Error('invalid circle');
    cases.push([root.id,word,0,...cir]);rootTotals.circles++;continue;}
   let witness=null;for(let v of subs){let obs=entry(g,v);if(!obs)continue;let f=bySize[v.length].get(obs.code);if(f===undefined)continue;
    let sites=Array(v.length);for(let i=0;i<v.length;i++)sites[f.perm[i]]=v[i];const palette=Array.from({length:4},(_,c)=>f.names[c]===-1?-1:obs.names.indexOf(f.names[c]));for(let c=0;c<4;c++)if(palette[c]===-1)palette[c]=[0,1,2,3,4].find(a=>!palette.includes(a));
    const source=inputs.find(r=>r.id===f.id);if(new Set(sites).size!==v.length||new Set(palette).size!==4||sites.some(t=>t<0||t>=9))throw Error('embedding not injective');
    const eq=pairs(v.length).every(([i,j],ix)=>g[sites[i]][sites[j]]===palette[+source.w[ix]]);if(!eq)throw Error('induced edge mismatch');
    witness=[f.id,...sites,...palette];break;
   }
   if(!witness)throw Error('uncovered '+root.id+' '+word);cases.push([root.id,word,...witness]);rootTotals.obstructions++;
  }totals.push(rootTotals);
 }
 if(totals.length!==14||cases.length!==16800)throw Error('unexpected row cardinality');
 return {cases,totals,obstructionIds:chosen,rawCandidates:14*390625};
}

function starCubes(cases,primary){
 const byId=new Map(primary.trim().split('\n').map(l=>{let [id,_,n,w]=l.split(' ');return[+id,{n:+n,w}];}));let byRoot=new Map();for(let r of cases){let [root,row,f,...cert]=r;let t=byRoot.get(root);if(!t)byRoot.set(root,t=new Map());let mask=0;if(f===0){let [a,b,...points]=cert;for(let c of [a,b])for(let v of points){if(c===8)mask|=1<<v;else if(v===8)mask|=1<<c;}}else{let sites=cert.slice(0,byId.get(f).n);if(!sites.includes(8))throw Error('not apex');for(let i of sites)if(i!==8)mask|=1<<i;}let values=0,next=row;for(let i=0;i<8;i++){if(mask>>i&1)values+=next%5*5**i;next=Math.floor(next/5);}let key=mask+':'+values;if(!t.has(key))t.set(key,{mask,values,witness:[f,...cert]});}
 const all=[];for(let [id,bank] of byRoot){let rows=cases.filter(x=>x[0]===id).map(x=>x[1]),idx=new Map(rows.map((x,i)=>[x,i]));let cubes=[...bank.values()].map(c=>{let matches=[];function expand(i,x){if(i===8){if(idx.has(x))matches.push(idx.get(x));return;}if(c.mask>>i&1)expand(i+1,x);else for(let v=0;v<5;v++)expand(i+1,x+5**i*v);}expand(0,c.values);return{...c,matches};});const selected=[],covered=new Uint8Array(rows.length);let count=0;while(count<rows.length){let pick=0,best=-1;for(let i=0;i<cubes.length;i++){let k=0;for(let r of cubes[i].matches)k+=1-covered[r];if(k>best){best=k;pick=i;}}if(best<=0)throw Error('witness gap');let {mask,values,witness,matches}=cubes[pick];selected.push({mask,values,witness,firstCovered:best});for(let r of matches)covered[r]=1;count+=best;cubes.splice(pick,1);}all.push({id,total:rows.length,sourceCubes:bank.size,selected});}
 return all;
}

function quotaTree(cubes,src,orderMode){
 const models=src.trim().split('\n').map(z=>z.split(' ')).filter(z=>z[1]==='K'&&z[2]==='8');const docs=[];
 for(let [root,_,n,word] of models){let h0=[0,0,0,0,0];for(const c of word)h0[+c]++;
  let bank=(cubes.find(r=>r.id===+root)?.selected||[]).map(c=>({...c,cells:Array.from({length:8},(_,i)=>Math.floor(c.values/5**i)%5)})),stats={mass:0,hit:0,branch:0,max:0},table=[];
  function can(h,remaining){for(let m=Math.max(1,h[4]);m<=3;m++)for(let l=0;l<4;l++){let d=m-h[4];for(let c=0;c<4;c++)d+=Math.max(0,(c===l?m:10)-h[c]);if(d<=remaining)return true;}return false;}
  const mem=new Map();function node(content){let k=content.join();if(!mem.has(k)){mem.set(k,table.length);table.push(content);}return mem.get(k);}
  function walk(mask,depth,live,h){stats.max=Math.max(stats.max,depth);if(!can(h,8-depth)){stats.mass++;return node([0]);}
   for(let z of live)if((mask&bank[z].mask)===bank[z].mask){stats.hit++;return node([1,z]);}
   if(depth===8)throw Error('uncovered exact row');let j0=-1,score=-1;
   for(let j=0;j<8;j++)if(!(mask>>j&1)){let q=0;if(orderMode==='weighted')for(let c of live)if(bank[c].mask>>j&1){let d=0;for(let i=0;i<8;i++)if(!(mask>>i&1)&&(bank[c].mask>>i&1))d++;q+=12/d;}if(q>score){score=q;j0=j;}}
   stats.branch++;let a=[];for(let d=0;d<5;d++){h[d]++;let next=live.filter(z=>!(bank[z].mask>>j0&1)||bank[z].cells[j0]===d);a.push(walk(mask|(1<<j0),depth+1,next,h));h[d]--;}return node([2,j0,...a]);}
  let rootNode=walk(0,0,bank.map((_,i)=>i),h0);docs.push({root:+root,rootNode,nodes:table.length,stats,table});}
 return docs;
}

const raw=fs.readFileSync(process.argv[2],'utf8');
const primary=crypto.createHash('sha256').update(raw).digest('hex');
if(primary!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e') throw new Error('primary catalogue digest mismatch');
const target=process.argv[3];fs.mkdirSync(target,{recursive:true});
const evidence=starProofInventory(raw,[62,69,85,87,95,98,143,144,145,158,182,218,223,231,234,235,240,252,552,3994]);
const covers=starCubes(evidence.cases,raw);
const dags=quotaTree(covers,raw,'weighted');
const serial=x=>JSON.stringify(x)+'\n';
const hashes={};
for(const [name,payload] of [['rooted-cases.json',evidence.cases],['obstruction-cubes.json',covers],['quota-dag.json',dags]]){
 const data=serial(payload);hashes[name]=crypto.createHash('sha256').update(data).digest('hex');fs.writeFileSync(path.join(target,name),data);
}
console.log(JSON.stringify({source_sha256:primary,rawRows:evidence.rawCandidates,eligible:evidence.cases.length,cubes:covers.reduce((s,c)=>s+c.selected.length,0),counts:evidence.totals,hashes},null,2));

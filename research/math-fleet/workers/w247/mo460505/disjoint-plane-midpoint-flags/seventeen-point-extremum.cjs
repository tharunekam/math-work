'use strict';
const assert = require('node:assert/strict');
const { models } = require('./pasch-cone-fillings.cjs');
const { localMaxima, partitionsAtRay } = require('./fifteen-point-extremum.cjs');

// Enumerate weighted pair partitions on the six full and four singleton rays.
// Track the parity of the unused pairs at each full label to prune the deficit.
function templateSearch(g,large,onHit){
const pop=n=>n.toString(2).replace(/0/g,'').length;
const bit=k=>1n<<BigInt(k), pairs=[],ix=Array.from({length:10},()=>Array(10));
for(let i=0;i<10;i++)for(let j=0;j<i;j++){ix[i][j]=ix[j][i]=pairs.length;pairs.push([i,j]);}
let groups=[],by=pairs.map(()=>[]);let largeObj;
for(let mask=1;mask<1024;mask++){
 let labels=Array.from({length:10},(_,i)=>i).filter(i=>mask&1<<i), f=pop(mask&63),s=labels.length-f,score=g[f+','+s];
 if(labels.length<2||score===undefined||s>4)continue;
 let G=0n,edges=[];for(const[i,a]of labels.entries())for(const b of labels.slice(0,i)){let e=ix[a][b];G|=bit(e);edges.push(e);}
 let d=2*(f*(f-1)/2+f*s)-3*score,odd=labels.length%2?0:mask&63;
 let o={mask,f,s,G,edges,d,odd,score};
 if(s>=3){if(large&&f===large[0]&&s===large[1]&&!largeObj)largeObj=o;continue;}
 groups.push(o);for(const e of edges)by[e].push(o);
}
for(const a of by) a.sort((x,y)=>x.d-y.d||y.score-x.score||x.mask-y.mask);
let nodes=0,hits=0,dist={};
function search(R,odd,budget,S){
 nodes++;
 if(!R){hits++;const key=S.filter(o=>o.score>0).map(o=>o.f+','+o.s).sort().join(';');dist[key]=(dist[key]??0)+1;if(onHit)onHit(S,budget);return;}
 if(pop(odd)>2*budget)return;
 let best=null;
 for(let e=0;e<45;e++)if(R&bit(e)){
  const cs=by[e].filter(o=>o.d<=budget&&(o.G&R)===o.G&&pop(odd^o.odd)<=2*(budget-o.d));
  if(!cs.length)return;
  if(!best||cs.length<best.length){best=cs;if(cs.length===1)break;}
 }
 for(const o of best){S.push(o);search(R^o.G,odd^o.odd,budget-o.d,S);S.pop();}
}
const R=(1n<<45n)-1n,odd=63;
if(large){if(!largeObj)throw Error('invalid');search(R^largeObj.G,odd^largeObj.odd,3-largeObj.d,[largeObj]);}else search(R,odd,3,[]);
return {nodes,hits,dist};}

// Relabel the six full rays and four singletons independently. The one
// potential block with at least three singletons is fixed setwise.
function orbits(g){
 const perms=A=>A.length?A.flatMap((x,i)=>perms(A.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]],P=perms([0,1,2,3,4,5]).flatMap(f=>perms([6,7,8,9]).map(s=>[...f,...s]));
 let out=[];
 const map=(m,p)=>{let n=0;for(let i=0;i<10;i++)if(m&1<<i)n|=1<<p[i];return n};
 for(const large of [null,[0,3],[0,4],[1,3],[1,4],[2,3]]){
  const seen=new Set;let inds={};
  templateSearch(g,large,(S,budget)=>{
   const masks=S.map(o=>o.mask).sort((a,b)=>a-b),k=masks.join(',');if(seen.has(k))return;
   const first=S[0].mask,sym=large?P.filter(p=>map(first,p)===first):P,reps=new Set;
   for(const p of sym){const key=masks.map(m=>map(m,p)).sort((a,b)=>a-b).join(',');reps.add(key);seen.add(key);}
   out.push({large,masks,budget,count:reps.size}); }); 
 }
 return out;}

// Extract genuine local line tables from the two possible plane systems.
// Every permitted endpoint relabeling is included.
function localTables(models,g,representatives){
const out={},types=new Set;
for(const rep of representatives)for(const m of rep.masks){const f=pop(m&63),s=pop(m>>6);types.add(f+','+s);}
function pop(x){return x.toString(2).replace(/0/g,'').length}
function perm(A){return A.length?A.flatMap((x,i)=>perm(A.filter((u,j)=>i!==j)).map(q=>[x,...q])):[[]];}
for(const m of models)for(let r=0;r<13;r++)for(let mask=1;mask<8192;mask++)if(mask&1<<r&&pop(mask)<=8){
 const A=Array.from({length:13},(_,i)=>i).filter(i=>i!==r&&mask&1<<i);
 const full=A.filter(x=>mask&1<<m.op[r][x]&&x<m.op[r][x]).map(x=>[x,m.op[r][x]]),single=A.filter(x=>!(mask&1<<m.op[r][x]));
 const f=full.length,s=single.length,k=f+','+s;if(!types.has(k))continue;
 const L=m.lines.filter(l=>!l.includes(r)&&l.every(x=>mask&1<<x)),n=L.length;if(n<g[k]-1)continue;
 const table=(out[k]??=new Map);for(const F of perm(full))for(const Y of perm(single))for(let bits=0;bits<1<<f;bits++){
  const pts=F.flatMap(([a,b],i)=>bits&1<<i?[b,a]:[a,b]).concat(Y);
  const R=L.map(l=>l.map(x=>pts.indexOf(x)).sort((a,b)=>a-b)).sort((a,b)=>a.join('').localeCompare(b.join(''))),key=R.map(l=>l.join('')).join('/');table.set(key,R);
 }
}return Object.fromEntries(Object.entries(out).map(([k,rows])=>[k,[...rows.values()]]));}

// Allocate the local line counts subject to the degree interval 5..6 at
// a singleton and 10..12 at the two ends of a full ray together.
function checkType(rep,loc,g){
const pop=n=>n.toString(2).replace(/0/g,'').length;
const items=rep.masks.map(m=>{const f=pop(m&63),s=pop(m>>6),k=f+','+s,a=Array.from({length:10},(_,i)=>i).filter(i=>m&1<<i),pts=a.flatMap(i=>i<6?[i,i]:[i]),max=g[k];let out=new Map;
 for(const L of loc[k]){const delta=Array(10).fill(0);for(const l of L)for(const j of l)delta[pts[j]]++;const loss=max-L.length;if(loss>rep.budget/3)continue;const k=delta.join('')+'-'+loss,v=out.get(k);if(v)v.rows.push(L);else out.set(k,{delta,loss,rows:[L]});}return{m,a,opts:[...out.values()]};}).filter(x=>x.opts.some(z=>z.rows.some(L=>L.length)));items.sort((a,b)=>a.opts.length-b.opts.length);let configs=[];
 function rec(i,cost,d,out){if(i===items.length){if(cost===rep.budget/3&&d.every((x,h)=>x>=(h<6?10:5)))configs.push(out);return;}
 const t=items[i];for(let j=0;j<t.opts.length;j++){const v=t.opts[j],dd=d.map((x,k)=>x+v.delta[k]);if(cost+v.loss>rep.budget/3||dd.some((x,h)=>x>(h<6?12:6)))continue;rec(i+1,cost+v.loss,dd,[...out,j]);}}
 rec(0,0,[2,2,2,2,2,2,0,0,0,0],[]);return{items,configs};}

// Fix endpoint switches on a forest of saturated two-full, one-singleton
// blocks. At each branch prune excessive degrees and triples whose closure
// already gives nine marked points inside a single plane.
function physical(c,ci){
const {configs,items}=c,list=items.map((t,i)=>{
const a=t.a,pts=a.flatMap(j=>j<6?[2*j,2*j+1]:[j+6]),coverage=t.opts[configs[ci][i]];
return {a,rows:coverage.rows.map(L=>L.map(l=>l.map(x=>pts[x]))),f:a.filter(j=>j<6).length};});
const P=[0,1,2,3,4,5],root=i=>P[i]===i?i:root(P[i]);
for(const job of list)if(job.f===2&&job.a.length===3&&job.rows.length===2&&job.rows[0].length===2){
 const [a,b]=job.a;if(root(a)!==root(b)){job.rows=job.rows.slice(0,1);P[root(a)]=root(b);}
}
list.sort((a,b)=>a.rows.length-b.rows.length||b.rows[0].length-a.rows[0].length);
let nodes=0,total=0,surv=0;const reasons={};
const prob=Array.from({length:17},()=>new Int32Array(17)),deg=new Uint8Array(17),lines=[];
function sv(L,mode){for(const[a,b,c]of L){deg[a]+=mode;deg[b]+=mode;deg[c]+=mode;prob[a][b]=prob[b][a]=mode>0?1<<c:0;prob[a][c]=prob[c][a]=mode>0?1<<b:0;prob[b][c]=prob[c][b]=mode>0?1<<a:0;if(mode>0)lines.push((1<<a)|(1<<b)|(1<<c));else lines.pop();}}
sv(Array.from({length:6},(_,i)=>[2*i,2*i+1,16]),1);
function clash(){
 if(deg.some(x=>x>6))return 1;
 for(const L of lines)for(let out=131071^L;out;out&=out-1){
 let seen=0,pending=L|(out&-out),count=0;
 while(pending){let bit=pending&-pending,i=31-Math.clz32(bit);pending^=bit;if(++count===9)return 2;
 for(let j=seen;j;j&=j-1)pending|=prob[i][31-Math.clz32(j&-j)]&~(seen|bit);seen|=bit;}
 }return 0;
}
const branch=Array(list.length+1).fill(1);for(let i=list.length-1;i>=0;i--)branch[i]=branch[i+1]*list[i].rows.length;
function dfs(i){
 nodes++;let e=0;if(i&&((i===list.length)||list[i].rows.length>1))e=clash();
 if(e){reasons[e]=(reasons[e]??0)+branch[i];return;}
 if(i===list.length){total++;if(deg.every(x=>x>=5))surv++;return;}
 for(const L of list[i].rows){sv(L,1);dfs(i+1);sv(L,-1);}
}dfs(0);return{full:branch[0],nodes,total,surv,reasons};}

function verifyLocalSecondMoment() {
  const maxima=Array(9).fill(-Infinity);
  for(const model of models) for(let mask=0;mask<8192;mask++) {
    const points=Array.from({length:13},(_,i)=>i).filter(i=>mask&(1<<i));
    const h=points.length;
    if(h>8) continue;
    const lines=model.lines.filter(line=>line.every(i=>mask&(1<<i)));
    let twicePairs=0;
    for(const p of points) {
      const degree=lines.filter(line=>line.includes(p)).length;
      twicePairs+=degree*(degree-1);
    }
    maxima[h]=Math.max(maxima[h],twicePairs-(h-2)*(h-3));
  }
  assert.deepEqual(maxima,[-6,-2,0,0,-2,-4,0,0,-2]);
  return maxima;
}

function verify() {
  const g = localMaxima();
  const max7 = partitionsAtRay(7,g,17).value;
  const max8 = partitionsAtRay(8,g,17).value;
  assert.deepEqual([max7,max8],[23,16]);
  const representatives = orbits(g);
  assert.equal(representatives.length,9);
  const tables = localTables(models,g,representatives);
  const results = representatives.map(rep => {
    const degreeOptions = checkType(rep,tables,g);
    const summary = { rootedOrbit:rep.count, degreeOptions:degreeOptions.configs.length, normalizedTables:0, excessiveDegree:0, nineInOnePlane:0, survivors:0 };
    for(let j=0;j<degreeOptions.configs.length;j++) {
      const x=physical(degreeOptions,j);
      summary.normalizedTables+=x.full;
      summary.excessiveDegree+=x.reasons[1]||0;
      summary.nineInOnePlane+=x.reasons[2]||0;
      summary.survivors+=x.surv;
    }
    assert.equal(summary.normalizedTables,summary.excessiveDegree+summary.nineInOnePlane);
    return summary;
  });
  assert.deepEqual(results.map(r=>r.degreeOptions),[54,0,0,0,0,1,86,0,0]);
  assert.equal(results.reduce((s,r)=>s+r.normalizedTables,0),5505024);
  assert.equal(results.reduce((s,r)=>s+r.survivors,0),0);
  return {localSecondMoment:verifyLocalSecondMoment(),degreeSevenAndEight:[max7,max8],results,maximumWithoutCompletePlane:30};
}
if(require.main===module)console.log(JSON.stringify(verify(),null,2));
module.exports={verify};

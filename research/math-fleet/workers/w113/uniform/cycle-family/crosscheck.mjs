import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';

function verifySymmetry(masks) {
  const vertices = [...Array(13).keys()];
  function colors(anchors) {
    let col = vertices.map(i => anchors.includes(i) ? 32+anchors.indexOf(i) : vertices.filter(j => masks[i]>>j&1).length);
    while (true) {
      const signature=vertices.map(i=>JSON.stringify([col[i],vertices.filter(j=>masks[i]>>j&1).map(j=>col[j]).sort((a,b)=>a-b)]));
      const labels=[...new Set(signature)].sort();
      const next=signature.map(sig=>labels.indexOf(sig));
      if(new Set(next).size===new Set(col).size)return next;
      col=next;
    }
  }
  function tuples(k, prefix, callback) {
    if(!k){callback(prefix);return;}
    for(const v of vertices)if(!prefix.includes(v))tuples(k-1,[...prefix,v],callback);
  }
  let anchors;
  for(let k=0;k<=3&&!anchors;k++)tuples(k,[],tuple=>{
    if(!anchors&&new Set(colors(tuple)).size===13)anchors=tuple;
  });
  if(!anchors)throw Error("small determining tuple unavailable");
  const ref=colors(anchors), result=[];let imagesTried=0;
  tuples(anchors.length,[],tuple=>{
    imagesTried++;
    const col=colors(tuple);
    if(new Set(col).size!==13)return;
    const p=ref.map(color=>col.indexOf(color));
    if(anchors.some((i,k)=>p[i]!==tuple[k]))return;
    if(vertices.every(i=>vertices.every(j=>((masks[i]>>j)&1)===((masks[p[i]]>>p[j])&1))))result.push(p);
  });
  result.sort((a,b)=>{for(let i=0;i<13;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
  return {anchors,imagesTried,group:result};
}

function classifyCheckedGraph(masks) {
  const V=[...Array(13).keys()], all=(1<<13)-1, indices=Array.from({length:1<<13},(_,m)=>V.filter(i=>m>>i&1));
  const dot=(r,m)=>indices[m].reduce((s,i)=>s+r[i],0);
  const independent=indices.map((x,m)=>x.every(i=>!(m&masks[i]))?m:-1).filter(i=>i>=0);
  const indep=new Set(independent);
  const maximal=independent.filter(m=>V.every(i=>m>>i&1 || !indep.has(m|(1<<i))));
  const rows=[...V.map(i=>V.map(j=>+(j===i))),...maximal.map(m=>V.map(i=>2-5*((m>>i)&1))),
    ...[[5,6],[5,8],[8,9]].map(([a,b])=>V.map(i=>+(i===a)- +(i===b))),
    V.map(i=>i<5?-1:1),...[[0,1],[0,4],[1,2],[2,3],[3,4]].map(([a,b])=>V.map(i=>i===a||i===b?-39:11))];
  const strict=rows.map((_,i)=>i===4 || (13<=i && i<34)), uniformSlacks=rows.map(r=>dot(r,all));
  if(!uniformSlacks.every((s,i)=>strict[i]?s>0:s>=0))throw Error('uniform row');
  function E(x,y){return V.reduce((a,i)=>a+x[i]*indices[masks[i]].reduce((b,j)=>b+y[j],0),0)}
  function weight(full,p){return V.map(i=>2*((full>>i)&1)+ +(i===p))}
  const uniform=[];
  for(let m=0;m<=all;m++)if(indices[m].length===6)for(const p of V)if(!(m>>p&1)){
    const x=weight(m,p),e=E(x,x);
    if(e<24)throw Error('uniform minimum');
    if(e===24)uniform.push(x);
  }
  const accepted=[], cycles=[];
  const histogram={};
  let subsets=0;
  for(let m=0;m<=all;m++){
    const support=indices[m];
    if(support.length!==5)continue;
    subsets++;
    if(!support.every(i=>indices[m&masks[i]].length===2))continue;
    const numerators=rows.map(r=>dot(r,m)), failed=numerators.flatMap((s,i)=>s<0?[i]:[]);
    for(const i of failed)histogram[i]=(histogram[i]||0)+1;
    const intersections=independent.map(j=>indices[m&j].length);
    if(Math.max(...intersections)!==2)throw Error('boundary independent number');
    const mixedFull=support.reduce((s,i)=>s+indices[masks[i]].length,0);
    if(25*2<=4*5 || 25*mixedFull<=4*65 || 25*56<=4*169)throw Error('ordered energy');
    cycles.push({mask:m,support,failed});
    if(failed.length)continue;
    let w=null;
    for(const a of support)for(const b of support)if(a<b)for(const p of support)if(p!==a&&p!==b){
      const s=weight((1<<a)|(1<<b),p);
      if(E(s,s)!==4)continue;
      for(const u of uniform){const q=E(s,u);if(!w||q<w.mixedNumerator)w={boundary:s,uniform:u,mixedNumerator:q}}
    }
    if(!w||25*w.mixedNumerator>=260||25*24>=676)throw Error('strict interpolated half');
    const active=independent.filter((j,k)=>intersections[k]===2&&indices[j].length===5);
    if(!active.length)throw Error('tight independent mass');
    accepted.push({mask:m,support,originalRowNumerators:numerators,
       independentIntersections:intersections,interiorMaximizers:active,fullMixedNumerator:mixedFull,witness:w});
  }
  const {anchors,imagesTried,group}=verifySymmetry(masks);
  const permute=(m,p)=>indices[m].reduce((s,i)=>s+(1<<p[i]),0);
  const admitted=new Set(accepted.map(c=>c.mask)), todo=new Set(admitted),orbits=[];
  while(todo.size){
    const rep=Math.min(...todo),ambient=[...new Set(group.map(p=>permute(rep,p)))].sort((a,b)=>a-b);
    const members=ambient.filter(m=>admitted.has(m));members.forEach(m=>todo.delete(m));
    orbits.push({representative:rep,ambient,members});
  }
  const stabilizer=group.filter(p=>[...admitted].every(m=>admitted.has(permute(m,p))));
  const generatedGuardRows=rows.map((r,i)=>[r,strict[i]]);
  return {subsets,cycleCount:cycles.length,admittedCount:admitted.size,groupSize:group.length,
    determiningPair:anchors,orderedImagesConsidered:imagesTried,admittedSetStabilizer:stabilizer,
    graphAutomorphisms:group,orbits,registeredRows:generatedGuardRows,uniformSlacks,independentMasks:independent,
    originalUniformMinimizers:uniform.length,negativeRowCounts:histogram,cycles,accepted};
}

const raw=readFileSync(process.argv[2]);
const bridgeSha=createHash('sha256').update(raw).digest('hex');
assert.equal(bridgeSha,'779ef99bcc022f339b1dd5bc6d901f0b261ee99d01c5e7ddc65dfcdd4fbad4c3');
const bridge=raw.toString();
function literal(pattern){return JSON.parse(bridge.match(new RegExp(pattern+' := (!\\[[^\\n]+)'))[1].replaceAll('!',''));}
const mask=literal('def masks : Fin 13 → ℕ');
const data=classifyCheckedGraph(mask);
const base=literal('def base : Fin 38 → Linear 13'),strict=literal('def strict : Fin 38 → Bool');
const low=literal('def low : Fin 5 → Linear 13');
assert.deepEqual(data.registeredRows,[...base,...low].map((row,i)=>[row,i<38?strict[i]:false]));
assert.deepEqual([data.subsets,data.cycleCount,data.admittedCount,data.groupSize,data.orbits.length],[1287,66,20,8,12]);
writeFileSync(process.argv[3],JSON.stringify({bridgeSha,...data})+'\n');

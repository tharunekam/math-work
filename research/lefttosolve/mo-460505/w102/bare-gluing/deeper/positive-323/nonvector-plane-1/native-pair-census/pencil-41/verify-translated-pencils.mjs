import {folder,read,inputData} from './inputs.mjs';
import assert from 'node:assert/strict';

function scanConditionalPencil(spec, ext, history, fragments, implications, bits, cases){
 const n=2187,plus=new Int16Array(n*n),diff=new Int16Array(n*n),opp=new Int16Array(n),rep=new Int16Array(n);
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)plus[x*n+y]=3*plus[(x/3|0)*n+(y/3|0)]+(x+y)%3;
 const add=(x,y)=>plus[x*n+y];for(let x=0;x<n;x++){opp[x]=add(x,x);rep[x]=Math.min(x,opp[x]);}
 for(let x=0;x<n;x++)for(let y=0;y<n;y++)diff[x*n+y]=add(x,opp[y]);const sub=(x,y)=>diff[x*n+y],arms=(d,t)=>[...new Set([d,rep[add(d,t)],rep[sub(d,t)]])].sort((x,y)=>x-y),cid=(d,t)=>arms(d,t)[0]*n+t;
 const facts=new Map();for(const x of implications)if(!x.end){const key=cid(x.d,x.t);if(!facts.has(key))facts.set(key,new Set());for(const [d,t]of x.newFacts)facts.get(key).add(cid(d,t));}
 const prior=new Int16Array(n).fill(-1);prior[1]=0;
 const enc=v=>v.reduce((a,b)=>3*a+b,0),cat=spec.catalogue;
 for(const [i,j,k]of cat.specification){const p=[[i,0],[j,0],[k,1]].map(([v,w])=>enc(cat.rows[v].concat((cat.phases[v]+w)%3)));const t=p.reduce(add,0);for(const a of p)for(const b of p)if(a!==b)prior[rep[sub(a,b)]]=t;}
 const arrows=Array.from({length:n},()=>[]),base=ext.required,outside=new Set(ext.proven_outside);
 for(const x of history.replay_all)if(!x.terminal)arrows[x.point]=x.points.filter(p=>p!==x.point&&!base.includes(p));
 const index=Array.from({length:n},()=>[]);for(let id=0;id<fragments.length;id++){const H=fragments[id][1];for(const x of H)for(const y of H){const d=sub(x,y);if(d&&d===rep[d])index[d].push([id,y]);}}
 const tripleKey=(a,b,c)=>{const p=sub(b,a),q=sub(c,a);return Math.min(p,q)*n+Math.max(p,q);};
 const links=new Map();for(let id=0;id<fragments.length;id++){const F=fragments[id][1];for(let k=2;k<F.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
    const x=F[i],y=F[j],z=F[k];for(const [a,b,c]of [[x,y,z],[y,x,z],[z,x,y]]){const key=tripleKey(a,b,c);if(!links.has(key))links.set(key,[]);links.get(key).push(id*n+a);}}}
 const rows=[];
 for(const t of cases){
  const r=41,ax=arms(r,t),negative=ax.find(d=>{const k=d*n+t;return bits[k>>3]&(1<<(k%8));});
  if(negative!==undefined){rows.push({t,end:['prior',negative,t],ops:[]});continue;}
  const D=prior.slice(),signed=new Set([cid(r,t)]);for(const c of signed){const d=c/n|0,s=c%n;for(const a of arms(d,s)){if(D[a]>=0&&D[a]!==s)throw Error('conditional orbit contradiction');D[a]=s;}for(const j of facts.get(c)||[])signed.add(j);}
  const L=[1784,1860,sub(t,add(1784,1860))],line=new Set(L);if(line.size!==3||rep[sub(L[0],L[1])]!==r)throw Error('degenerate line');const mark=base.find(a=>!line.has(a));
  const parent=Int16Array.from({length:n},(_,x)=>x),blocks=Array.from({length:n},(_,x)=>[x]),log=[];let end=null;
  const root=x=>{let a=x;while(a!==parent[a])a=parent[a];while(x!==a){const z=parent[x];parent[x]=a;x=z;}return a;};
  function glue(a,b,op){
   if(end||line.has(a)||line.has(b))return false;
   a=root(a);b=root(b);if(a===b)return false;log.push(op);
   if(blocks[a].length<blocks[b].length){const q=a;a=b;b=q;}
   parent[b]=a;blocks[a].push(...blocks[b]);blocks[b]=[];
   if(blocks[a].length>24)end=['class-over-24',blocks[a][0],blocks[a].length];
   else if(root(mark)===a){const z=blocks[a].find(x=>outside.has(x));if(z!==undefined)end=['exterior',z];}
   return true;
  }
  for(const x of base)if(!line.has(x)&&x!==mark)glue(mark,x,['base',mark,x]);
  for(const a of L)for(let x=0;x<n&&!end;x++)if(!line.has(x)){
    const d=rep[sub(a,x)],s=D[d];if(s<0)continue;const z=sub(s,add(a,x));if(!line.has(z))glue(x,z,['line-join',a,x,z]);
  }
  for(let i=0;i<3&&!end;i++)for(let j=0;j<i&&!end;j++){
    let a=L[i],b=L[j];if(sub(a,b)!==rep[sub(a,b)]){const q=a;a=b;b=q;}
    for(const [id,y]of index[sub(a,b)]){
      const h=sub(b,y),v=fragments[id][1].map(z=>add(z,h)).filter(z=>!line.has(z));
      for(let k=1;k<v.length&&!end;k++)glue(v[0],v[k],['fragment',id,h,a,b,v[0],v[k]]);
      if(end)break;
    }
  }
  const no=new Set(spec.certified_nonshort);for(let d=1;d<n;d++)if(D[d]>0){no.add(d);no.add(rep[D[d]]);}
  function nonlinear(a,b,c){const s=add(a,add(b,c));if(s&&D[rep[s]]===0)return ['short-hole',rep[s],s];for(const x of [rep[sub(a,b)],rep[sub(a,c)],rep[sub(b,c)]]){
   if(D[x]>=0&&D[x]!==s)return ['signed',x,D[x]];
   if(!s&&no.has(x))return ['nonshort',x];
   const k=x*n+s;if(bits[k>>3]&(1<<(k%8)))return ['mask',x,s];}return null;}
  for(let a=1;a<n;a++)if(a===rep[a]){const k=a*n;if(bits[k>>3]&(1<<(k%8)))no.add(a);}
  const geometryTested=new Map(),motionTested=new Map(),selfTested=new Map(),pairsOfL=new Map();
  function beyondVector(C){const span=new Set([0]);for(const x of C){const d=sub(x,C[0]);if(span.has(d))continue;for(const y of [...span]){span.add(add(y,d));span.add(sub(y,d));}if(span.size>27)return true;}return false;}
  for(const u of L)for(const v of L)if(u!==v)pairsOfL.set(sub(u,v),[u,v]);let changed=true;while(changed&&!end){changed=false;
   for(const a of [...blocks[root(mark)]])for(const z of arrows[a])if(!line.has(z)&&glue(a,z,['point',a,z]))changed=true;
   for(let k=0;k<n&&!end;k++)if(parent[k]===k&&blocks[k].length>=2){
    const parts=[...blocks[k]];for(let i=1;i<parts.length&&!end;i++)for(let j=0;j<i&&!end;j++){
      const a=parts[i],b=parts[j],s=D[rep[sub(a,b)]];if(s<0)continue;
      const z=sub(s,add(a,b));if(!line.has(z)&&glue(a,z,['same-join',a,b,z]))changed=true;
    }
   }
   for(let k=0;k<n&&!end;k++)if(k===parent[k]&&blocks[k].length>=2){
    const E=[...blocks[k]],coords=[...L,...E],p0=E[0],tag=E.slice().sort((a,b)=>a-b).join('.');
    if(geometryTested.get(k)===tag)continue;geometryTested.set(k,tag);
    for(let v=4;v<coords.length&&!end;v++)for(let j=3;j<v&&!end;j++)for(let i=0;i<j&&!end;i++){
     const x=coords[i],y=coords[j],z=coords[v],why=nonlinear(x,y,z);
     for(const encoded of links.get(tripleKey(x,y,z))||[]){
      const id=encoded/n|0,h=sub(x,encoded%n),H=fragments[id][1].map(b=>add(h,b));
      const overlap=[],remaining=[];for(const q of H){if(line.has(q)||root(q)===root(p0))overlap.push(q);else remaining.push(q);}
      if(!remaining.length||(!why&&overlap.length<4))continue;
      const shared=overlap.length>=4?overlap.slice(0,4):[x,y,z],reason=overlap.length>=4?['four']:why;
      for(const q of remaining){if(glue(p0,q,['pencil-glue',id,h,shared,reason,p0,q]))changed=true;if(end)break;}
      if(end)break;
     }
    }
   }
   for(let k=0;k<n&&!end;k++)if(parent[k]===k&&!line.has(k)&&blocks[k].length){
    const E=[...blocks[k]],tag=E.slice().sort((a,b)=>a-b).join('.');if(motionTested.get(k)===tag)continue;motionTested.set(k,tag);
    const source=[...L,...E];
    for(let i=0;i<source.length&&!end;i++)for(let j=0;j<i&&!end;j++){
      const a=source[i],b=source[j],pair=pairsOfL.get(sub(a,b));if(!pair)continue;
      const h=sub(pair[0],a);if(!h)continue;
      const shifted=source.map(x=>add(x,h)),indices=[];
      for(let y=0;y<shifted.length;y++)if(!line.has(shifted[y]))indices.push(y);
      for(let u=1;u<indices.length&&!end;u++){
       const m=indices[0],z=indices[u],anchor=shifted[m],target=shifted[z];
       if(glue(anchor,target,['moved-class',h,a,b,source[m],source[z],anchor,target]))changed=true;
      }
    }
   }
   for(let k=0;k<n&&!end;k++)if(parent[k]===k&&!line.has(k)&&blocks[k].length>=2){
    const E=[...blocks[k]],tag=E.slice().sort((a,b)=>a-b).join('.');if(selfTested.get(k)===tag)continue;selfTested.set(k,tag);
    const C=[...L,...E],p0=E[0],G=new Map();let nonvector=null;
    for(let i=1;i<C.length;i++)for(let j=0;j<i;j++){const v=sub(C[i],C[j]),d=rep[v];if(!G.has(d))G.set(d,[]);G.get(d).push(v===d?C[i]:C[j]);}
    for(const [d,g]of G){if(g.length<3)continue;const support=g.slice(0,Math.min(4,g.length)),why=support.length>=4?['four']:nonlinear(...support);
     const ext=new Set(C);for(const z of C){ext.add(add(z,d));ext.add(sub(z,d));}
     let noPeriod=null;if(ext.size>27)noPeriod=['size',ext.size];
     else if(root(p0)===root(mark)){const q=[...ext].find(z=>outside.has(z));if(q!==undefined)noPeriod=['exterior',q];}
     if(!noPeriod&&no.has(d)){if(nonvector===null)nonvector=beyondVector(C);if(nonvector)noPeriod=['nonshort-rank',d];}
     if(why&&noPeriod){end=['period-conflict',p0,d,support,why,noPeriod,C];break;}
     if(!why&&noPeriod){
       const [x,y,z]=support,e=rep[sub(x,y)],s=add(x,add(y,z)),related=arms(e,s);
       if(related.some(v=>D[v]!==s)){
         log.push(['pencil-line',p0,d,support,noPeriod,C,e,s]);for(const v of related){if(D[v]>=0&&D[v]!==s)throw Error('new signed conflict');D[v]=s;if(s)no.add(v);}if(s)no.add(rep[s]);
         geometryTested.clear();selfTested.clear();motionTested.clear();changed=true;
         for(const a of L)for(const v of related)for(const shift of [v,opp[v]]){
           const b=add(a,shift),q=sub(s,add(a,b));if(!line.has(b)&&!line.has(q)&&glue(b,q,['line-join',a,b,q]))changed=true;if(end)break;
         }
       }
       if(end)break;continue;
     }
     if(!why)continue;
     for(const x of C)for(const sh of [d,opp[d]]){const z=add(x,sh);if(!line.has(z)&&glue(p0,z,['class-period',p0,d,support,why,x,z]))changed=true;if(end)break;}
     if(end)break;
    }
   }
  }
  const sizes={};for(let k=0;k<n;k++)if(!line.has(k)&&parent[k]===k){const q=blocks[k].length;sizes[q]=(sizes[q]||0)+1;}
  rows.push({t,end,ops:end||log.some(v=>v[0]==='pencil-line')?log:[],learned:log.filter(v=>v[0]==='pencil-line').map(v=>[v[6],v[7]]),implied_orbits:[...signed].filter(x=>x!==cid(r,t)),component_histogram:sizes,marked_class:blocks[root(mark)]});
 }
 return rows;
}

function replayPencilProofs(spec,ext,old,fragments,conditional,bits,rows){
 const catalogue=spec.catalogue,n=2187,ternary=Array.from({length:n},(_,x)=>Array.from({length:7},(_,i)=>Math.floor(x/3**i)%3));
 const add=(x,y)=>ternary[x].reduce((v,a,i)=>v+(a+ternary[y][i])%3*3**i,0),neg=x=>add(x,x),sub=(x,y)=>add(x,neg(y)),rep=x=>Math.min(x,neg(x));
 const assert=(ok,msg)=>{if(!ok)throw Error(msg);},arms=(d,t)=>{const z=sub(t,d);return [...new Set([rep(d),rep(z),rep(sub(z,d))])].sort((a,b)=>a-b);};
 const key=(d,t)=>arms(d,t)[0]*n+t,chain=new Map(),native=new Map([[1,0]]),base=new Set(ext.required),outside=new Set(ext.proven_outside);
 const arrows=new Map(old.replay_all.filter(x=>!x.terminal).map(x=>[x.point,new Set(x.points)]));
 for(const op of conditional)if(!op.end){const k=key(op.d,op.t);if(!chain.has(k))chain.set(k,new Set());for(const [d,t] of op.newFacts)chain.get(k).add(key(d,t));}
 const pt=(i,h)=>catalogue.rows[i].concat((catalogue.phases[i]+h)%3).reduce((a,b)=>3*a+b,0);
 for(const [i,j,k]of catalogue.specification){const arr=[pt(i,0),pt(j,0),pt(k,1)],t=arr.reduce(add,0);for(const x of arr)for(const y of arr)if(x!==y)native.set(rep(sub(x,y)),t);}
 assert(native.size===109,'unexpected specimen');const counts={};let observed=0;
 for(const doc of rows){
   const t=doc.t,K=key(41,t),signed=new Set([K]),D=new Map(native);const L=new Set([1784,1860,sub(t,add(1784,1860))]);
   assert(L.size===3&&rep(sub(1784,1860))===41,'incorrect pencil');const mark=[...base].find(x=>!L.has(x));
   if(doc.end?.[0]==='prior'){const [_,a,s]=doc.end,h=n*a+s;assert(s===t&&arms(41,t).includes(a)&&!!(bits[h>>3]&(1<<(h%8))),'prior result missing');continue;}
   for(const c of signed){const d=Math.floor(c/n),s=c%n;for(const a of arms(d,s)){assert(!D.has(a)||D.get(a)===s,'conditional facts incompatible');D.set(a,s);}for(const y of chain.get(c)||[])signed.add(y);}
   assert(doc.implied_orbits.length===signed.size-1&&doc.implied_orbits.every(x=>signed.has(x)&&x!==K),'missing premise');
   const blocks=new Map();
   function cls(x){if(!blocks.has(x))blocks.set(x,new Set([x]));return blocks.get(x);}
   function combine(x,y){assert(!L.has(x)&&!L.has(y),'line point used as an exterior label');const A=cls(x),B=cls(y);assert(A!==B,'unnecessary class union');for(const z of B){A.add(z);blocks.set(z,A);}}
   const notShort=new Set(spec.certified_nonshort);
   for(let a=1;a<n;a++)if(a===rep(a)){const h=a*n;if(bits[h>>3]&(1<<(h%8)))notShort.add(a);}
   for(const [d,t0]of D)if(t0){notShort.add(d);notShort.add(rep(t0));}
   const inPlane=(x,anchor)=>L.has(x)||cls(x)===cls(anchor);
   function nonlinearShared(shared,reason){
    assert(shared.length>=3&&new Set(shared).size===shared.length,'invalid common set');
    if(reason[0]==='four')return shared.length>=4;
    if(shared.length!==3)return false;const [x,y,z]=shared,s=add(x,add(y,z)),[k,r,datum]=reason;
    if(k==='short-hole')return s!==0&&s===datum&&r===rep(s)&&D.get(r)===0;
    if(![rep(sub(x,y)),rep(sub(y,z)),rep(sub(x,z))].includes(r))return false;
    if(k==='nonshort')return !s&&notShort.has(r);
    if(k==='signed')return D.has(r)&&D.get(r)===datum&&s!==datum;
    const id=r*n+s;return k==='mask'&&s===datum&&!!(bits[id>>3]&(1<<(id%8)));
   }
   function impossiblePeriod(C,anchor,dir,why){
    assert(C.every(x=>inPlane(x,anchor)),'period premise membership');
    if(why[0]==='nonshort-rank'){
      const linear=new Set([0]);for(const x of C){const d=sub(x,C[0]);for(const u of [...linear]){linear.add(add(u,d));linear.add(sub(u,d));}if(linear.size>27)break;}
      return notShort.has(dir)&&why[1]===dir&&linear.size>27;
    }
    const translated=new Set(C);for(const x of C){translated.add(add(x,dir));translated.add(sub(x,dir));}
    if(why[0]==='size')return translated.size===why[1]&&translated.size>27;
    return why[0]==='exterior'&&cls(anchor)===cls(mark)&&outside.has(why[1])&&translated.has(why[1]);
   }
   const overlap=(support,dir,anchor)=>new Set(support).size===support.length&&support.every(x=>inPlane(x,anchor)&&inPlane(sub(x,dir),anchor));
   for(const op of doc.ops){const [k,a,b,c,d,e,f]=op;counts[k]=(counts[k]||0)+1;
    if(k==='base'){assert(base.has(a)&&base.has(b),'invalid marked membership');combine(a,b);}
    else if(k==='point'){assert(cls(mark)===cls(a)&&arrows.get(a)?.has(b),'invalid marked-plane implication');combine(a,b);}
    else if(k==='line-join'||k==='same-join'){
      assert(a!==b&&D.has(rep(sub(a,b)))&&D.get(rep(sub(a,b)))===add(a,add(b,c)),'incorrect physical third point');
      if(k==='line-join'){assert(L.has(a)&&!L.has(b),'missing pencil centre');combine(b,c);}
      else {assert(!L.has(a)&&!L.has(b)&&cls(a)===cls(b),'distinct pencils used for join');combine(a,c);}
    }else if(k==='fragment'){
     const points=new Set(fragments[a][1].map(x=>add(b,x)));assert(L.has(c)&&L.has(d)&&c!==d&&[c,d,e,f].every(x=>points.has(x)),'unsupported coplanar translate');combine(e,f);
    }else if(k==='pencil-glue'){
     const H=new Set(fragments[a][1].map(x=>add(x,b)));assert(c.every(x=>H.has(x)&&(L.has(x)||cls(x)===cls(e)))&&new Set(c).size===c.length,'invalid pencil overlap');
     assert(nonlinearShared(c,d),'unverified native nonlinear overlap');
     assert(H.has(f)&&!L.has(e)&&!L.has(f),'target missing from translated coplanar fragment');combine(e,f);
    }else if(k==='moved-class'){
       const [_,shift,srcA,srcB,srcE,srcF,dstE,dstF]=op;const local=[srcA,srcB,srcE,srcF].filter(x=>!L.has(x));
       assert(local.length&&local.every(x=>cls(x)===cls(local[0])),'unproved translated-plane membership');
       assert(srcA!==srcB&&L.has(add(srcA,shift))&&L.has(add(srcB,shift))&&add(srcE,shift)===dstE&&add(srcF,shift)===dstF,'wrong transferred pencil centres');
       combine(dstE,dstF);
    }else if(k==='class-period'){
       const [_,anchor,d,support,why,from,z]=op;assert(overlap(support,d,anchor)&&nonlinearShared(support,why),'unproved class period');
       assert(inPlane(from,anchor)&&(z===add(from,d)||z===sub(from,d)),'invalid periodic membership');combine(anchor,z);
    }else if(k==='pencil-line'){
       const [_,anchor,d,support,why,C,e,s]=op;
       assert(support.length===3&&overlap(support,d,anchor)&&impossiblePeriod(C,anchor,d,why),'forced signed line lacking two distinct planes');
       assert(e===rep(sub(support[0],support[1]))&&s===support.reduce(add,0),'wrong deduced signed sum');
       for(const axis of arms(e,s)){assert(!D.has(axis)||D.get(axis)===s,'conflicting deduction');D.set(axis,s);if(s)notShort.add(axis);}if(s)notShort.add(rep(s));
    }else throw Error('unknown pencil instruction');
   }
   if(!doc.end){for(const [d,t0]of doc.learned||[])assert(D.get(d)===t0,'unsupported surviving conditional line');continue;}
   const [s,x,h]=doc.end;
   if(s==='class-over-24')assert(cls(x).size===h&&h>24,'oversize not witnessed');
   else if(s==='exterior')assert(outside.has(x)&&cls(x)===cls(mark),'exterior not transported');
   else if(s==='period-conflict'){const [_,anchor,d,shared,why,noPeriod,C]=doc.end;assert(overlap(shared,d,anchor)&&nonlinearShared(shared,why)&&impossiblePeriod(C,anchor,d,noPeriod),'no contradictory self-translation');}
   else throw Error('no pencil contradiction');observed++;
 }
 return {new_signed_obstructions:observed,proof_union_steps:counts};
}

const {spec,exterior,history,fragments,implications,mask,remaining}=inputData(),proof=read(folder+'/translated-pencils.json');
const result=replayPencilProofs(spec,exterior,history,fragments,implications,mask,proof.evidence);assert.deepEqual(result,proof.independent);
if(process.env.W102_DISCOVERY==='1'){
 const passed=[],evidence=[];for(let i=0;i<remaining.length;i+=16){const batch=scanConditionalPencil(spec,exterior,history,fragments,implications,mask,remaining.slice(i,i+16));for(const r of batch){if(!r.end)passed.push(r.t);if(r.end||r.learned.length){const {t,end,ops,learned,implied_orbits}=r;evidence.push({t,end,ops,learned,implied_orbits});}}}
 assert.deepEqual(passed,proof.remaining);assert.deepEqual(evidence,proof.evidence);
}
console.log(JSON.stringify(result));

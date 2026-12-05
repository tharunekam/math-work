import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {generateNativeFragments} from '../generate-native-fragments.mjs';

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
  function nonlinear(a,b,c){const s=add(a,add(b,c));for(const x of [rep[sub(a,b)],rep[sub(a,c)],rep[sub(b,c)]]){
   if(D[x]>=0&&D[x]!==s)return ['signed',x,D[x]];
   if(!s&&no.has(x))return ['nonshort',x];
   const k=x*n+s;if(bits[k>>3]&(1<<(k%8)))return ['mask',x,s];}return null;}
  const geometryTested=new Map();let changed=true;while(changed&&!end){changed=false;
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
  }
  const sizes={};for(let k=0;k<n;k++)if(!line.has(k)&&parent[k]===k){const q=blocks[k].length;sizes[q]=(sizes[q]||0)+1;}
  rows.push({t,end,ops:end?log:[],implied_orbits:[...signed].filter(x=>x!==cid(r,t)),component_histogram:sizes,marked_class:blocks[root(mark)]});
 }
 return rows;
}

function reducePencilProof(row) {
 if(!row.end||row.end[0]==='prior')return row;
 const parent=Int16Array.from({length:2187},(_,i)=>i);
 const root=x=>{while(x!==parent[x])x=parent[x];return x;};
 const ends=op=>{switch(op[0]){case 'base':case 'point':return op.slice(1,3);case 'same-join':return [op[1],op[3]];case 'line-join':return [op[2],op[3]];case 'fragment':case 'pencil-glue':return op.slice(5,7);default:throw Error('invalid union');}};
 for(const op of row.ops){const [a,b]=ends(op);parent[root(b)]=root(a);}
 const focus=root(row.end[1]);return {...row,ops:row.ops.filter(op=>root(ends(op)[0])===focus)};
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
   if(doc.end[0]==='prior'){const [_,a,s]=doc.end,h=n*a+s;assert(s===t&&arms(41,t).includes(a)&&!!(bits[h>>3]&(1<<(h%8))),'prior result missing');continue;}
   for(const c of signed){const d=Math.floor(c/n),s=c%n;for(const a of arms(d,s)){assert(!D.has(a)||D.get(a)===s,'conditional facts incompatible');D.set(a,s);}for(const y of chain.get(c)||[])signed.add(y);}
   assert(doc.implied_orbits.length===signed.size-1&&doc.implied_orbits.every(x=>signed.has(x)&&x!==K),'missing premise');
   const blocks=new Map();
   function cls(x){if(!blocks.has(x))blocks.set(x,new Set([x]));return blocks.get(x);}
   function combine(x,y){assert(!L.has(x)&&!L.has(y),'line point used as an exterior label');const A=cls(x),B=cls(y);assert(A!==B,'unnecessary class union');for(const z of B){A.add(z);blocks.set(z,A);}}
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
     if(d[0]==='four'){assert(c.length>=4,'fewer than four common points');}
     else{assert(c.length===3,'nonlinear witness length');const [x,y,z]=c,s=add(x,add(y,z)),[why,r,datum]=d;
      assert([rep(sub(x,y)),rep(sub(y,z)),rep(sub(x,z))].includes(r),'wrong nonlinear side');
      if(why==='signed')assert(D.has(r)&&D.get(r)===datum&&datum!==s,'signed linearity mismatch');
      else if(why==='nonshort'){const no=new Set(spec.certified_nonshort);for(const [a,t]of D)if(t){no.add(a);no.add(rep(t));}assert(s===0&&no.has(r),'unproved nonshort');}
      else if(why==='mask'){const k=2187*r+s;assert(s===datum&&!!(bits[k>>3]&(1<<(k%8))),'missing signed prohibition');}else throw Error('unknown line witness');
     }
     assert(H.has(f)&&!L.has(e)&&!L.has(f),'target missing from translated coplanar fragment');combine(e,f);
    }else throw Error('unknown pencil instruction');
   }
   const [s,x,h]=doc.end;
   if(s==='class-over-24')assert(cls(x).size===h&&h>24,'oversize not witnessed');
   else if(s==='exterior')assert(outside.has(x)&&cls(x)===cls(mark),'exterior not transported');
   else throw Error('no pencil contradiction');observed++;
 }
 return {new_signed_obstructions:observed,proof_union_steps:counts};
}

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
  let changed=true;while(changed&&!end){changed=false;
   for(const a of [...blocks[root(mark)]])for(const z of arrows[a])if(!line.has(z)&&glue(a,z,['point',a,z]))changed=true;
   for(let k=0;k<n&&!end;k++)if(parent[k]===k&&blocks[k].length>=2){
    const parts=[...blocks[k]];for(let i=1;i<parts.length&&!end;i++)for(let j=0;j<i&&!end;j++){
      const a=parts[i],b=parts[j],s=D[rep[sub(a,b)]];if(s<0)continue;
      const z=sub(s,add(a,b));if(!line.has(z)&&glue(a,z,['same-join',a,b,z]))changed=true;
    }
   }
  }
  const sizes={};for(let k=0;k<n;k++)if(!line.has(k)&&parent[k]===k){const q=blocks[k].length;sizes[q]=(sizes[q]||0)+1;}
  rows.push({t,end,ops:end?log:[],implied_orbits:[...signed].filter(x=>x!==cid(r,t)),component_histogram:sizes,marked_class:blocks[root(mark)]});
 }
 return rows;
}

function reducePencilProof(row) {
 if(!row.end||row.end[0]==='prior')return row;
 const parent=Int16Array.from({length:2187},(_,i)=>i);
 const root=x=>{while(x!==parent[x])x=parent[x];return x;};
 const ends=op=>{switch(op[0]){case 'base':case 'point':return op.slice(1,3);case 'same-join':return [op[1],op[3]];case 'line-join':return [op[2],op[3]];case 'fragment':return op.slice(5,7);default:throw Error('invalid union');}};
 for(const op of row.ops){const [a,b]=ends(op);parent[root(b)]=root(a);}
 const focus=root(row.end[1]);return {...row,ops:row.ops.filter(op=>root(ends(op)[0])===focus)};
}

function replayPencilProofs(catalogue,ext,old,fragments,conditional,bits,rows){
 const n=2187,ternary=Array.from({length:n},(_,x)=>Array.from({length:7},(_,i)=>Math.floor(x/3**i)%3));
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
   if(doc.end[0]==='prior'){const [_,a,s]=doc.end,h=n*a+s;assert(s===t&&arms(41,t).includes(a)&&!!(bits[h>>3]&(1<<(h%8))),'prior result missing');continue;}
   for(const c of signed){const d=Math.floor(c/n),s=c%n;for(const a of arms(d,s)){assert(!D.has(a)||D.get(a)===s,'conditional facts incompatible');D.set(a,s);}for(const y of chain.get(c)||[])signed.add(y);}
   assert(doc.implied_orbits.length===signed.size-1&&doc.implied_orbits.every(x=>signed.has(x)&&x!==K),'missing premise');
   const blocks=new Map();
   function cls(x){if(!blocks.has(x))blocks.set(x,new Set([x]));return blocks.get(x);}
   function combine(x,y){assert(!L.has(x)&&!L.has(y),'line point used as an exterior label');const A=cls(x),B=cls(y);assert(A!==B,'unnecessary class union');for(const z of B){A.add(z);blocks.set(z,A);}}
   for(const op of doc.ops){const [k,a,b,c,d,e,f]=op;counts[k]=(counts[k]||0)+1;
    if(k==='base'){assert(base.has(a)&&base.has(b),'invalid marked membership');combine(a,b);}
    else if(k==='point'){assert(cls(mark)===cls(a)&&arrows.get(a)?.has(b),'invalid marked-plane implication');combine(a,b);}
    else if(k==='line-join'||k==='same-join'){
      assert(a!==b&&D.has(rep(sub(a,b)))&&D.get(rep(sub(a,b)))===add(a,add(b,c)),'incorrect physical third point');
      if(k==='line-join'){assert(L.has(a)&&!L.has(b),'missing pencil centre');combine(b,c);}
      else {assert(!L.has(a)&&!L.has(b)&&cls(a)===cls(b),'distinct pencils used for join');combine(a,c);}
    }else if(k==='fragment'){
     const points=new Set(fragments[a][1].map(x=>add(b,x)));assert(L.has(c)&&L.has(d)&&c!==d&&[c,d,e,f].every(x=>points.has(x)),'unsupported coplanar translate');combine(e,f);
    }else throw Error('unknown pencil instruction');
   }
   const [s,x,h]=doc.end;
   if(s==='class-over-24')assert(cls(x).size===h&&h>24,'oversize not witnessed');
   else if(s==='exterior')assert(outside.has(x)&&cls(x)===cls(mark),'exterior not transported');
   else throw Error('no pencil contradiction');observed++;
 }
 return {new_signed_obstructions:observed,proof_union_steps:counts};
}

const root='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323',p=root+'/nonvector-plane-1',q=root+'/short-domain';
const read=f=>JSON.parse(readFileSync(f)),hash=b=>createHash('sha256').update(b).digest('hex');
const spec=read(p+'/conditional-39/signed-input-39.json'),ext=read(q+'/p1-verified-outside-520.json'),old=read(p+'/first-census.json');
const bytes=inflateSync(Buffer.from(old.data,'base64'));assert.equal(hash(bytes),old.sha256);const history=JSON.parse(bytes),receipt=read(p+'/native-pair-census/pencil-41/census.json');
const one=read(p+'/native-pair-census/all-eighteen.json'),two=read(p+'/native-pair-census/native-intersections.json');
const plus=(x,y)=>x||y?(x+y)%3+3*plus(Math.floor(x/3),Math.floor(y/3)):0,opp=x=>plus(x,x),rep=x=>Math.min(x,opp(x));
const arms=(d,t)=>[...new Set([d,rep(plus(d,t)),rep(plus(d,opp(t)))])];
const mask=Buffer.alloc(Math.ceil(2187*2187/8));const add=(d,t)=>{const i=d*2187+t;mask[i>>3]|=1<<(i%8);};
for(const f of ['nonvector','bose','pencil','symmetric','implication','conditional'].map(n=>n+'-forbidden-sums.json').concat('signed-singleton-union.json','post-p1-class-orbits.json')){const j=read(q+'/'+f),b=inflateSync(Buffer.from(j.bitmask_zlib_base64,'base64'));assert.equal(hash(b),j.bitmask_sha256);for(let i=0;i<b.length;i++)mask[i]|=b[i];}
for(const a of [750,778,806])add(a,28);for(const cert of one.new_certificates)for(const a of cert.axes)add(a,cert.t);for(const a of [901,1011,1367])add(a,709);for(const [d,t]of two.unique_new_forbidden_orbits)for(const a of arms(d,t))add(a,t);
assert.equal(hash(mask),'6ee8f2f0e035348b35a2466dffc026ba428112bb365be97524d9079d3bfbc06c');
const more=read(q+'/post-p1-affine-orbits.json'),moreBits=inflateSync(Buffer.from(more.bitmask_zlib_base64,'base64'));assert.equal(hash(moreBits),more.bitmask_sha256);for(let i=0;i<mask.length;i++)mask[i]|=moreBits[i];for(const t of receipt.new_obstructions)for(const d of arms(41,t))add(d,t);
assert.equal(hash(mask),'2daf59bafd0e72a56f964f019ea6955986e2851dd962d56aa9b4571dbbbd45d2');
const fr=read(q+'/nonvector-fragments.json'),decoded=inflateSync(Buffer.from(fr.data,'base64'));assert.equal(hash(decoded),fr.decoded_sha256);const original=JSON.parse(decoded);
const F=generateNativeFragments(spec.catalogue,5).fragments;
for(const [id,b]of receipt.extra_fragments){const v=original[id][1];assert(v.some(x=>JSON.stringify(v.map(y=>plus(y,opp(x))).sort((a,b)=>a-b))===JSON.stringify(b)));F.push([[],b]);}
const raw=one.partitions.find(x=>x.direction===41).surviving,exclude=new Set(two.certificates.filter(x=>x.d===41&&x.end).map(x=>x.t));const opts=raw.filter(t=>!exclude.has(t));assert.equal(opts.length,receipt.input_domain);
const output=read(p+'/native-pair-census/pencil-41/fragment-intersections.json');
const domain=receipt.remaining.filter(t=>!output.precluded_large_cases.includes(t));assert.equal(domain.length,765);
const all=scanConditionalPencil(spec,ext,history,F,two.certificates,mask,domain);
const passed=all.filter(x=>!x.end).map(x=>x.t);assert.deepEqual(passed,output.remaining);
const selected=all.filter(x=>x.end).map(reducePencilProof).map(({t,end,ops,implied_orbits})=>({t,end,ops,implied_orbits}));assert.deepEqual(selected,output.proofs);
const independent=replayPencilProofs(spec,ext,history,F,two.certificates,mask,output.proofs);assert.deepEqual(independent,output.independent);console.log(JSON.stringify({remaining:passed.length,...independent}));

import {readFileSync,writeFileSync} from 'node:fs';
import assert from 'node:assert/strict';
import {physicalAdj,blocks} from '../capacity-price-cones/generate-price-forest.mjs';
import {endpointMinimum} from '../target-24543/audit-sharp-prices.mjs';
import {pentagonParts} from '../target-24543/weighted-pentagon-menu.mjs';
const read=n=>JSON.parse(readFileSync(new URL(n,import.meta.url))),seed=read('../capacity-price-cones/24542-price-forest.json'),nb=blocks({sites:seed.sites},physicalAdj()).nb,n=nb.length;
const mass=v=>v.reduce((a,b)=>a+b,0),dot=(a,b)=>a.reduce((s,x,k)=>s+x*b[k],0),gradient=y=>nb.map(r=>y.reduce((u,a,k)=>u+a*((r>>k)&1),0));
function encode(cap,y){let f=0,p=n;for(let k=0;k<n;k++)if(y[k]){if(y[k]===2*cap[k])f|=1<<k;else{if(p!==n)throw Error('two fractional coordinates');p=k;}}return (n+1)*f+p;}
const cache=new Map();
function choices(v){const key=v.join(',');if(!cache.has(key)){
 const res=endpointMinimum(v,nb);
 const H=res.minimizers.map(([m,p,r])=>{const y=v.map(()=>0);res.sites.forEach((i,j)=>{y[i]=(m>>j&1)?2*v[i]:p===j?r:0;});return {y,d:gradient(y)};});
 cache.set(key,H);
}return cache.get(key);}
function cliques(vertices,connected){
 const result=[];
 function search(R,P,X){
  if(!P.length){if(!X.length)result.push(R.slice().sort((a,b)=>a-b));return;}
  let best=-1,pick=null;for(const v of [...P,...X]){const score=P.reduce((c,x)=>c+Number(v!==x&&connected(v,x)),0);if(score>best){best=score;pick=v;}}
  const candidates=P.filter(v=>v===pick||!connected(v,pick));
  for(const v of candidates){search([...R,v],P.filter(w=>w!==v&&connected(v,w)),X.filter(w=>w!==v&&connected(v,w)));P=P.filter(w=>w!==v);X.push(v);}
 }
 search([],vertices.slice(),[]);return result;
}
function solveRoot(row,limit){
 const V=row.vertices,H=V.map(choices),S=V.map(mass),N=V.length,Y=V.map(v=>row.labelsByVector[v.join(',')]),D=Y.map(x=>x.map(gradient));
 const P=V.map(v=>v.reduce((m,x,i)=>m|((x>0?1:0)<<i),0)),validSupport=new Map(),costCache=new Map();
 function balanced(T){let support=0;for(const v of T)support|=P[v];if(!validSupport.has(support)){
  const cap=nb.map((_,k)=>T.reduce((s,v)=>s+V[v][k],0));validSupport.set(support,pentagonParts(cap,nb)!==null);
 }return validSupport.get(support);}
 function cost(i,j,hi,hj){
  return 4*S[i]*S[j]-25*dot(H[i][hi].d,H[j][hj].y);
 }
 const original=(i,j)=>8*S[i]*S[j]-25*(dot(D[i][0],Y[j][0])+dot(D[i][1],Y[j][1]));
 const ds={},miss=[],terms={balanced:0,proved:0,failed:0,states:0};
 function run(T){
  if(!T.length)return;
  const key=T.join(',');if(ds[key])return;
  if(balanced(T)){ds[key]={balanced:true};terms.balanced++;return;}
  const bad=[];
  for(let p=0;p<T.length;p++)for(let q=0;q<p;q++)if(!balanced([T[p],T[q]]))bad.push([T[p],T[q]]);
  let solution=null,needle=null;
  for(const [i,j] of bad){
   let states=0;
   function csp(dom){
    if(++states>limit)return null;
    for(let changed=true;changed;){changed=false;
     for(const a of T)for(const b of T)if(a!==b){const tight=(a===i&&b===j)||(a===j&&b===i);
      const keep=dom[a].filter(x=>dom[b].some(y=>tight?cost(a,b,x,y)>0:cost(a,b,x,y)>=0));
      if(!keep.length)return null;if(keep.length<dom[a].length){dom[a]=keep;changed=true;}
     }
    }
    let smallest=Infinity,sel=-1;for(const v of T)if(dom[v].length>1&&dom[v].length<smallest){smallest=dom[v].length;sel=v;}
    if(sel<0)return Object.fromEntries(T.map(v=>[v,dom[v][0]]));
    for(const x of dom[sel]){const next={...dom,[sel]:[x]},r=csp(next);if(r)return r;}
    return null;
   }
   const dom=Object.fromEntries(T.map(v=>[v,H[v].map((_,j)=>j)]));solution=csp(dom);terms.states+=states;
   if(solution){needle=[i,j];break;}
  }
  if(!solution){terms.failed++;miss.push(T);ds[key]={open:true};return;}
  const next=cliques(T,(i,j)=>cost(i,j,solution[i],solution[j])===0);assert.ok(next.every(c=>c.length<T.length));
  ds[key]={half:T.map(i=>H[i][solution[i]].y),strict:needle,children:next};terms.proved++;
  for(const t of next)run(t);
 }
 const initial=cliques(V.map((_,i)=>i),(i,j)=>original(i,j)===0);for(const c of initial)run(c);
 const policies=Object.fromEntries(Object.entries(ds).filter(([,v])=>v.half).map(([key,r])=>[key,key.split(',').map((id,k)=>encode(V[Number(id)],r.half[k]))]));
 return {root:row.index,initial_count:initial.length,terms,open:miss,policies};
}

const rows=read('balanced-24542-root-hulls.json');assert.equal(rows.length,94);
const records=rows.map(row=>solveRoot(row,1000));
const pending=records.flatMap(r=>r.open.map(T=>[r.root,T]));if(pending.length)console.log('pending',JSON.stringify(pending));
writeFileSync(new URL('balanced-24542-equality-policies.json',import.meta.url),JSON.stringify(records.map(r=>r.policies))+'\n');
console.log(JSON.stringify({closed:records.filter(r=>!r.open.length).length,pending:pending.length,policies:records.reduce((s,r)=>s+r.terms.proved,0)}));

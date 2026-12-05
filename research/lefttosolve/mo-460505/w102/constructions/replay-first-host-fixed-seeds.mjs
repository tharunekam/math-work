// Independent fixed-seed-pair replay, no Python/C++ search driver.
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { dirname, join } from 'node:path';
function audit(raw) {
 const check=(b,m)=>{if(!b)throw Error(m)};
 const row=JSON.parse(raw["rigid-bose-screen.json"]).survivors[227], template=JSON.parse(raw["sample-227-first-host-template.json"]), proof=JSON.parse(raw["sample-227-one-host-obstruction.json"]);
 const encode=ds=>ds.reduce((a,b)=>3*a+b,0), digits=x=>Array.from({length:7},(_,i)=>Math.floor(x/3**(6-i))%3);
 const n=2187, add=(x,y)=>{let t=0;for(let p=1;p<n;p*=3)t+=p*((Math.floor(x/p)+Math.floor(y/p))%3);return t};
 const neg=Array.from({length:n},(_,x)=>add(x,x)), proj=x=>Math.min(x,neg[x]), sub=(x,y)=>add(x,neg[y]);
 const pg=Array.from({length:n-1},(_,i)=>i+1).filter(x=>x===proj(x)), idx=new Map(pg.map((x,i)=>[x,i]));
 const pairs=function*(xs){for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++)yield [xs[j],xs[i]]};
 const seteq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
 const line=(x,y)=>new Set([x,y,proj(add(x,y)),proj(sub(x,y))]);
 const addAll=(s,t)=>{for(const x of t)s.add(x);return s};
 const difference=(a,b)=>new Set([...a].filter(x=>!b.has(x)));
 const intersects=(a,b)=>[...a].some(x=>b.has(x));
 const labels=Array.from({length:10},(_,i)=>i).filter(x=>x!==row.infinity), spec=[];
 for(const matching of raw["k10-factorizations.txt"].trim().split(/\r?\n/)[row.factorization].trim().split(/\s+/)){
   const edges=[];for(let i=0;i<matching.length;i+=2)edges.push([+matching[i],+matching[i+1]]);
   const c=edges.find(e=>e.includes(row.infinity)).find(x=>x!==row.infinity);
   for(const [a,b] of edges)if(a!==row.infinity&&b!==row.infinity)spec.push([labels.indexOf(a),labels.indexOf(b),labels.indexOf(c)]);
 }
 check(JSON.stringify(spec)===JSON.stringify(row.specification),"factorization mismatch");
 const D=new Int16Array(n).fill(-1);
 const assign=(tab,d,t)=>{for(const x of [d,neg[d]]){check(x!==0&&(tab[x]===-1||tab[x]===t),"defect conflict");tab[x]=t}};
 assign(D,1,0);
 const G=[],holes=[],used=new Set();
 for(const [a,b,c] of spec){
   const xs=[[a,0],[b,0],[c,1]].map(([i,j])=>encode([...row.rows[i],(row.phases[i]+j)%3]));
   const t=add(xs[0],add(xs[1],xs[2])), h=proj(t), g=new Set([...pairs(xs)].map(([x,y])=>proj(sub(x,y))));
   for(const d of g)assign(D,d,t);
   g.add(h);check(g.size===4&&!intersects(g,used),"support overlap");addAll(used,g);G.push(g);holes.push(h);
 }
 const Q=row.rows.flatMap(r=>[0,1,2].map(z=>encode([...r,z]))), realized=new Set([...pairs(Q)].map(([x,y])=>proj(sub(x,y))));
 const g=G[0],h=holes[0], seenH=new Set(), choices=[];
 for(const a of pg){
   if(g.has(a))continue;
   const H=new Set(g);H.add(a);for(const p of g)addAll(H,line(p,a));
   check(H.size===13,"bad host");
   const key=[...H].sort((a,b)=>a-b).join(",");if(seenH.has(key))continue;seenH.add(key);
   if(!seteq(new Set([...H].filter(x=>used.has(x))),g))continue;
   if(!seteq(new Set([...H].filter(x=>realized.has(x))),new Set([...g].filter(x=>realized.has(x)))))continue;
   for(const a of difference(H,g))for(const v of difference(g,new Set([h]))){
     const A=line(h,a), V=line(a,v), tri=addAll(addAll(new Set(g),A),V), S=difference(H,tri);
     check(S.size===4,"bad short cap");
     if(tri.has(1)||intersects(S,used)||[...pairs([...S])].some(([x,y])=>line(x,y).has(1)&&x!==1&&y!==1))continue;
     choices.push({a,v,A:difference(A,new Set([a])),V:difference(V,new Set([v])),S});
   }
 }
 choices.sort((x,y)=>x.v-y.v||x.a-y.a);
 check(choices.length*4===template.signed_placements,"domain mismatch");
 const knownExcluded=new Map(template.excluded.map(x=>[x.case_id,x]));
 const nonlinear=(tab,[x,y,z])=>new Set([x,y,z]).size===3&&[[x,y],[x,z],[y,z]].some(([u,v])=>tab[sub(u,v)]>=0&&tab[sub(u,v)]!==add(x,add(y,z)));
 function close(tab,seed){
   const pts=[...new Set(seed)], set=new Set(pts), joins=[];
   for(let i=0;i<pts.length&&pts.length<28;i++)for(let j=0;j<i&&pts.length<28;j++){
     const x=pts[i],y=pts[j],t=tab[sub(x,y)];if(t<0)continue;
     const z=sub(t,add(x,y));if(!set.has(z)){set.add(z);pts.push(z);joins.push([x,y,z])}
   }
   return {pts,joins};
 }
 function contradiction(tab){
   const a=proof.first_seed,b=proof.second_seed;
   if(!nonlinear(tab,a)||!nonlinear(tab,b))return null;
   const X=close(tab,a),Y=close(tab,b);
   if(X.pts.length===28)return {type:"first-seed-oversized",first:X};
   if(Y.pts.length===28)return {type:"second-seed-oversized",second:Y};
   const common=X.pts.filter(x=>Y.pts.includes(x));
   if(common.length<3)return null;
   const U=close(tab,[...X.pts,...Y.pts]);if(U.pts.length!==28)return null;
   if(common.length>=4||nonlinear(tab,common.slice(0,3)))return {type:"oversized-common-plane",first:X,second:Y,common,joint:U};
   const [x,y,z]=common,t=add(x,add(y,z)), ds=[...pairs(common)].map(([x,y])=>sub(x,y));
   if(ds.some(d=>tab[d]>=0&&tab[d]!==t))return {type:"forced-line-conflict",first:X,second:Y,common,joint:U,defect:t};
   const T=tab.slice();for(const d of ds)assign(T,d,t);
   // A nonnative line whose hole is native forces a closed 9-point affine
   // subspace. Replay all 36 pairs, not just the local classification.
   if(t!==0&&T[t]===0){
     const d=ds[0],W=new Set([0,d,neg[d]].flatMap(u=>[0,t,neg[t]].map(v=>add(u,v))));
     check(W.size===9,"bad support plane");
     const small=[...W].sort((a,b)=>a-b);
     check([...pairs(small)].every(([u,v])=>T[sub(u,v)]>=0&&W.has(sub(T[sub(u,v)],add(u,v)))),"nonclosed support plane");
     const seed=[0,d,t];check(nonlinear(T,seed),"collinear small seed");
     return {type:"forced-nonnative-line-with-native-hole",first:X,second:Y,common,joint:U,defect:t,small,small_seed:seed,pairs:36};
   }
   return null;
 }
 const excluded=[],order=[];let caseID=0;
 for(const {a,v,A,V,S} of choices)for(const sa of [0,1])for(const sv of [0,1]){
   caseID++;const placement=[idx.get(v),idx.get(a),sa,sv];order.push(placement);
   const tab=D.slice();for(const d of A)assign(tab,d,sa?neg[a]:a);for(const d of V)assign(tab,d,sv?neg[v]:v);for(const d of S)assign(tab,d,0);
   if(knownExcluded.has(caseID)){
     const old=knownExcluded.get(caseID);
     check(JSON.stringify(old.placement)===JSON.stringify(placement),"case ID mismatch");
     check(JSON.stringify(old.host.vertex_a)===JSON.stringify(digits(a))&&JSON.stringify(old.host.vertex_v)===JSON.stringify(digits(v)),"host mismatch");
   }
   const witness=contradiction(tab);
   if(witness)excluded.push({case_id:caseID,placement,previously_certified:knownExcluded.has(caseID),witness});
   if(knownExcluded.has(caseID))check(!!witness,"published exclusion did not replay");
 }
 return {sample:227,orbit:0,signed_placements:caseID,distinct_placements:new Set(order.map(x=>x.join(","))).size,previous_exclusions_replayed:excluded.filter(x=>x.previously_certified).length,new_exclusions:excluded.filter(x=>!x.previously_certified).length,unclassified:caseID-excluded.length,excluded,scope:"Only fixed two seed triples, with independently recomputed saturation for each host; no claim about unclassified placements."};
}
const root=dirname(fileURLToPath(import.meta.url));
const names=["rigid-bose-screen.json","k10-factorizations.txt","sample-227-first-host-template.json","sample-227-one-host-obstruction.json"];
const raw=Object.fromEntries(names.map(name=>[name,readFileSync(join(root,name),'utf8')]));
console.log(JSON.stringify(audit(raw),null,2));

#!/usr/bin/env node
import fs from "node:fs";
function hillGeometry(){
 const tris=new Set(['134','136','145','235','246','125','126','234','356','456']),V=729;
 const tern=x=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3),encode=a=>a.reduce((k,x)=>3*k+x,0);
 const digits=Array.from({length:V},(_,i)=>tern(i)),neg=digits.map(a=>encode(a.map(x=>(3-x)%3))),rep=x=>Math.min(x,neg[x]);
 const add=(a,b)=>encode(digits[a].map((x,i)=>(x+digits[b][i])%3));
 const pg=Array.from({length:728},(_,i)=>i+1).filter(x=>x===rep(x)),cap=pg.filter(x=>{const s=digits[x].flatMap((c,i)=>c?[i+1]:[]);return s.length===6?digits[x].filter(x=>x===2).length%2===0:s.length===3&&tris.has(s.join(''));});
 if(cap.length!==56)throw Error('Wrong Hill representation');
 const ix=new Map(cap.map((x,i)=>[x,i])),E=pg.filter(x=>!ix.has(x)),edges=new Map(E.map(x=>[x,[]]));
 for(let j=0;j<56;j++)for(let i=0;i<j;i++)for(const q of [rep(add(cap[i],cap[j])),rep(add(cap[i],neg[cap[j]]))]){if(!edges.has(q))throw Error('Dependence');edges.get(q).push([i,j]);}
 if(E.length!==308||E.some(q=>edges.get(q).length!==10))throw Error('Incorrect secants');
 const parent=Array.from({length:V},(_,i)=>i),root=i=>parent[i]===i?i:parent[i]=root(parent[i]),join=(a,b)=>{parent[root(a)]=root(b);};
 const sign=[],perm=[];for(let b=0;b<32;b++){const v=Array.from({length:6},(_,i)=>(b>>i)&1);if(v.reduce((a,b)=>a+b)%2===0)sign.push(v);}
 function permute(P,rem){if(!rem.length){if([...tris].every(s=>tris.has([...s].map(n=>P[+n-1]+1).sort().join(''))))perm.push(P);return;}for(const c of rem)permute([...P,c],rem.filter(x=>x!==c));}permute([],[0,1,2,3,4,5]);
 for(const permute of perm){const f=a=>rep(encode(permute.map(i=>digits[a][i])));if(!cap.every(x=>ix.has(f(x))))throw Error('Invalid permutation');for(const x of E)join(x,f(x));}
 for(const s of sign){const f=a=>rep(encode(s.map((v,i)=>v?(3-digits[a][i])%3:digits[a][i])));if(!cap.every(x=>ix.has(f(x))))throw Error('Invalid sign');for(const x of E)join(x,f(x));}
 const cls=new Map;for(const q of E){const r=root(q);if(!cls.has(r))cls.set(r,[]);cls.get(r).push(q);}
 return {pg,cap,E,edges,classes:[...cls.values()].map(x=>x.sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]),signed_permutations:sign.length*perm.length};
}


function seven(){
 const n=2187,small=Array.from({length:81},(_,x)=>Array.from({length:81},(_,y)=>{let a=x,b=y,s=0,p=1;while(a||b){s+=((a%3+b%3)%3)*p;a=a/3|0;b=b/3|0;p*=3;}return s;}));
 const plus=(a,b)=>small[a%81][b%81]+81*small[a/81|0][b/81|0],neg=Array.from({length:n},(_,i)=>plus(i,i)),rep=neg.map((z,i)=>Math.min(z,i)),pg=Array.from({length:n},(_,i)=>i).filter(i=>i>0&&i===rep[i]);
 return {V:n,pg,rep,neg,rest:(a,b)=>[rep[plus(a,b)],rep[plus(a,neg[b])]]};
}

function rootedPhysicalOrbits(S,edgeRows,seven,P,k){const M=seven(),id=new Map(M.pg.map((x,i)=>[x,i])),si=new Map(S.map((x,i)=>[x,i])),ex=edgeRows.map(([p,e])=>({p,e})).sort((a,b)=>a.e.length-b.e.length||a.p-b.p);const ix=new Map(ex.map((v,j)=>[v.p,j])),seen=new Set,roots=[];for(let j=0;j<ex.length&&ex[j].e.length<=k;j++){if(seen.has(j))continue;const {p,e}=ex[j],stab=[];for(const A of P){const z=A[id.get(p)];seen.add(ix.get(z));if(z===p)stab.push(A);}
const idx=new Map;for(let i=0;i<e.length;i++)for(let h=0;h<2;h++)idx.set(e[i][h],[i,h]);const transforms=stab.map(A=>e.map(([x])=>idx.get(si.get(A[id.get(S[x])]))));const used=new Uint8Array(1<<e.length),list=[];for(let t=0;t<used.length;t++)if(!used[t]){list.push(t);for(const T of transforms){let v=0;for(let i=0;i<T.length;i++){const [i2,z]=T[i];v|=(((t>>i)&1)^z)<<i2;}used[v]=1;}}
roots.push({index:j,p,secants:e.length,stabilizer:stab.length,orbit_size:P.length/stab.length,accepted:list});}return roots;}
function tradeInput(Ggen,seven,patterns,gens,image,k){const G=Ggen(),M=seven(),dig=Array.from({length:729},(_,x)=>Array.from({length:6},(_,i)=>Math.floor(x/3**(5-i))%3)),enc=v=>v.reduce((s,x)=>s*3+x,0),ng=dig.map(a=>enc(a.map(x=>(3-x)%3))),app=(b,x)=>enc(dig[x].map((_,i)=>dig[x].reduce((s,t,j)=>s+t*dig[b[j]][i],0)%3));
const caps=patterns.map(p=>{const H=new Set(p.missing_double_fibres);return G.cap.flatMap(x=>H.has(x)?[3*x]:[3*x+1,3*x+2]).concat(p.new_singleton_fibres.map(x=>3*x)).map(x=>M.rep[x]).sort((a,b)=>a-b);});const S=caps[0],old=new Set(S),other=new Set(caps[1]),f=(b,s,x)=>M.rep[3*app(b,Math.floor(x/3))+(x%3)*s%3];if(old.size!==112||other.size!==112||!S.every(x=>other.has(f(image,1,x))))throw Error('Ambiguous switched-cap equivalence');const units=[243,81,27,9,3,1],group=[units],lookup=new Set([units.join(',')]);for(const b of group)for(const a of gens){let v=b.map(x=>app(a,x));if(v[0]>ng[v[0]])v=v.map(x=>ng[x]);const m=v.join(',');if(!lookup.has(m)){lookup.add(m);group.push(v);}}
if(group.length!==960)throw Error('Wrong coordinate group');const idx=new Map(M.pg.map((x,i)=>[x,i])),sym=[];for(const b of group)for(const s of [1,2]){const p=M.pg.map(x=>f(b,s,x));if(new Set(p).size!==1093||!S.every(x=>old.has(p[idx.get(x)])))throw Error('Invalid physical point transformation');sym.push(p);}
const all=Array.from({length:2187},()=>[]);for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)for(const q of M.rest(S[i],S[j])){if(old.has(q))throw Error('Three collinear');all[q].push([i,j]);}
const E=M.pg.filter(x=>!old.has(x)).map(x=>[x,all[x]]);const A=rootedPhysicalOrbits(S,E,seven,sym,k);return {S,E,A,ambient_points:M.pg.length,verified_point_group:sym.length,equivalent_switch_patterns:2};}
function physicalTradeCheck(S,edges,seven,k,anchors,begin=0,end=Infinity,limit=0){const G=seven(),ext=edges.map(([p,e])=>({p,e})).sort((a,b)=>a.e.length-b.e.length||a.p-b.p),idx=new Int16Array(2187).fill(-1);S.forEach((x,i)=>idx[x]=i);
const cand=ext.map((x,i)=>i).filter(j=>ext[j].e.length<=k),N=ext.length,olds=new Int16Array(2*N*N).fill(-1),cross=new Uint16Array(2*N*N);
for(const i of cand)for(const j of cand)if(j<i){const [a,b]=G.rest(ext[i].p,ext[j].p);for(const p of [2*(i*N+j),2*(j*N+i)]){olds[p]=idx[a];olds[p+1]=idx[b];cross[p]=a;cross[p+1]=b;}}
const gone=new Uint8Array(S.length),forbid=new Int16Array(2187),must=[],taken=[],touch=new Int32Array(S.length),seen=new Set(),examples=[],histo={};let tick=0;
const stats={anchors:0,transversals:0,nodes:0,feasible_removal_sets:0,physical_caps:0,limited:false};function add(x){gone[x]=1;taken.push(x);}function undo(n){while(taken.length>n)gone[taken.pop()]=0;}
function join(j,dir){for(const i of must){const h=2*(i*N+j);forbid[cross[h]]+=dir;forbid[cross[h+1]]+=dir;}}
function need(j,rem,details){if(forbid[ext[j].p])return rem+1;if(tick===2000000000){touch.fill(0);tick=0;}const stamp=++tick;let req=0;for(const i of must){if(i===j)continue;const p=2*(i*N+j);for(let h=p;h<p+2;h++){const x=olds[h];if(x>=0&&!gone[x]&&touch[x]!==stamp){touch[x]=stamp;req++;if(req>rem)return req;if(details)details.fixed.push(x);}}}for(const e of ext[j].e){if(e.every(x=>!gone[x]&&touch[x]!==stamp)){req++;if(req>rem)return req;if(details)details.pairs.push(e);}}return req;}
function branchPairs(pairs,i,visit){if(i===pairs.length){visit();return;}const n=taken.length;for(const x of pairs[i]){add(x);branchPairs(pairs,i+1,visit);undo(n);}}
function finalize(ready){const key=taken.slice().sort((a,b)=>a-b).join(',');if(seen.has(key))return;seen.add(key);stats.feasible_removal_sets++;const qs=cand.filter(j=>ext[j].e.every(e=>gone[e[0]]||gone[e[1]])).map(j=>ext[j].p),fixed=S.filter((x,i)=>!gone[i]),set=new Set(fixed),chosen=[];
function search(b){if(chosen.length===k){stats.physical_caps++;const sz=new Map;for(const p of [...fixed,...chosen]){const q=G.rep[3*(p/3|0)]/3;sz.set(q,(sz.get(q)||0)+1);}const doubled=[...sz.values()].filter(x=>x===2).length;histo[doubled]=(histo[doubled]||0)+1;if(examples.length<5)examples.push({removed:taken.map(i=>S[i]).sort((a,b)=>a-b),added:[...chosen],double_in_reference_projection:doubled});if(limit&&stats.physical_caps>=limit)stats.limited=true;return;}
for(let p=b;p<=qs.length-k+chosen.length&&!stats.limited;p++){const y=qs[p];if(chosen.some(x=>G.rest(x,y).some(z=>set.has(z))))continue;chosen.push(y);set.add(y);search(p+1);set.delete(y);chosen.pop();}}search(0);}
function visit(candidates,lower){if(stats.limited)return;stats.nodes++;const rem=k-taken.length,ready=[],live=[];for(const j of candidates){const n=need(j,rem,null);if(!n)ready.push(j);else if(n<=rem)live.push(j);}if(ready.length+live.length<k)return;if(!rem){if(ready.length>=k)finalize(ready);return;}
if(ready.length>=k){function spare(last){if(taken.length===k){const all=cand.filter(j=>ext[j].e.every(e=>gone[e[0]]||gone[e[1]]));finalize(all);return;}for(let x=last;x<S.length&&!stats.limited;x++)if(!gone[x]){const n=taken.length;add(x);spare(x+1);undo(n);}}spare(0);}
for(const j of live){if(j<lower||stats.limited)continue;const f={fixed:[],pairs:[]};if(need(j,rem,f)>rem)continue;const n=taken.length;for(const x of f.fixed)add(x);join(j,1);must.push(j);branchPairs(f.pairs,0,()=>visit([...ready,...live],j+1));must.pop();join(j,-1);undo(n);}}
for(const a of anchors){if(a.secants>k||a.index<begin||a.index>=end||stats.limited)continue;stats.anchors++;const i=a.index;for(const code of a.accepted){if(stats.limited)break;must.push(i);for(let j=0;j<a.secants;j++)add(ext[i].e[j][code>>j&1]);stats.transversals++;visit(cand,0);undo(0);must.pop();}}
return {distance:k,stats,histogram_by_reference_double_fibres:histo,examples};}
const [input,output,from="5",to="14",limit="0"]=process.argv.slice(2);
if(!input||!output)throw Error("Usage: node switched-cap-physical-trades-v2.mjs hill-distance-16.json OUTPUT [first] [last] [positive_limit]");
const GENS=[[243,81,54,18,6,2],[243,162,54,9,3,1],[243,1,6,9,54,81],[81,27,243,2,9,6],[335,528,142,587,112,294]],ISO=[324,405,8,7,63,36];
const base=tradeInput(hillGeometry,seven,JSON.parse(fs.readFileSync(input,"utf8")).patterns,GENS,ISO,Number(to)),rows=[];
for(let k=Number(from);k<=Number(to);k++){const r=physicalTradeCheck(base.S,base.E,seven,k,base.A,0,Infinity,Number(limit));rows.push(r);fs.writeFileSync(output,JSON.stringify({geometry:{switch_patterns:2,verified_ambient_collineations:base.verified_point_group,quotient_columns_for_equivalence:ISO,smallest_exterior_secant_count:Math.min(...base.E.map(t=>t[1].length))},rows})+"\n");console.log(JSON.stringify([k,r.stats]));}

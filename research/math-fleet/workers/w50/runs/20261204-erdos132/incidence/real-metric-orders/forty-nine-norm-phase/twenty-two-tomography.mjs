import {field7} from './nineteen-line-projections.mjs';
import {profiles, restrictRows, quartets} from './twenty-line-marginals.mjs';
import {fixedLift} from './fixed-support-lifts.mjs';

// Centered row moments are unchanged by translation after normalizing the digit centroid.
function reconstruct(tuples,n){
 function orderedCount(q,all){const rows=restrictRows(q,all,n).filter(o=>o.a.length),sums=new Map(),encode=(a,b,c)=>a*65536+(b+120)*256+c+120;
 for(const a of rows)for(const b of rows){const u=a.q,v=b.q,ord=u[0]+v[0];if(ord>q[0]-2*Math.abs(21-n))continue;const i=encode(ord,u[1]+v[1],u[2]+v[2]);sums.set(i,(sums.get(i)||0)+a.a.length*b.a.length);}
 const sumKey=encode(q[0],q[1]+120,q[2]+120);let r=0;for(const [k,c] of sums)r+=c*(sums.get(sumKey-k)||0);return r;
 }

 const F=field7(),V=Array.from({length:49},(_,i)=>i), normals=[1,3].map(h=>V.filter(u=>F.norm(u)===h&&u<F.neg(u))), power=(x,n)=>F.mod(x**n),rows=profiles(n);
 const P=[];function perm(s){if(s.length===4){P.push(s);return;}for(let i=0;i<4;i++)if(!s.includes(i))perm([...s,i]);}perm([]);
 let active=[];for(const r of rows){r.a=[];for(const v of r.rows)if(v.reduce((s,n,i)=>s+n*i,0)%7===0){
   const id=active.length, moments=[2,3].map(k=>F.mod(v.reduce((s,n,i)=>s+n*i**k,0)));
   r.a.push(id);active.push({v,moments});
 }}
 const pos=normals.map(us=>us.map(u=>V.map(z=>F.dot(u,z))));
 function codes(us,k){const m=new Int32Array(2401).fill(-1);for(let s=0;s<7**(k+1);s++){
  const coeff=Array.from({length:k+1},(_,i)=>Math.floor(s/7**i)%7);
  const ys=us.map(u=>F.mod(coeff.reduce((tot,c,i)=>tot+c*F.x(u)**i*F.y(u)**(k-i),0)));
  const j=ys.reduce((h,x)=>h*7+x,0);if(m[j]>=0)throw Error('interpolation columns');m[j]=s;
 }return m;}
 const code=normals.map(us=>[codes(us,2),codes(us,3)]);
 function loop(groups,idx,work){let num=0,comp=0;
  for(const group of groups)for(const pp of P){
    if(pp.some((k,i)=>pp.slice(i+1).some(j=>j<k&&group[k]===group[j])))continue;
    const choices=pp.map(i=>group[i].a);
    for(const a of choices[0])for(const b of choices[1])for(const c of choices[2])for(const d of choices[3]){
     num++;const x=active[a].moments,y=active[b].moments,z=active[c].moments,w=active[d].moments;
     const m2=code[idx][0][((x[0]*7+y[0])*7+z[0])*7+w[0]];if(m2<0)continue;comp++;
     const m3=code[idx][1][((x[1]*7+y[1])*7+z[1])*7+w[1]];
     work(m2*2401+m3,[a,b,c,d]);
    }
  }return [num,comp];}
 function projection(idx,c){return V.map(x=>c.reduce((s,k,i)=>s+active[k].v[pos[idx][i][x]],0));}
 const out=[],supports=[];
 const byValues=new Map(active.map((r,i)=>[r.v.join(),i])), flip=active.map(r=>byValues.get([r.v[0],...r.v.slice(1).reverse()].join()));
 const maps=normals.map(us=>[0,1].flatMap(b=>V.filter(t=>F.norm(t)===1).map(t=>us.map(u=>{const x=F.mul(t,b?F.conj(u):u),i=us.indexOf(x);return i>=0?{i,sign:1}:{i:us.indexOf(F.neg(x)),sign:-1};}))));
 function representative(rows,idx){for(const trans of maps[idx])for(let i=0;i<4;i++){const z=trans[i],y=z.sign===1?rows[z.i]:flip[rows[z.i]];if(y<rows[i])return false;if(y>rows[i])break;}return true;}
 const actions=[0,1].flatMap(b=>V.filter(t=>F.norm(t)===1).map(t=>V.map(x=>F.mul(t,b?F.conj(x):x))));
 const rep=S=>actions.map(a=>S.map(x=>a[x]).sort((x,y)=>x-y).join(',')).sort()[0];
 const evals=normals.map(us=>[2,3].map(k=>Array.from({length:7**(k+1)},(_,s)=>us.map(u=>{
 const coeff=Array.from({length:k+1},(_,i)=>Math.floor(s/7**i)%7);
 return F.mod(coeff.reduce((z,c,i)=>z+c*F.x(u)**i*F.y(u)**(k-i),0));
 }))));
 const myQ=[];for(const row of rows)for(const k of row.a)myQ[k]=row.q;
 for(const [E,queries] of tuples){const totals=queries.map(q=>orderedCount(q,rows)),first=totals[0]<totals[1]?0:1,second=1-first,map=new Map();const Q=quartets(queries[first],rows,n);let matches=0,valid=0;const orbits=new Set();
  const a=loop(Q.groups,first,(key,r)=>{if(!representative(r,first))return;if(!map.has(key))map.set(key,[]);map.get(key).push(r);});
  if(a[0]!==totals[first])throw Error("row counts "+a[0]+" "+totals);const target=queries[second],opts=Array.from({length:49},()=>[]);let bipartite=0;
 for(const row of restrictRows(target,rows,n))for(const k of row.a){const z=active[k].moments;opts[7*z[0]+z[1]].push(k);}
 const encode=(a,b,c)=>a*65536+(b+120)*256+c+120;
 for(const [signature,hit] of map){const sq=evals[second][0][Math.floor(signature/2401)],cu=evals[second][1][signature%2401];
 const L=sq.map((x,j)=>opts[x*7+cu[j]]);if(L.some(v=>!v.length))continue;
 const pm=new Map();
 for(const i of L[0])for(const j of L[1]){const a=myQ[i],b=myQ[j];if(a[0]+b[0]>target[0]-2*(21-n))continue;
 const k=encode(target[0]-a[0]-b[0],target[1]-a[1]-b[1],target[2]-a[2]-b[2]);if(!pm.has(k))pm.set(k,[]);pm.get(k).push([i,j]);}
 for(const i of L[2])for(const j of L[3]){bipartite++;const a=myQ[i],b=myQ[j],q=pm.get(encode(a[0]+b[0],a[1]+b[1],a[2]+b[2]));
 if(!q)continue;for(const ij of q){const r=[...ij,i,j],p=projection(second,r);matches+=hit.length;
 for(const v of hit){let ok=true,S=[];for(const y of V){const tot=p[y]+v.reduce((s,k,i)=>s+active[k].v[pos[first][i][y]],0);if(tot===n+7)S.push(y);else if(tot!==n){ok=false;break;}}
 if(ok){if(S.length!==n)throw Error('tomographic inversion');valid++;orbits.add(rep(S));}}
 }}
 }
 for(const s of orbits)supports.push({E,S:s.split(",").map(Number)});out.push({E,first,orbits:orbits.size,groups:Q.groups.length,orderedCounts:totals,firstCentered:a[0],quadratic:a[1],signatures:map.size,bipartite,matchingMoments:matches,reconstructed:valid});
 }
 return {normals,profiles:rows.length,centeredRows:active.length,out,supports};
}
export function inputKeys(all,n=22){
 const H=[1,2,3,4,5,6],F=field7(),V=Array.from({length:49},(_,i)=>i),normal=[1,3].map(h=>V.filter(x=>F.norm(x)===h)),dif=H.map(h=>V.find(x=>F.norm(x)===h));
 const cof=normal.map(us=>[0,1,2].map(j=>dif.map(d=>us.filter(u=>F.dot(u,d)===j).length)));
 const m=new Map();for(const r of all)for(const {E,d} of r.cases){
 const perms=H.map(g=>[0,...H.map(h=>E[h*g%7])]),key=perms.map(t=>t.join()).sort()[0];
 if(!m.has(key)){const C=key.split(',').map(Number),q=cof.map(v=>v.map((w,j)=>(j===0?4*n:0)-4*(6*n-63)+w.reduce((s,k,i)=>s+k*C[i+1],0)));
 m.set(key,{E:C,queries:q,where:[]});}const o=m.get(key);
 for(let i=0;i<6;i++)if(perms[i].join()===key){const g=i+1,b=[0,...H.map(h=>r.b[g*h%7])],dn=H.find(h=>h*g%7===d);if(!o.where.some(x=>x.d===dn&&x.b.join()===b.join()))o.where.push({b,d:dn});}}
 return [...m.values()].sort((a,b)=>a.E.join()<b.E.join()?-1:1);
}
export function solveBlock(inputs,n=22){
 const v=reconstruct(inputs.map(z=>[z.E,z.queries]),n),by=new Map(inputs.map(t=>[t.E.join(),t])),tab=new Map(v.out.map(x=>[x.E.join(),{E:x.E,orbits:x.orbits,centered:x.firstCentered,matching:x.matchingMoments,checks:0,maxDim:0,maxNodes:0,open:[]}]));
 for(const {E,S} of v.supports){const key=E.join(),out=tab.get(key),B=new Map(by.get(key).where.map(x=>[x.b.join(),x.b]));for(const b of B.values()){
 const t=fixedLift(S,b);out.checks++;out.maxDim=Math.max(t.dim,out.maxDim);out.maxNodes=Math.max(...t.results.map(x=>x.nodes),out.maxNodes);
 if(t.results.some(x=>x.ok))out.open.push({S,b,t});
 }}return [...tab.values()];
}

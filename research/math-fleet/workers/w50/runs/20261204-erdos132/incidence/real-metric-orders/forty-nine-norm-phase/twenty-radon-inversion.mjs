import {readFileSync} from 'node:fs';
import {field7} from './nineteen-line-projections.mjs';
function profiles(n){const all=[];function rec(v,s){if(v.length===6){if(s>=0&&s<=7)take([...v,s]);return;}for(let i=Math.max(0,s-7*(6-v.length));i<=Math.min(s,7);i++)rec([...v,i],s-i);}
 const by=new Map();function take(a){const b=a.map(m=>m-3),q=[0,1,2].map(j=>b.reduce((u,x,i)=>u+x*b[(i+j)%7],0)),k=q.join();if(!by.has(k)){const o={q,b,rows:[]};by.set(k,o);all.push(o);}by.get(k).rows.push(a);}
 rec([],n);return all;}
function restrictRows(q,all,n){const rm=(n-21)**2,mn=21-n;const waves=[[10000,6235,-2225,-9010,-9010,-2225,6235],[10000,-2225,-9010,6235,6235,-9010,-2225],[10000,-9010,6235,-2225,-2225,6235,-9010]],wt=waves.map(v=>[0,1,2,3].map(k=>(k?2:1)*v.reduce((n,x,i)=>n+x*v[(i+k)%7],0))),four=[...q,(4*rm-q[0])/2-q[1]-q[2]];return all.filter(o=>{const [r,a,b]=o.q;const z=[r,a,b,(rm-r)/2-a-b];return r<=q[0]-3*mn&&wt.every(w=>w.reduce((t,c,i)=>t+c*(four[i]-z[i]),0)>=0);});}
function quartets(q,all,n){const poss=restrictRows(q,all,n);const key=(a,b,c)=>a*40000+(b+100)*200+c+100;
 const pair=new Map();for(let i=0;i<poss.length;i++)for(let j=i;j<poss.length;j++){const x=poss[i].q,y=poss[j].q;if(x[0]+y[0]>q[0]-2*(21-n))continue;
 const k=key(x[0]+y[0],x[1]+y[1],x[2]+y[2]);if(!pair.has(k))pair.set(k,[]);pair.get(k).push([i,j]);}
 let groups=[],rows=0;for(let i=0;i<poss.length;i++)for(let j=i;j<poss.length;j++){const x=poss[i].q,y=poss[j].q;
 for(const [a,b] of pair.get(key(q[0]-x[0]-y[0],q[1]-x[1]-y[1],q[2]-x[2]-y[2]))||[])if(a>=j){groups.push([poss[i],poss[j],poss[a],poss[b]]);rows+=poss[i].rows.length*poss[j].rows.length*poss[a].rows.length*poss[b].rows.length;}}
 return {poss:poss.length,groups,rows};}
function reconstruct(tuples,n){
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
 const evals=normals.map(us=>[2,3].map(k=>Array.from({length:7**(k+1)},(_,s)=>us.map(u=>{
 const coeff=Array.from({length:k+1},(_,i)=>Math.floor(s/7**i)%7);
 return F.mod(coeff.reduce((z,c,i)=>z+c*F.x(u)**i*F.y(u)**(k-i),0));
 }))));
 const myQ=[];for(const row of rows)for(const k of row.a)myQ[k]=row.q;
 for(const [E,queries] of tuples){const Q=queries.map(q=>quartets(q,rows,n)),first=Q[0].rows<Q[1].rows?0:1,second=1-first,map=new Map();let matches=0,valid=0;
  const a=loop(Q[first].groups,first,(key,r)=>{if(!map.has(key))map.set(key,[]);map.get(key).push(r);});
  const target=queries[second],opts=Array.from({length:49},()=>[]);let bipartite=0;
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
 if(ok){if(S.length!==n)throw Error('tomographic inversion');valid++;supports.push({E,S});}}
 }}
 }
 out.push({E,first,groups:Q.map(x=>x.groups.length),firstCentered:a[0],quadratic:a[1],signatures:map.size,bipartite,matchingMoments:matches,reconstructed:valid});
 }
 return {normals,profiles:rows.length,centeredRows:active.length,out,supports};
}
function forceRows(S,U){
 const F=field7(),n=S.length,rows=[],indices=new Map(S.map((q,i)=>[q,i]));let basis=[],eqs=[];
 const abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
 function primitive(x){const g=x.reduce((a,b)=>gcd(a,b),0n);return g?x.map(y=>y/g):x;}
 function ins(system,a){let w=a;for(let i=0;i<w.length;i++)if(w[i]){let o=system[i];if(!o){system[i]=primitive(w);return;}const l=w[i],r=o[i];w=primitive(w.map((c,j)=>r*c-l*o[j]));}}
 function ker(A,n){const out=[];for(let i=0;i<n;i++)if(!A[i]){let v=Array(n).fill(0n);v[i]=1n;for(let k=n-1;k>=0;k--)if(A[k]){const z=A[k],rhs=z.reduce((s,c,j)=>j>k?s+c*v[j]:s,0n);v=v.map(x=>x*z[k]);v[k]=-rhs;v=primitive(v);}out.push(v);}return out;}
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
 const x=F.sub(S[b],S[a]),y=F.sub(S[c],S[a]);if(!U.includes(F.norm(x))||!U.includes(F.norm(y))||!F.mod(F.x(x)*F.y(y)-F.y(x)*F.x(y)))continue;const d=indices.get(F.add(S[b],y));if(d===undefined||d<=a)continue;
 let v=Array(n).fill(0n);v[a]=v[d]=1n;v[b]=v[c]=-1n;ins(basis,v.slice(1));eqs.push([a,b,c,d]);}
 const K=ker(basis,n-1),C=S.map((_,i)=>K.map(x=>i?x[i-1]:0n)),p=K.length,L=new Map(),G=[],N=p*(p+1)/2,eqrows=[];
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
 const h=F.norm(F.sub(S[i],S[j]));if(!U.includes(h))continue;
 const v=C[i].map((x,k)=>x-C[j][k]),a=[];for(let k=0;k<p;k++)for(let l=0;l<=k;l++)a.push((k===l?1n:2n)*v[k]*v[l]);
 if(L.has(h))ins(G,a.map((x,k)=>x-L.get(h)[k]));else L.set(h,a);eqrows.push([i,j,h]);}
 const GK=ker(G,N);return {parallelograms:eqs.length,p,coords:C.map(r=>r.map(Number)),gramFree:GK.length,mat:GK.map(r=>r.map(Number)),gramRows:G.map(r=>r?.map(Number)),hueRows:[...L].map(([h,v])=>[h,v.map(Number)])};
}
const data=JSON.parse(readFileSync(new URL('./twenty-nine-mask-projections.json',import.meta.url),'utf8'))['234'];
const result=reconstruct(data.map(z=>[z.E,z.queries]),20),F=field7(),units=Array.from({length:49},(_,i)=>i).filter(i=>F.norm(i)===1),seen=new Set(),groups=[],key=L=>L.slice().sort((a,b)=>a-b).join(',');
for(const {E,S} of result.supports){
 const counts=Array(7).fill(0);for(let i=0;i<S.length;i++)for(let j=0;j<i;j++)counts[F.norm(F.sub(S[i],S[j]))]++;
 if(counts.join()!==E.join()||S.reduce((s,x)=>F.add(s,x),0)!==0)throw Error('support histogram');
 if(seen.has(key(S)))continue;let orbit=0;for(const u of units)for(const flip of [false,true]){const s=key(S.map(x=>F.mul(u,flip?F.conj(x):x)));if(!seen.has(s)){seen.add(s);orbit++;}}
 const ob=forceRows(S,[2,3,4]),p=new Map;let collision=null;
 for(const [i,c] of ob.coords.entries()){const k=c.join();if(p.has(k)){collision=[p.get(k),i];break;}p.set(k,i);}
 if(!collision&&ob.gramFree)throw Error('unresolved orbit');
 groups.push({E,S,orbit,parallelograms:ob.parallelograms,freeVectors:ob.p,collision,gramFree:ob.gramFree,gramRows:collision?undefined:ob.gramRows});
}
if(result.supports.length!==1000||seen.size!==1000||groups.length!==65)throw Error('inversion census');
console.log(JSON.stringify({profiles:result.out,groups},null,2));
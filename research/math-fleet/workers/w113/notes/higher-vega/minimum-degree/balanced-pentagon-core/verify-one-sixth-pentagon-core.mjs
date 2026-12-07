import {readFileSync} from 'node:fs';
function geometry(){
const ck=(v,s)=>{if(!v)throw Error(s);},idx=[0,1,2,3,4],edge=(i,j)=>[1,4].includes(Math.abs(i-j));
const nonedges=idx.flatMap(i=>idx.filter(j=>i<j&&!edge(i,j)).map(j=>[i,j])),pol=[];
for(const a of idx)for(const b of idx.filter(i=>i>a))for(const c of idx.filter(i=>i!==a&&i!==b)){
 const u=idx.map(i=>i===a||i===b?2:i===c?1:0);
 const price=idx.map(i=>idx.reduce((s,j)=>s+(edge(i,j)?u[j]:0),0));
 if(u.reduce((s,x,i)=>s+x*price[i],0)!==4)continue;
 const [i,j,k]=idx.slice().sort((a,b)=>price[a]-price[b]);
 ck(!edge(i,j)&&!edge(i,k)&&edge(j,k)&&price[i]===0&&price[j]===1&&price[k]===2,'incorrect cheap half');
 pol.push({i,j,k,u});
}
ck(pol.length===10&&new Set(pol.map(p=>p.i*5+p.j)).size===10,'missing directed nonedge');
const dirs=pol.map(p=>idx.map(i=>2*+(i===p.i)+ +(i===p.j)));
const reduce=(v,h)=>v.slice(0,4).map(x=>x-v[4]).concat(h);
const rows=dirs.map(v=>reduce(v,1)).concat(nonedges.map(([i,j])=>reduce(idx.map(k=>+(k===i||k===j)),0)));
const det=M=>M.length===1?M[0][0]:M[0].reduce((s,x,i)=>s+(-1)**i*x*det(M.slice(1).map(r=>r.filter((_,j)=>i!==j))),0);
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),vv=new Map();
for(let a=0;a<15;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
 const R=[a,b,c,d].map(i=>rows[i]),A=R.map(r=>r.slice(0,4)),m=det(A);if(!m)continue;
 let z=idx.slice(0,4).map(j=>det(A.map((r,k)=>r.map((x,t)=>t===j?R[k][4]:x))));
 z.push(-z.reduce((s,x)=>s+x,0));if(m<0)z=z.map(x=>-x);const den=Math.abs(m);
 if(dirs.some(r=>r.reduce((s,x,i)=>s+x*z[i],0)>den))continue;
 const g=[den,...z].reduce(gcd);const v=z.map(x=>x/g).concat(den/g);vv.set(v.join(','),v);
}
const Z=[...vv.values()];ck(Z.length===136,'incorrect cut vertex count');
// The nontrivial chamber has M <= 17/190.
const bank=Z.map(z=>{
 const d=z[5],W=z.slice(0,5).map(x=>38*d+17*x),S=W.reduce((s,x)=>s+x,0);
 ck(S===190*d&&W.every(x=>x>0)&&nonedges.every(([i,j])=>2*(W[i]+W[j])<S),'vertex outside the low-imbalance chamber');
 const Y=pol.map(p=>idx.map(i=>i===p.i||i===p.j?2*W[i]:i===p.k?S-2*W[p.i]-2*W[p.j]:0));
 ck(Y.every(y=>y.reduce((s,x)=>s+x,0)===S&&y.every((x,i)=>0<=x&&x<=2*W[i])),'false class half');
 return {W:W.map(BigInt),S:BigInt(S),Y:Y.map(y=>y.map(BigInt))};
});
const ids=new Map(Z.map((z,i)=>[z.join(),i])),syms=[-1,1].flatMap(s=>idx.map(a=>idx.map(j=>(s*j+a+5)%5)));
const orbit=Z.map(z=>syms.map(s=>ids.get(s.map(i=>z[i]).concat(z[5]).join())));
ck(orbit.every(r=>r.length===10&&r.every(Number.isInteger)),'pentagon symmetry of cut rays');
for(const s of syms){ck(idx.every(i=>idx.every(j=>edge(i,j)===edge(s[i],s[j]))),'lost pentagon edge');
ck(pol.every(p=>pol.some(q=>q.i===s[p.i]&&q.j===s[p.j]&&q.k===s[p.k]&&idx.every(i=>q.u[s[i]]===p.u[i]))),'lost half policy');}
const owners=new Map();let pairs=0;for(let a=0;a<Z.length;a++)for(let b=0;b<=a;b++)if(nonedges.every(([i,j])=>(Z[a][i]+Z[a][j])*(Z[b][i]+Z[b][j])>=0)){
 const keys=orbit[a].map((x,k)=>Math.max(x,orbit[b][k])*Z.length+Math.min(x,orbit[b][k])),rep=Math.min(...keys);owners.set(rep,(owners.get(rep)||0)+1);pairs++;}
ck(pairs===2661&&owners.size===292,'polarized sign-chamber coverage');
return {Z,bank,owners,pol,nonedges,idx,edge};
}

function pricingModel(){
 const I=[0,1,2,3,4],e=(i,j)=>[1,4].includes(Math.abs(i-j)),pairs=I.flatMap(i=>I.filter(j=>e(i,j)).map(j=>[i,j])),non=I.flatMap(i=>I.filter(j=>i<j&&!e(i,j)).map(j=>[i,j])),adj=I.flatMap(i=>I.filter(j=>i<j&&e(i,j)).map(j=>[i,j])),idx=(p,i,j)=>p.findIndex(([a,b])=>(a===i&&b===j)||(a===j&&b===i)),theta=(l,h)=>pairs.findIndex(([a,b])=>a===l&&b===h),internal=l=>10+l,external=(l,m)=>15+idx(non,l,m),missing=(l,h)=>20+idx(adj,l,h),A=[],b=[];
 function addRow(entries,cap){const z=Array(25).fill(0);for(const [i,k] of entries)z[i]+=k;A.push(z);b.push(cap);}
 for(let i=0;i<25;i++)addRow([[i,i>=10&&i<15?2:1]],1);
 for(const [l,h] of pairs){addRow([[internal(l),1],[theta(l,h),-2]],0);addRow([[internal(l),1],[missing(l,h),-2]],0);}
 for(const [l,m] of non){const h=I.find(j=>e(j,l)&&e(j,m));addRow([[external(l,m),1],[theta(l,h),-1],[theta(m,h),-1]],0);addRow([[external(l,m),1],[missing(l,h),-1],[missing(m,h),-1]],0);}
 function graphEdge(i,j){if(i===j)return [internal(i),1,0];if(e(i,j))return [missing(i,j),-1,1];return [external(i,j),1,0]}
 for(let i=0;i<5;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){let cap=2;const terms=[];for(const [a,b] of [[i,j],[j,k],[k,i]]){const [v,s,c]=graphEdge(a,b);terms.push([v,s]);cap-=c;}addRow(terms,cap)}
 for(let m=1;m<32;m++){const J=I.filter(j=>m>>j&1),terms=[];let cap=J.length**2;for(const j of J)for(const k of J){const [v,s,c]=graphEdge(j,k);terms.push([v,2*s]);cap-=2*c;}if(cap>=0)addRow(terms,cap);else throw Error('baseline violates Mantel')}
 return {A,b,pairs,non,adj};
}
function coefficients(g,model,a,b){const {bank,pol,idx,edge,nonedges}=g,p=bank[a],q=bank[b];const T=l=>50n*pol.reduce((s,_,j)=>s+p.Y[j][l]*q.Y[j][l],0n),C=(l,m)=>50n*pol.reduce((s,_,j)=>s+p.Y[j][l]*q.Y[j][m]+p.Y[j][m]*q.Y[j][l],0n),D=(l,h)=>5n*pol.reduce((s,k,j)=>s+BigInt(k.u[h])*(p.Y[j][l]*q.S+q.Y[j][l]*p.S),0n);const skew=16n*nonedges.reduce((s,[i,j])=>s+(5n*(p.W[i]+p.W[j])-2n*p.S)*(5n*(q.W[i]+q.W[j])-2n*q.S),0n);return {c:model.pairs.map(([l,h])=>-19n*D(l,h)).concat(idx.map(l=>2n*T(l)),model.non.map(([l,h])=>2n*C(l,h)),model.adj.map(([l,h])=>-2n*C(l,h))),rhs:2n*skew};}
function checkPacket(duals){
 const geo=geometry(),model=pricingModel(),seen=new Set();let terms=0,strict=0;
 if(duals.length!==geo.owners.size)throw Error('missing orbit');
 for(const [key,den,termsHere] of duals){
  if(!Number.isInteger(key)||!geo.owners.has(key)||seen.has(key))throw Error('bad polarized key');seen.add(key);
  if(!/^[1-9][0-9]*$/.test(den)||!Array.isArray(termsHere))throw Error('invalid dual denominator');
  const {c,rhs}=coefficients(geo,model,Math.floor(key/geo.Z.length),key%geo.Z.length),d=BigInt(den),aggregate=c.map(()=>0n),used=new Set();let budget=0n;
  for(const [i,weight] of termsHere){if(!Number.isInteger(i)||i<0||i>=model.A.length||used.has(i)||!/^[1-9][0-9]*$/.test(weight))throw Error('invalid physical inequality coefficient');
   used.add(i);const w=BigInt(weight);budget+=w*BigInt(model.b[i]);model.A[i].forEach((a,j)=>aggregate[j]+=w*BigInt(a));}
  if(aggregate.some((v,i)=>v<d*c[i])||budget>d*rhs)throw Error('false density certificate');
  terms+=termsHere.length;if(budget<d*rhs)strict++;
 }
 if(seen.size!==292||terms!==7167||19*17*200!==17*2*190*10||4*(2*2+19)!==2*2*23||6*19>=115)throw Error('incomplete basis count or transition');
 return {classDensityVariables:25,validLinearConstraints:model.A.length,cutVertices:geo.Z.length,polarizedPairs:[...geo.owners.values()].reduce((s,x)=>s+x,0),symmetryRepresentatives:seen.size,nonnegativeIntegerDualTerms:terms,strictDualObjectives:strict,thresholdMass:[19,115],interpolationRadius:[4,23],strictEqualityCorollaryMass:[1,6]};
}

const rows=JSON.parse(readFileSync(new URL('one-sixth-density-duals.json',import.meta.url),'utf8'));
console.log(JSON.stringify(checkPacket(rows)));

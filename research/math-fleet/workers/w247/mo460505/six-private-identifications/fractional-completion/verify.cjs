'use strict';

function insertGroup(gs,add){const members=new Set(add),skip=new Set();let hit=true;while(hit){hit=false;for(let i=0;i<gs.length;i++)if(!skip.has(i)){let n=0;for(let x of gs[i])if(members.has(x))n++;if(n>=2){for(let x of gs[i])members.add(x);if(members.size>6)return null;skip.add(i);hit=true;}}}return [...gs.filter((_,i)=>!skip.has(i)),[...members].sort((a,b)=>a-b)];}

function directionCandidates(shadow){
 const open=shadow.filter(r=>r.length<6),complete=shadow.filter(r=>r.length===6),blocked=new Uint8Array(67*67),owner=new Int16Array(67*67).fill(-1);
 for(const r of complete)for(let i=0;i<6;i++)for(let j=0;j<i;j++)blocked[67*r[i]+r[j]]=blocked[67*r[j]+r[i]]=1;
 for(let h=0;h<open.length;h++)for(let i=0;i<open[h].length;i++)for(let j=0;j<i;j++)owner[67*open[h][i]+open[h][j]]=owner[67*open[h][j]+open[h][i]]=h;
 const candidates=[],set=new Set(),byGroup=open.map(()=>[]);
 for(let h=0;h<open.length;h++){const init=open[h],others=Array.from({length:66},(_,i)=>i+1).filter(d=>!init.includes(d)&&init.every(v=>!blocked[67*d+v])),live=init.slice();
  function grow(pos){if(live.length===6){const full=live.slice().sort((a,b)=>a-b),k=full.join(',');if(set.has(k))return;const ids=new Set();for(let i=1;i<6;i++)for(let j=0;j<i;j++){let r=owner[67*full[i]+full[j]];if(r>=0)ids.add(r);}
    for(const r of ids)if(!open[r].every(x=>full.includes(x)))return;set.add(k);let id=candidates.length,cover=[...ids].sort((a,b)=>a-b);candidates.push(full);for(const g of cover)byGroup[g].push(id);return;}
   for(let i=pos;i+6-live.length<=others.length;i++){const x=others[i];if(live.every(v=>!blocked[67*x+v])){live.push(x);grow(i+1);live.pop();}}
  }grow(0);
 }return {open,complete,candidates,byGroup};
}

function spareBlocks(blocks){
 const adj=Array.from({length:67},()=>new Uint8Array(67).fill(1));for(const B of blocks)for(let j=0;j<B.length;j++)for(let i=0;i<j;i++)adj[B[i]][B[j]]=adj[B[j]][B[i]]=0;
 const ans=[],current=[];function grow(P){if(current.length===6){ans.push(current.slice());return;}for(let i=0;i+6-current.length<=P.length;i++){let x=P[i],Q=[];for(let j=i+1;j<P.length;j++)if(adj[x][P[j]])Q.push(P[j]);if(current.length+1+Q.length<6)continue;current.push(x);grow(Q);current.pop();}}
 grow(Array.from({length:66},(_,i)=>i+1));return ans;
}

function singleFilling(dirs,fixed){
 const points=dirs.flatMap(d=>[2*d-1,2*d]),key=r=>r.slice().sort((a,b)=>a-b).join(','),required=new Set(fixed.map(key)),rows=[],pairs=[],by=Array.from({length:144},()=>[]),used=new Uint8Array(144),chosen=[];
 for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let k=j+1;k<12;k++)if((i>>1)!==(j>>1)&&(i>>1)!==(k>>1)&&(j>>1)!==(k>>1)){
  const r=[points[i],points[j],points[k]],p=[12*i+j,12*i+k,12*j+k],n=rows.length;rows.push(r);pairs.push(p);p.forEach(v=>by[v].push(n));
  if(required.has(key(r))){chosen.push(n);for(const e of p){if(used[e])throw Error('fixed row pair');used[e]=1;}}
 }
 function search(){if(chosen.length===20)return true;let best=null;for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)if((i>>1)!==(j>>1)&&!used[12*i+j]){const opt=by[12*i+j].filter(n=>pairs[n].every(v=>!used[v]));if(!opt.length)return false;if(!best||opt.length<best.length)best=opt;}
 for(const n of best){const pp=pairs[n];for(const v of pp)used[v]=1;chosen.push(n);if(search())return true;chosen.pop();for(const v of pp)used[v]=0;}return false;}
 if(!search())throw Error('rooted filling unavailable');return chosen.map(n=>rows[n].slice().sort((a,b)=>a-b));
}

function checkLocalChoices(pool,spare,V){
 const full=pool.candidates.concat(spare),phys=n=>n>0?2*n-1:-2*n,external=V.signedSections.flatMap(S=>V.template.map(r=>r.map(i=>phys(S[i])))),groups=new Map();for(const r of external){let k=r.map(x=>(x+1)>>1).sort((a,b)=>a-b).join(',');if(!groups.has(k))groups.set(k,[]);groups.get(k).push(r);}
 const table= new Map(),count={},bad=[];for(const R of full){const index=new Map(R.map((v,i)=>[v,i+1])),local=[];for(let j=2;j<6;j++)for(let i=1;i<j;i++)for(let k=0;k<i;k++){const g=groups.get([R[k],R[i],R[j]].join(','));if(!g)continue;for(const l of g)local.push(l.map(x=>2*index.get((x+1)>>1)-1+((x+1)&1)).sort((a,b)=>a-b));}
  const raw=[...new Set(local.map(q=>q.join(',')))].sort(),code=raw.join(';');let ok=table.get(code);if(ok===undefined){try{let z=singleFilling([1,2,3,4,5,6],raw.map(x=>x.split(',').map(Number)));ok=z.length===20;}catch{ok=false;}table.set(code,ok);}if(!ok)bad.push(R);count[raw.length]=(count[raw.length]||0)+1;
 }return {total:full.length,distinctPatterns:table.size,byMandatoryLines:count,bad};
}

function residualGram(pool,spare){
 const fixed=new Uint8Array(4489),alias=new Int16Array(4489).fill(-1),rowIndex=new Int16Array(4489).fill(-1),E=[];
 for(const R of pool.complete)for(let j=1;j<R.length;j++)for(let i=0;i<j;i++)fixed[67*R[j]+R[i]]=1;
 for(const R of pool.open)for(let j=1;j<R.length;j++)for(let i=0;i<j;i++)alias[67*R[j]+R[i]]=67*R[1]+R[0];
 for(let b=2;b<=66;b++)for(let a=1;a<b;a++){let q=67*b+a;if(!fixed[q]&&(alias[q]<0||alias[q]===q)){rowIndex[q]=E.length;E.push([a,b]);}}
 const m=E.length,gram=new Float64Array(m*m),rows=pool.candidates.concat(spare);
 for(const R of rows){let ix=[];for(let j=1;j<6;j++)for(let i=0;i<j;i++){let n=rowIndex[67*R[j]+R[i]];if(n>=0)ix.push(n);}
  for(const i of ix)for(const j of ix)gram[i*m+j]++;
 }return {gram,E,rows,rowIndex};
}

function cholesky(gram,m,gap){
 const L=new Float64Array(m*m);
 let least=Infinity;
 for(let j=0;j<m;j++){
  for(let i=0;i<j;i++){let s=gram[j*m+i];const a=j*m,b=i*m;for(let k=0;k<i;k++)s-=L[a+k]*L[b+k];L[a+i]=s/L[b+i];}
  let t=gram[j*m+j]-gap;for(let k=0;k<j;k++)t-=L[j*m+k]*L[j*m+k];if(!(t>0))return {ok:false,at:j,t,least};L[j*m+j]=Math.sqrt(t);least=Math.min(least,t);
 }return {ok:true,L,least};
}

function exactDirectionalCertificate(q, initially, cholesky) {
 const {gram,E,rows,rowIndex}=q,m=E.length,unreducedPairIndex=new Int16Array(4489).fill(-1),dim=initially.E.length;
 initially.E.forEach(([a,b],i)=>unreducedPairIndex[b*67+a]=i);
 const gapProof=cholesky(gram,m,1);if(!gapProof.ok)throw Error('Cholesky regularization failed');
 const S=2**20,SS=S*S,L=gapProof.L,K=new Int32Array(m*m),sq=new Float64Array(m);
 for(let i=0;i<m;i++)for(let j=0;j<=i;j++){const k=Math.round(S*L[i*m+j]);K[i*m+j]=k;sq[i]+=k*k;}
 const largestSquaredNorm=Math.max(...sq);if(!Number.isSafeInteger(largestSquaredNorm))throw Error('unsafe dot product');
 const margin=new Float64Array(m);
 for(let i=0;i<m;i++)for(let j=0;j<=i;j++){
   let d=gram[i*m+j]*SS;if(!Number.isSafeInteger(d))throw Error('unsafe scaled Gram');
   let dot=0;for(let k=0;k<=j;k++)dot+=K[i*m+k]*K[j*m+k];
   const u=d-dot;if(!Number.isSafeInteger(u))throw Error('unsafe remainder');
   if(j===i)margin[i]+=u;else{margin[i]-=Math.abs(u);margin[j]-=Math.abs(u);}
 }
 let lower=Math.min(...margin);
 if(!margin.every(Number.isSafeInteger)||lower<SS/2)throw Error('Gershgorin '+lower);
 const residual=new Float64Array(m).fill(1),w=new Float64Array(rows.length),ixs=[];
 for(let b=0;b<rows.length;b++){
   const R=rows[b],ix=[];let v=0;
   for(let j=1;j<6;j++)for(let i=0;i<j;i++){const p=R[j]*67+R[i];const u=unreducedPairIndex[p];if(u<0)throw Error('unclassified pair');v+=initially.log[u];if(rowIndex[p]>=0)ix.push(rowIndex[p]);}
   w[b]=Math.exp(v);for(const i of ix)residual[i]-=w[b];ixs.push(ix);
 }
 const F=cholesky(gram,m,0);if(!F.ok)throw Error('could not generate approximate grid');const T=F.L,t=new Float64Array(m);
 for(let i=0;i<m;i++){let s=residual[i];for(let j=0;j<i;j++)s-=T[i*m+j]*t[j];t[i]=s/T[i*m+i];}
 for(let i=m-1;i>=0;i--){let s=t[i];for(let j=i+1;j<m;j++)s-=T[j*m+i]*t[j];t[i]=s/T[i*m+i];}
 const Q=2**40,r=new Float64Array(m).fill(Q);let minZ=Infinity,maxZ=0;
 for(let b=0;b<rows.length;b++){let a=w[b];for(const i of ixs[b])a+=t[i];const z=Math.round(Q*a);minZ=Math.min(minZ,z);maxZ=Math.max(maxZ,z);if(!Number.isSafeInteger(z)||z<=0)throw Error('bad z at '+b+' '+z);for(const i of ixs[b])r[i]-=z;}
 let n2=0;for(const v of r){if(!Number.isSafeInteger(v))throw Error('unsafe residual');n2+=v*v;}
 if(!Number.isSafeInteger(n2)||!Number.isSafeInteger(minZ*minZ)||2*n2>=minZ*minZ)throw Error('no strict positivity: '+[n2,minZ]);
 return {columns:rows.length,reducedPairRows:m,unreducedPairRows:dim,denominatorQ:Q,factorScale:S,maximumIntegerFactorRowSquaredNorm:largestSquaredNorm,minimumIntegerDominanceMargin:lower,requiredIntegerDominanceMargin:SS/2,minimumGridWeightNumerator:minZ,maximumGridWeightNumerator:maxZ,maximumAbsResidual:Math.max(...r.map(Math.abs)),residualSquaredNorm:n2,twiceResidualSquaredNorm:2*n2,minimumGridWeightNumeratorSquared:minZ*minZ};
}

function verifyFractionalModel(V, logs) {
  const check = (condition, message) => { if (!condition) throw Error(message); };
  const key = xs => xs.slice().sort((a,b) => a-b).join(',');
  const pairs = B => B.flatMap((b,j) => B.slice(0,j).map(a => 67*Math.max(a,b)+Math.min(a,b)));
  const physical = d => d>0 ? 2*d-1 : -2*d;
  const direction = x => Math.floor((x+1)/2);
  const templatePairs = V.template.flatMap(r => r.flatMap((b,j) => r.slice(0,j).map(a => key([a,b]))));
  check(V.template.length===26 && new Set(templatePairs).size===78 && V.template.every(r=>r.length===3&&new Set(r).size===3&&r.every(i=>Number.isInteger(i)&&i>=0&&i<13)), 'invalid external plane template');
  check(V.signedSections.length===8 && V.signedSections.every(s=>s.length===13&&new Set(s.map(Math.abs)).size===13&&s.every(d=>Number.isInteger(d)&&Math.abs(d)>=1&&Math.abs(d)<=66)), 'invalid signed section');
  const external=V.signedSections.flatMap(S=>V.template.map(r=>r.map(i=>physical(S[i]))));
  let shadow=[];
  for (const L of external) { shadow=insertGroup(shadow,L.map(direction)); check(shadow,'inconsistent projected rows'); }
  for (const R of V.rootBlocks) { shadow=insertGroup(shadow,R); check(shadow,'inconsistent fixed pencils'); }
  const pool=directionCandidates(shadow), spare=spareBlocks(shadow);
  check(pool.complete.length===36 && pool.open.length===87 && pool.complete.map(key).sort().join(';')===V.rootBlocks.map(key).sort().join(';'), 'fixed pencil mismatch');
  const occupied=new Set(pool.complete.flatMap(pairs));
  check(occupied.size===540,'fixed pair overlap');
  for(const c of [1,2,3]) {
    const pencil=pool.complete.filter(B=>B.includes(c));
    check(pencil.length===13&&new Set(pencil.flat()).size===66,'incomplete center');
  }
  for(const [n,B] of V.rootBlocks.entries()) {
    const local=V.rootedTransverseLines[n], U=new Set(B.flatMap(d=>[2*d-1,2*d]));
    const old=new Set(local.map(key)), owned=external.filter(r=>r.every(x=>U.has(x)));
    const covered=local.flatMap(r=>r.flatMap((b,j)=>r.slice(0,j).map(a=>key([a,b]))));
    check(local.length===20 && local.every(r=>r.length===3&&r.every(x=>U.has(x))&&new Set(r.map(direction)).size===3) && new Set(covered).size===60 && owned.every(r=>old.has(key(r))),'invalid prescribed physical filling');
  }
  const local=checkLocalChoices(pool,spare,V);check(local.bad.length===0,'local physical obstruction');
  const cols=pool.candidates.concat(spare), unique=new Set(), groupOfPair=new Int16Array(4489).fill(-1);
  for(const [j,G] of pool.open.entries())for(const p of pairs(G)) {check(!occupied.has(p)&&groupOfPair[p]===-1,'duplicated forced pair');groupOfPair[p]=j;}
  for(const B of cols) {
    const k=key(B);check(!unique.has(k)&&B.length===6&&B.every((x,j)=>Number.isInteger(x)&&x>=1&&x<=66&&(j===0||x>B[j-1])),'invalid new block');unique.add(k);
    for(const p of pairs(B)) {
      check(!occupied.has(p),'new block intersects a fixed pair');
      const j=groupOfPair[p]; if(j>=0)check(pool.open[j].every(x=>B.includes(x)),'pair row differs from class representative');
    }
  }
  const E=[];
  for(let b=2;b<=66;b++)for(let a=1;a<b;a++)if(!occupied.has(67*b+a))E.push([a,b]);
  check(E.length===logs.length && logs.every(Number.isFinite),'wrong initial potential');
  const cert=exactDirectionalCertificate(residualGram(pool,spare),{E,log:logs},cholesky);
  return {directions:66,prescribedSections:8,prescribedSectionLineIncidences:external.length,fixedRootBlocks:36,fixedPairRows:occupied.size,forcedIncompleteGroups:pool.open.map(r=>r.length).reduce((a,n)=>(a[n]=(a[n]||0)+1,a),{}),candidatesOwningForcedGroups:pool.candidates.length,candidatesTouchingGroupsAtMostOnce:spare.length,localPhysicalFillingTypes:local.distinctPatterns,byNumberOfPrescribedPhysicalRows:local.byMandatoryLines,rootedBlockTotalWeight:143,totalWeightOnUnfixedBlocks:107,physicalPoints:133,physicalPairEquations:8778,...cert};
}

const fs = require('node:fs');
const path = require('node:path');
const read = name => JSON.parse(fs.readFileSync(path.join(__dirname,name),'utf8'));
console.log(JSON.stringify(verifyFractionalModel(read('../witness.json'),read('initial-potentials.json')),null,2));

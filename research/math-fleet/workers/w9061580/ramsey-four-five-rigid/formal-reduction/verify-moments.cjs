'use strict';

function verifyMatrix(a) {
  const n = a.length;
  const common = a.map(row => a.map(other => row.reduce((s, x, i) => s + x * other[i], 0)));
  if (a.some(row => row.reduce((sum, x) => sum + x, 0) !== 10)) return null;
  let signedSum=0, energy=0, varianceTotal=0, orderedTotal=0;
  const deficits=[];
  for (let v=0;v<n;v++) {
    let rowTri=0, bothAvoid=0, rowVar=0;
    for(let i=0;i<n;i++) {
      if(a[v][i]) {
        rowTri+=common[v][i];
        rowVar+=(common[v][i]-3)**2;
        energy+=common[v][i]**2;
      }
      for(let j=i+1;j<n;j++) if(a[i][j]) for(let k=j+1;k<n;k++) if(a[i][k]&&a[j][k]) {
        if(a[v][i]&&a[v][j]&&a[v][k]) return null;
        if(!a[v][i]&&!a[v][j]&&!a[v][k]) bothAvoid+=6;
      }
    }
    if(rowTri!==30) return null;
    let d=2*bothAvoid-180-6*rowVar;
    signedSum+=d; orderedTotal+=bothAvoid; varianceTotal+=rowVar; deficits.push(d);
  }
  if(orderedTotal!==3*energy-4320 || varianceTotal!==energy-2160 || signedSum!==0)
    throw Error('moment mismatch');
  return {energy,varianceTotal,orderedTotal,deficits};
}

function enumerate() {
  const controls=[];
  let candidates=0;
  for(let mask=0;mask<1<<11;mask++) {
    const ds=[];
    for(let d=1;d<=11;d++) if(mask & (1<<(d-1))) ds.push(d,24-d);
    if(ds.length!==10) continue;
    candidates++;
    const differences=new Set(ds);
    const a=Array.from({length:24},(_,i)=>Array.from({length:24},(_,j)=>
      Number(differences.has((j-i+24)%24))));
    const result=verifyMatrix(a);
    if(result) controls.push({directions:ds.slice().sort((x,y)=>x-y),...result});
  }
  return {candidates,controls};
}

function verifySwitches(controls) {
 const pc=new Uint8Array(1<<16);
 for(let i=1;i<pc.length;i++) pc[i]=pc[i>>1]+(i&1);
 const pop=w=>pc[w&65535]+pc[w>>>16], bit=i=>1<<i;
 let switched=0,rigid=0,varying=0,example=null;
 for(const control of controls) {
  const n=24, rows=Array.from({length:n},(_,i)=>control.directions.reduce((w,d)=>w|bit((i+d)%n),0));
  const edges=[];
  for(let a=0;a<n;a++) for(let b=a+1;b<n;b++) if(rows[a]&bit(b)) edges.push([a,b]);
  function toggle(a,b){rows[a]^=bit(b);rows[b]^=bit(a)}
  function valid() {
   for(let i=0;i<n;i++) {
    let count=0;
    for(let j=i+1;j<n;j++) if(rows[i]&bit(j)) {
     const inter=rows[i]&rows[j];
     let rem=inter;
     while(rem){const low=rem&-rem;rem^=low;if(rows[31-Math.clz32(low)]&rem) return false;}
    }
    for(let j=0;j<n;j++) if(rows[i]&bit(j)) count+=pop(rows[i]&rows[j]);
    if(count!==30) return false;
   }
   return true;
  }
  for(let e=0;e<edges.length;e++) for(let f=e+1;f<edges.length;f++) {
   const [a,b]=edges[e], [start,end]=edges[f];
   if(a===start||a===end||b===start||b===end) continue;
   for(const [c,d] of [[start,end],[end,start]]) {
    if((rows[a]&bit(c))||(rows[b]&bit(d)))continue;
    switched++;
    toggle(a,b);toggle(c,d);toggle(a,c);toggle(b,d);
    if(valid()) {
     rigid++;
     const mat=rows.map(word=>Array.from({length:n},(_,i)=>Number(!!(word&bit(i)))));
     const result=verifyMatrix(mat);
     if(!result) throw Error('bitset predicate mismatch');
     if(result.deficits.some(x=>x!==0)) {
      varying++;
      let witness;
      function extend(chosen,start) {
       if(chosen.length===5){witness=chosen.slice();return true}
       for(let v=start;v<n;v++) if(chosen.every(u=>(rows[u]&bit(v))===0) && extend([...chosen,v],v+1)) return true;
       return false;
      }
      if(!extend([],0))throw Error('nonzero deficits at an admissible graph');
      if(!example) example={directions:control.directions,removed:[[a,b],[c,d]],added:[[a,c],[b,d]],independentFive:witness,...result};
     }
    }
    toggle(a,c);toggle(b,d);toggle(a,b);toggle(c,d);
   }
  }
 }
 return {switched,rigid,varying,example};
}

if(typeof module!=='undefined') module.exports={verifyMatrix,enumerate,verifySwitches};
if(typeof require!=='undefined' && require.main===module) { const out=enumerate(); console.log(JSON.stringify({ ...out, switches:verifySwitches(out.controls) })); };

'use strict';
function consistent(input,bits) {
  const n=input[0].length-1, mask=2**bits-1;
 for(const row of input){let a=0;for(let j=0;j<n;j++)a|=row[j];
   if((a===0 && row[n]!==0)||(a && (row[n]&((a&-a)-1))))return false;}
 const rows=input.map(r=>r.slice());
  const perm=Array.from({length:n},(_,i)=>i), ops=[], orders=[];
  const nu=x=> x ? 31-Math.clz32(x&-x) : bits;
  function reject(i) {
    const a=new Int32Array(rows.length);
    a[i]=1;
    for (let k=ops.length-1; k>=0; k--) {
      const [type,r,s,t]=ops[k];
      if (type===0) [a[r],a[s]]=[a[s],a[r]];
      else if (type===1) a[r]=Math.imul(a[r],t)&mask;
      else a[s]=(a[s]-Math.imul(a[r],t))&mask;
    }
    const check=Array(n+1).fill(0);
    for (let r=0; r<input.length; r++) if(a[r]) {
      for(let c=0; c<=n; c++) check[c]=(check[c]+Math.imul(a[r],input[r][c]))&mask;
    }
    if (nu(check[n])>=Math.min(...check.slice(0,n).map(nu))) throw Error("invalid rejected row certificate");
    return false;
  }
  for (let i=0;i<n;i++) {
    let best=bits,br=-1,bc=-1;
    for(let r=i;r<rows.length && best;r++) for(let c=i;c<n;c++) {
      const k=nu(rows[r][c]);
      if(k<best){best=k;br=r;bc=c;if(!k)break;}
    }
    if(br<0) break;
    if(br!==i) { [rows[br],rows[i]]=[rows[i],rows[br]]; ops.push([0,br,i,0]); }
    if(bc!==i) {
      [perm[bc],perm[i]]=[perm[i],perm[bc]];
      for(const row of rows) [row[bc],row[i]]=[row[i],row[bc]];
    }
    const pivot=rows[i], odd=pivot[i]>>best;
    let inv=1;
    for(let j=1;j<bits;j*=2) inv=Math.imul(inv,2-Math.imul(odd,inv))&mask;
    for(let c=i;c<=n;c++) pivot[c]=Math.imul(pivot[c],inv)&mask;
    ops.push([1,i,0,inv]);
    if(pivot[n]%(2**best)) return reject(i);
    for(let r=i+1;r<rows.length;r++) {
      const t=rows[r][i]>>best;
      if(!t)continue;
      for(let c=i;c<=n;c++) rows[r][c]=(rows[r][c]-Math.imul(t,pivot[c]))&mask;
      ops.push([2,r,i,t]);
    }
    orders.push(best);
  }
  for(let r=orders.length;r<rows.length;r++) if(rows[r][n]) return reject(r);
  const y=Array(n).fill(0), x=Array(n);
  for(let i=orders.length-1;i>=0;i--) {
    let rhs=rows[i][n];
    for(let j=i+1;j<n;j++) rhs=(rhs-Math.imul(rows[i][j],y[j]))&mask;
    if(rhs%(2**orders[i])) throw Error("inexact modular division");
    y[i]=rhs>>orders[i];
  }
  for(let i=0;i<n;i++) x[perm[i]]=y[i];
  for(const r of input) {
    let z=0;
    for(let i=0;i<n;i++) z=(z+Math.imul(r[i],x[i]))&mask;
    if(z!==r[n]) throw Error("invalid modular extension");
  }
  const parities=[];
  for(let f=0; f<2**(n-orders.length); f++) {
    const parity=Array(n).fill(0);
    for(let j=orders.length;j<n;j++) parity[j]=(f>>(j-orders.length))&1;
    for(let i=orders.length-1;i>=0;i--){
      let z=(rows[i][n]>>orders[i])&1;
      for(let j=i+1;j<n;j++){
        if(rows[i][j]%(2**orders[i]))throw Error("pivot divisibility");
        z^=((rows[i][j]>>orders[i])&1)*parity[j];
      }
      parity[i]=z;
    }
    let flag=0;for(let i=0;i<n;i++)flag|=parity[i]<<perm[i];
    parities.push(flag);
  }
  return parities;
}



function evaluator5(s,D,H,F) {
  const big=H>28, bit=2**Math.min(H,28)-1, mask=(1n<<BigInt(H))-1n;
  const esc=new Map(),bases=new Map();
  function es(m){
    if(esc.has(m))return esc.get(m);
    const a=[big?1n:1];
    for(let j=0;j<30;j++)if(m&(1<<j)) {
      a.push(big?0n:0);
      for(let i=a.length-1;i;i--)a[i]=big?(a[i]+(a[i-1]<<BigInt(j)))&mask:(a[i]+(a[i-1]<<j))&bit;
    }
    esc.set(m,a);return a;
  }
  function base(d,C){
    const key=C*5+d;if(bases.has(key))return bases.get(key);
    const e=es(C),v=[];let rising=big?1n:1;
    for(let n=0;n*s[1]<=D && rising;n++){
      let a=big?1n:1,b=big?1n:1;
      for(let i=1;i<e.length;i++) {
        if(big){b=(b*BigInt(d+n+i-1))&mask; a=(a+b*e[i])&mask;}
        else{b=Math.imul(b,d+n+i-1)&bit;a=(a+Math.imul(b,e[i]))&bit;}
      }
      if(big){v.push((a*rising)&mask);rising=(rising*BigInt(d+n))&mask;}
      else {v.push(Math.imul(a,rising)&bit);rising=Math.imul(rising,d+n)&bit;}
    }
    bases.set(key,v);return v;
  }
  return function(d,R){
    const [C,M1,M2,M3,M4,M5]=R,[o,p,q,r,t,u]=s,c=base(d,C),a=es(M1),b=es(M2),w=es(M3),y=es(M4),z=es(M5);
    const out=big?Array(D+1).fill(0n):new Int32Array(D+1),len=c.length;
    for(let i=0;i<a.length&&i<len&&i*p<=D;i++)for(let j=0;j<b.length&&i+j<len&&i*p+j*q<=D;j++){
      const ab=big?(a[i]*b[j])&mask:Math.imul(a[i],b[j]);
      for(let k=0;k<w.length&&i+j+k<len&&i*p+j*q+k*r<=D;k++){
        const abc=big?(ab*w[k])&mask:Math.imul(ab,w[k]),start=i*p+j*q+k*r;
        for(let l=0;l<y.length&&i+j+k+l<len&&start+l*t<=D;l++){
          const prior=start+l*t, count=i+j+k+l, oldOffset=i*F[p]+j*F[q]+k*F[r]+l*F[t];
          const abcd=big?(abc*y[l])&mask:Math.imul(abc,y[l]);
          for(let m=0;m<z.length&&count+m<len&&prior+m*u<=D;m++) {
            const g=prior+m*u,carry=oldOffset+m*F[u]-F[g];
            if(carry>=H)continue;
            if(big)out[g]=(out[g]+((abcd*z[m]*c[count+m])<<BigInt(carry)))&mask;
            else out[g]=(out[g]+(Math.imul(Math.imul(abcd,z[m]),c[count+m])<<carry))&bit;
          }
        }
      }
    }
    return out;
  };
}
function qphases(s){
 const m=new Map();
 for(const v of s)for(let i=0;i<v;i++){
  let a=i,b=v;while(b)[a,b]=[b,a%b];
  const z=[i/a,v/a];m.set(z.join('/'),z);
 }
 return [...m.values()];
}

function fourthCandidateRows(target){
 const out=[];let primitive=0;
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 for(let a=1;a<=6;a++){const D=target*a;for(let b=a+1;b<=4*a;b++)for(let c=b+1;c<=6*a;c++)for(let d=c+1;d<=9*a;d++){
  if(gcd(gcd(a,b),gcd(c,d))!==1)continue;primitive++;
  const v=[a,b,c,d],lim=(1n<<BigInt(D+1))-1n,inside=[1n];function semi(mask){if(inside[mask]!==undefined)return inside[mask];
   const bit=mask&-mask,j=31-Math.clz32(bit);let z=semi(mask^bit);for(let w=v[j];w<=D;w*=2)z=(z|(z<<BigInt(w)))&lim;return inside[mask]=z;}
  const all=semi(15),atoms=v.map((x,i)=>(semi(15^(1<<i))&(1n<<BigInt(x)))===0n);
  let ok=true;for(let i=0;i<4&&ok;i++)if(atoms[i])for(let j=i+1;j<4&&ok;j++)if(atoms[j]&&v[i]+v[j]<=D){
    const g=v[i]+v[j],sing=semi(15^(1<<i))&(1n<<BigInt(g)),alt=semi(15^(1<<j))&(1n<<BigInt(g));
    if(!sing&&!alt)ok=false;
  }if(!ok)continue;
  for(let mask=1;mask<15&&ok;mask++){
   const selected=v.filter((_,j)=>mask&(1<<j)),L=Math.min(4*selected.at(-1),[0,4,6,9][selected.length]*selected[0]);if(L>D)continue;
   let other=0n;for(let j=0;j<4;j++)if(!(mask&(1<<j)))other|=all<<BigInt(v[j]);
   if(!(semi(mask)&other&((1n<<BigInt(L+1))-1n)))ok=false;
  }if(ok)out.push(v);
 }}return{target,primitive,v:out};
}

function inequalities(v,D) {
 function representations(g) {
  const out=[];
  function rec(i,left,c){if(i===v.length){if(left===0)out.push(c);return;}
    for(let n=0;n*v[i]<=left;n++)rec(i+1,left-n*v[i],[...c,n]);
  }rec(0,g,[]);return out;
 }
 function group(target,rhs){
  const g=target.reduce((n,x,i)=>n+x*v[i],0);
  const out=[];for(const c of representations(g)){if(c.every((x,i)=>x===target[i]))continue;
   const n=c.reduce((a,b)=>a+b,0);let t=n,count=0;for(;t;t>>=1)count+=(t&1);
   const offset=n-count+c.reduce((a,b)=>a+b*(b-1)/2,0);
   out.push([...c.map((x,i)=>x-target[i]),rhs-offset]);
  }return out;
 }
 const options=[];
 for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)if(v[i]+v[j]<=D){
  const ei=v.map((_,a)=>Number(i===a)),ej=v.map((_,a)=>Number(j===a));
  options.push([...group(ei,0),...group(ej,0),...group(ei.map((x,t)=>x+ej[t]),1)]);
 }
 return options;
}

function smallDet(A){
 if(A.length===0)return 1;if(A.length===1)return A[0][0];
 if(A.length===2)return A[0][0]*A[1][1]-A[0][1]*A[1][0];
 return A[0].reduce((n,x,j)=>n+(j%2?-1:1)*x*smallDet(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0);
}
function positiveHalfPlanes(ineq,n){
 if(n===0)return ineq.every(r=>r[0]>=0);
 const base=[];function visit(i){
  if(base.length<n){for(;i<ineq.length;i++){base.push(ineq[i]);if(visit(i+1))return true;base.pop();}return false;}
  const A=base.map(r=>r.slice(0,n)),den=smallDet(A);if(!den)return false;
  const x=Array.from({length:n},(_,k)=>smallDet(A.map((r,i)=>r.map((v,j)=>k===j?base[i][n]:v))));
  for(const r of ineq){const t=r.slice(0,n).reduce((a,v,j)=>a+v*x[j],0)-r[n]*den;if(!Number.isSafeInteger(t))throw Error('vertex overflow');if(den>0?t>0:t<0)return false;}return true;
 }return visit(0);
}
function localTropical(v,F,h,O,E,clauses,separateClauses=false){
 const mins=v.map((x,i)=>{const w=O[i+1]|E[i+1];return F[x]+(w?31-Math.clz32(w&-w):h);});
 const unknown=v.map((x,i)=>i).filter(i=>!(O[i+1]|E[i+1]));
 const n=unknown.length,groups=[];
 for(const c of clauses){
  const group=[];let automatic=false;
  for(const r of c){const b=r.at(-1)-mins.reduce((a,m,i)=>a+r[i]*m,0),coef=unknown.map(i=>r[i]);
   if(coef.every(x=>x===0)){if(b>=0){automatic=true;break;}continue;}
   if(b<0&&coef.every(x=>x>=0))continue;group.push([...coef,b]);
  }
  if(!automatic){if(!group.length)return false;groups.push(group);}
 }
 if(separateClauses)return true;
 const initial=unknown.map((_,i)=>[...unknown.map((_,j)=>i===j?-1:0),0]);
 function visit(i,rows){if(i===groups.length)return true;
  for(const e of groups[i]){const a=[...rows,e];if(positiveHalfPlanes(a,n)&&visit(i+1,a))return true;}return false;
 }
 return visit(0,initial);
}

function possibleHoles(v,D){const n=v.length,out=[];for(let missing=1;missing<(1<<n);missing++){
 const reachable=new Uint8Array(D+1);reachable[0]=1;const js=[];
 for(let j=0;j<n;j++){if(missing&(1<<j)){js.push(j+1);continue;}for(let g=v[j];g<=D;g++)reachable[g]|=reachable[g-v[j]];}
 if(js.some(j=>reachable[v[j-1]]))continue;
 const holes=[];for(let g=1;g<=D;g++)if(!reachable[g] && js.some(j=>g>=v[j-1]&&reachable[g-v[j-1]]))holes.push(g);
 if(holes.length)out.push({missing,js,holes});
 }return out;
}
function tangentOK(state,h,options,U,V,turns,s){
 const n=s.length,hm=2**h-1;let missing=0;
 for(let j=1;j<n;j++)if(!(state[j]|state[j+n]))missing|=1<<(j-1);
 if(!missing)return true;
 for(const o of options){
  if((o.missing&missing)!==o.missing)continue;
  const eq=o.holes.map(g=>{const row=[];
   for(const j of o.js){const t=s[j];row.push(t>g?0:(Number(BigInt(U[g-t])&BigInt(hm))*turns[g][j])&hm);}
   for(const j of o.js){const t=s[j];row.push(t>g?0:(-3*Number(BigInt(V[g-t])&BigInt(hm))*turns[g][j])&hm);}
   row.push(0);return row;
  });
  const ps=consistent(eq,h);if(!ps||!ps.some(p=>p!==0))return false;
 }return true;
}
function hybridBonus(speeds,D,[a,b],cap=256,maxH=8,separateClauses=false,fixedMasks=null,bounds=null,initialZ=null) {
 function fits(row,n){
  if(!bounds)return true;
  function pc(x){let count=0;while(x){x&=x-1;count++;}return count;}
  for(let side=0;side<2;side++){
   const start=side*n; let other=0;
   for(let i=2;i<n;i++)other+=pc(row[start+i]);
   if(other>bounds[side][1]||other+pc(row[start+1])>bounds[side][0])return false;
  }
  return true;
 }
 const s=[0,...speeds],n=s.length,padded=[...s];while(padded.length<6)padded.push(D+1);const F=Array.from({length:D+2},(_,g)=>Math.ceil(a*g/b));
 const options=possibleHoles(speeds,D),clauses=inequalities(speeds,separateClauses?Math.min(D,14*speeds[0]):D), tc=new Map();let front=[],ledger=[];
 for(let z=1;z<2**speeds.length;z++){
   if(initialZ!==null && z!==initialZ)continue;
   const left=[0,...speeds.map((v,i)=>(z>>i)&1)];
   if(speeds.some((v,i)=>a*v%b===0&&left[i+1]))front.push([...left,...left]);
 }
 for(let h=1;h<=maxH;h++){
  if(front.length>cap)return{a,b,ledger,cappedAt:h};
  const ev=evaluator5(padded,D,2*h+1,F),highEval=(d,mask)=>{const tmp=[...mask];while(tmp.length<6)tmp.push(0);return ev(d,tmp);}, loMask=2**h-1,hiMask=2**(h+1)-1,fullNum=2**Math.min(2*h+1,28)-1,fullBig=2n**BigInt(2*h+1)-1n;
  const turns=Array.from({length:D+1},(_,g)=>s.map(t=>g<t?0:2**(F[t]+F[g-t]-F[g])));
  const next=[];let viable=0;
  for(const row of front){
      const O=row.slice(0,n), E=row.slice(n),dummy=0;const k=speeds.map((x,i)=>{const w=O[i+1]|E[i+1];return w?(31-Math.clz32(w&-w)):(-h-1)}).join(',');if(!tc.has(k))tc.set(k,localTropical(speeds,F,h,O,E,clauses,separateClauses));if(!tc.get(k))continue;const P=highEval(1,O),T=highEval(3,E),U=highEval(2,O),V=highEval(4,E);if(!tangentOK(row,h,options,U,V,turns,s))continue;
      const equations=[];
      if(h<=13){
       for(let g=0;g<=D;g++){
        const x=(T[g]-P[g])&fullNum;if(x&loMask)throw Error('low mismatch');
        equations.push([...s.map((t,i)=>t>g?0:(turns[g][i]*U[g-t])&hiMask),
         ...s.map((t,i)=>t>g?0:(-3*turns[g][i]*V[g-t])&hiMask),x>>h]);
       }
      }else {
       const mask=BigInt(hiMask);
       for(let g=0;g<=D;g++){
        const x=(T[g]-P[g])&fullBig;if(x&BigInt(loMask))throw Error('high mismatch');
        equations.push([...s.map((t,i)=>t>g?0:Number((BigInt(turns[g][i])*U[g-t])&mask)),
         ...s.map((t,i)=>t>g?0:Number((BigInt(-3*turns[g][i])*V[g-t])&mask)),Number(x>>BigInt(h))]);
       }
      }

   if(fixedMasks){
    for(const [column,mask] of [[0,fixedMasks[0]],[n,fixedMasks[1]]]){
     const equation=Array(2*n+1).fill(0);equation[column]=1;
     equation[2*n]=Number((mask>>BigInt(h))&BigInt(hiMask));equations.push(equation);
    }
   }
   const lifts=consistent(equations,h+1);
   if(lifts){viable++;for(const flag of lifts){const lifted=row.map((v,i)=>v+(((flag>>i)&1)*2**h));if(fits(lifted,n))next.push(lifted); }}
  }
  ledger.push([h,front.length,viable,next.length]);
  if(!next.length)return{a,b,ledger,closed:true};
  front=next;
 }
 return{a,b,ledger,cappedAt:maxH+1};
}


function fifthByNineteen(){
 const T=19, scope=fourthCandidateRows(T),rows=[];
 for(const v of scope.v){
  if(4*v[3]<=T*v[0]){rows.push({v,method:"four-speed theorem"});continue;}
  const D=T*v[0],phases=[];
  for(const p of qphases(v)){
   const result=hybridBonus(v,D,p,50000,26);
   if(!result.closed)throw Error("unclosed spectrum "+v+" phase "+p);
   phases.push({p,ledger:result.ledger});
  }
  rows.push({v,D,phases});
 }
 const all=rows.flatMap(r=>r.phases||[]),levels=all.flatMap(p=>p.ledger);
 return {theorem:"A fifth distinct positive moving velocity is at most 19 times the least. Equality is already impossible through grade 19u with only four velocities.",primitive:scope.primitive,survivors:rows.length,inherited:rows.length-rows.filter(r=>r.phases).length,modular:rows.filter(r=>r.phases).length,phases:all.length,systems:levels.reduce((s,r)=>s+r[1],0),maximumBits:2*Math.max(...levels.map(r=>r[0]))+1,peak:Math.max(...levels.map(r=>r[1])),rows};
}

function checkExtraBitAndHoles(){
 let seed=29303;function next(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
 function raw(d,v,F,masks,D){
  const rows=[Array(D+1).fill(0n)];rows[0][0]=1n;
  for(let i=0;i<v.length;i++)for(let m=masks[i],bit=0;m;m>>=1,bit++)if(m&1){
   rows.push(Array(D+1).fill(0n));
   const speed=v[i],weight=1n<<BigInt(F[speed]+bit);
   for(let n=rows.length-1;n>0;n--)for(let g=speed;g<=D;g++)rows[n][g]+=weight*rows[n-1][g-speed];
  }
  let f=1n;const coeff=Array(D+1).fill(0n);
  for(let n=0;n<rows.length;n++){for(let g=0;g<=D;g++)coeff[g]+=f*rows[n][g];f*=BigInt(d+n);}
  return coeff.map((x,g)=>{const unit=1n<<BigInt(F[g]);if(x%unit)throw Error('nonintegral normalized coefficient');return x/unit;});
 }
 let records=0,linearRows=0,holeRows=0;
 for(const speeds of [[1,2,3,5],[1,3,6,7],[2,3,5,8],[3,4,7,11]]){
  const v=[0,...speeds],D=19;for(const [a,b] of qphases(speeds))for(let h=1;h<=4;h++){
   const F=Array.from({length:D+1},(_,g)=>Math.ceil(a*g/b)),mod=1n<<BigInt(2*h+1),hm=(1<<h)-1;
   for(const d of [1,3]){
    const lo=v.map(()=>next(hm+1)),hi=v.map(()=>next(8)),all=lo.map((m,i)=>m+hi[i]*(1<<h));
    const A=raw(d,v,F,lo,D),real=raw(d,v,F,all,D),U=raw(d+1,v,F,lo,D);
    for(let g=0;g<=D;g++){
     let linear=A[g];for(let j=0;j<v.length;j++){const w=v[j];if(w<=g)linear+=BigInt(d*hi[j])*U[g-w]*(1n<<BigInt(h+F[w]+F[g-w]-F[g]));}
     if((real[g]-linear)%mod)throw Error('extra-bit mismatch');linearRows++;
    }
    const missing=1+next((1<<speeds.length)-1),M=h+1,remove=all.map((m,i)=>i&&((missing>>(i-1))&1)?0:m);
    const J=remove.map((m,i)=>i&&((missing>>(i-1))&1)?next(8):0);
    const full=raw(d,v,F,remove.map((m,i)=>m+J[i]*(1<<M)),D),base=raw(d+1,v,F,remove,D);
    const reach=Array(D+1).fill(false);reach[0]=true;for(let j=1;j<v.length;j++)if(!(missing&(1<<(j-1))))for(let g=v[j];g<=D;g++)reach[g]||=reach[g-v[j]];
    for(let g=1;g<=D;g++)if(!reach[g]){
     let eq=0n;for(let i=1;i<v.length;i++){const w=v[i];if(w<=g)eq+=BigInt(d*J[i])*base[g-w]*(1n<<BigInt(F[w]+F[g-w]-F[g]));}
     const factor=1n<<BigInt(M);if(full[g]%factor||(full[g]/factor-eq)%BigInt(hm+1))throw Error('missing-class tangent mismatch');holeRows++;
    }records++;
   }
  }
 }
 return {records,linearRows,holeRows};
}

module.exports={fifthByNineteen,hybridBonus,qphases,checkExtraBitAndHoles};
if(require.main===module){
 const result=fifthByNineteen();result.independentChecks=checkExtraBitAndHoles();
 console.log(JSON.stringify(result));
}

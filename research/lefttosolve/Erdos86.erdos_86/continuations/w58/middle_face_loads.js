"use strict";

function check(b, message) { if (!b) throw new Error(message); }
function pop(x) { let k=0; for (;x;x&=x-1) k++; return k; }
function character(x, mask) { return pop(x&mask)%2 ? -1 : 1; }
function cube(n) {
  const vertices=1<<n, edges=[], faces=[], id=Array.from({length:vertices},()=>[]);
  for (let x=0;x<vertices;x++) for (let i=0;i<n;i++) if (!(x&(1<<i))) {
    const y=x^(1<<i);
    id[x][i]=id[y][i]=edges.length;
    edges.push({x,i});
  }
  for (let x=0;x<vertices;x++) for (let i=0;i<n;i++) for (let j=0;j<i;j++) {
    if (!(x&((1<<i)|(1<<j)))) faces.push([id[x][i],id[x^(1<<j)][i],id[x][j],id[x^(1<<i)][j]]);
  }
  return {n,vertices,edges,faces,id};
}

// Read the coefficients from the all-zero star and its coordinate neighbours;
// later reconstruct *all* physical values, independently of these sample sites.
function readRows(C, loads, k) {
  const a=[], b=[];
  const signed=(x,i)=>2*loads[C.id[x][i]]-k;
  for (let i=0;i<C.n;i++) {
    b[i]=Array(C.n).fill(0);
    for (let j=0;j<C.n;j++) if (j!==i) {
      b[i][j]=(signed(0,i)+signed(1<<j,i))/2;
      check(Number.isInteger(b[i][j]),"integral coefficient");
    }
    a[i]=signed(0,i)-b[i].reduce((v,w)=>v+w,0);
    const d=b[i].reduce((v,w)=>v+Math.abs(w),0);
    check(Math.abs(a[i])+d<=k && (k-d-a[i])%2===0,"available character slots");
  }
  for (let i=0;i<C.n;i++) for (let j=0;j<C.n;j++)
    check(b[i][j]===-b[j][i],"skew interaction");
  return {a,b};
}

function construct(C, rows, k) {
  const {a,b}=rows, schedule=[];
  for (let i=0;i<C.n;i++) {
    const row=[], mask=(C.vertices-1)^(1<<i);
    for (let j=0;j<C.n;j++) {
      for (let t=0;t<Math.abs(b[i][j]);t++) row.push([mask^(1<<j),Math.sign(b[i][j])]);
    }
    const left=k-row.length;
    for (let t=0;t<left;t++) row.push([mask,t<(left+a[i])/2?1:-1]);
    schedule.push(row);
  }
  const outputs=[];
  for (let s=0;s<k;s++) outputs.push(C.edges.map(({x,i})=>{
    const [mask,sign]=schedule[i][s];
    return (1+sign*character(x,mask))/2;
  }));
  return outputs;
}

function coloring(b,k) {
  const edges=[];
  for (let i=0;i<b.length;i++) for (let j=0;j<i;j++)
    for (let t=0;t<Math.abs(b[i][j]);t++) edges.push([i,j]);
  const used=Array(b.length).fill(0);
  function search(at) {
    if (at===edges.length) return true;
    const [i,j]=edges[at];
    for (let s=0;s<k;s++) {
      const bit=1<<s;
      if ((used[i]|used[j])&bit) continue;
      used[i]|=bit;used[j]|=bit;
      if (search(at+1)) return true;
      used[i]^=bit;used[j]^=bit;
    }
    return false;
  }
  return search(0);
}

function encode(v,base) { return v.reduceRight((z,d)=>base*z+d,0); }
function decode(z,base,length) {
  return Array.from({length},()=>{const a=z%base;z=Math.floor(z/base);return a;});
}
function total(f,loads) { return f.reduce((s,e)=>s+loads[e],0); }
function verify(C,k,loads) {
  const rows=readRows(C,loads,k), outputs=construct(C,rows,k);
  loads.forEach((v,e)=>check(outputs.reduce((s,H)=>s+H[e],0)===v,"physical count reconstruction"));
  for (const H of outputs) {
    for (const f of C.faces) check(total(f,H)>0&&total(f,H)<4,"covered incomplete square");
    if (C.n>=3) for (let i=0;i<C.n;i++) {
      check(C.edges.reduce((s,e,j)=>s+(e.i===i?H[j]:0),0)===C.vertices/4,"directional balance");
    }
  }
  return rows;
}
function census(n,k,expectedTwo=null) {
  const C=cube(n), all=(k+1)**C.edges.length;
  let valid=0, everywhereTwo=0;
  const binary=[];
  for (let code=0;code<all;code++) {
    const loads=decode(code,k+1,C.edges.length);
    if (!C.faces.every(f=>total(f,loads)===2*k)) continue;
    const rows=verify(C,k,loads);
    const possible=coloring(rows.b,k);
    if (expectedTwo) check(possible===expectedTwo.has(code),"independent sum-of-graphs criterion");
    if (k===1) binary.push(loads);
    if (possible) everywhereTwo++;
    valid++;
  }
  return {report:{n,k,raw:all,valid,everywhereTwo,coveredOnly:valid-everywhereTwo},binary};
}
function largeChecks() {
  let arrays=0,actualSquares=0;
  for (let n=3;n<=6;n++) for (let k=2;k<=8;k++) {
    const C=cube(n);
    for (let offset=0;offset<4;offset++) {
      const b=Array.from({length:n},()=>Array(n).fill(0)), degree=Array(n).fill(0);
      for (let r=0;r<k*n;r++) {
        const i=(r+offset)%n, j=(i+1+Math.floor(r/n)%(n-1))%n;
        if (degree[i]===k||degree[j]===k||b[i][j]!==0) continue;
        const w=1+(r+offset)%Math.min(k-degree[i],k-degree[j],3);
        b[i][j]=(r%2?1:-1)*w;b[j][i]=-b[i][j];degree[i]+=w;degree[j]+=w;
      }
      const a=degree.map((d,i)=>2*((i+offset)%(k-d+1))-(k-d));
      const loads=C.edges.map(({x,i})=>{
        const v=(a[i]+b[i].reduce((s,w,j)=>s+w*character(x,1<<j),0))*character(x,(C.vertices-1)^(1<<i));
        return (k+v)/2;
      });
      check(C.faces.every(f=>total(f,loads)===2*k),"generated middle square loads");
      verify(C,k,loads);arrays++;actualSquares+=k*C.faces.length;
    }
  }
  return {arrays,actualSquares};
}
function spectralGapChecks() {
  let vectors=0, equalityOnThree=0;
  for (let m=1;m<=7;m++) for (let code=0;code<3**m;code++) {
    const a=decode(code,3,m).map(d=>d-1), s=a.reduce((p,q)=>p+q,0), norm=a.reduce((p,q)=>p+q*q,0);
    let pairEnergy=0;
    for(let i=0;i<m;i++) for(let j=0;j<i;j++) pairEnergy+=(a[i]+a[j])**2;
    check(pairEnergy===(m-2)*norm+s*s,"Fourier block energy");
    const twiceDistance=m===1?0:m===2?s*s:2*norm;
    check(2*pairEnergy>=twiceDistance,"Fourier gap");
    if(m===3 && s===0 && norm>0) {
      check(2*pairEnergy===twiceDistance,"sharp three-coordinate block");
      equalityOnThree++;
    }
    vectors++;
  }
  return {vectors,equalityOnThree};
}

function slotStatistics() {
  let slots=0,faceTypes=0,vertexDegrees=0;
  for(let n=3;n<=8;n++){
    const C=cube(n),choices=200;
    let state=127+13*n;
    const sample=k=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(k*state/2**32);};
    for(let h=0;h<choices;h++){
      const partner=C.edges.slice(0,n).map((e,i)=>h===0?(i+1)%n:sample(n)),
        signs=partner.map(()=>sample(2)?1:-1);
      let mutual=0, oneWay=0;
      for(let i=0;i<n;i++){
        const j=partner[i];
        if(i===j)continue;
        if(partner[j]===i){if(i<j){signs[j]=-signs[i];mutual++;}}
        else oneWay++;
      }
      const signed=(x,i)=>signs[i]*character(x,(C.vertices-1)^(1<<i)^(partner[i]===i?0:(1<<partner[i])));
      const H=C.edges.map(e=>(1+signed(e.x,e.i))/2);
      const patterns=[0,0,0,0,0,0];
      for(const f of C.faces) {
        const w=total(f,H);
        const index=w===2?(H[f[0]]===H[f[1]]?2:3):w===3?4:w===4?5:w;
        patterns[index]++;faceTypes++;
      }
      check(patterns[0]+patterns[5]===0,"slot complete and empty avoidance");
      check(patterns[2]===mutual*C.vertices/4 && patterns[1]===oneWay*C.vertices/8 &&
        patterns[4]===patterns[1],"slot square-type classification");
      let sum=0, sq=0, third=0;
      for(let x=0;x<C.vertices;x++){
        let D=0,T=0;
        for(let i=0;i<n;i++){
          D+=signed(x,i);
          const j=partner[i];
          if(j===i)T+=signs[i]*character(x,1<<i);
          else if(partner[j]!==i)T+=signs[i]*character(x,(1<<i)|(1<<j));
        }
        check(character(x,C.vertices-1)*D===T,"degree polynomial");
        sum+=D;sq+=D**2;third+=D**3;vertexDegrees++;
      }
      check(sum===0 && sq===C.vertices*(n-2*mutual),"exact degree variance");
      if(n>6)check(third===0,"odd moment cancellation");
      slots++;
    }
  }
  return {slots,faceTypes,vertexDegrees};
}

function integerStability() {
  const C=cube(3),V=C.vertices,scale=2*V;
  let arrays=0,goodRows=0,badRows=0,repairedArrays=0;
  for(let mask=0;mask<1<<C.edges.length;mask++){
    const K=1;
    const g=Array.from({length:C.n},(_,i)=>Array.from({length:V},(_,x)=>
      character(x,V-1^(1<<i))*(2*((mask>>C.id[x][i])&1)-1)));
    const raw=g.map(row=>Array.from({length:C.n},(_,j)=>row.reduce((s,t,x)=>s+t*character(x,1<<j),0)));
    const A=g.map(row=>2*row.reduce((a,b)=>a+b,0));
    const B=raw.map((row,i)=>row.map((v,j)=>v-raw[j][i]));
    const b=B.map(row=>row.map(v=>Math.sign(v)*Math.floor(Math.abs(v)/scale+0.5)));
    const err=g.map((row,i)=>row.reduce((v,t,x)=>{
      const q=A[i]+B[i].reduce((s,c,j)=>s+c*character(x,1<<j),0);
      return v+(q-scale*t)**2;
    },0));
    const good=err.map(e=>e*100*2**(K+2)<=V*scale**2);
    goodRows+=good.filter(Boolean).length;badRows+=good.filter(v=>!v).length;
    const a=good.map((yes,i)=>{
      if(!yes)return K;
      const degree=b[i].reduce((s,v)=>s+Math.abs(v),0);
      let best=K-degree;
      for(let t=K-degree-10;t<=K-degree+10;t+=2)
        if(Math.abs(t*scale-A[i])<Math.abs(best*scale-A[i]))best=t;
      check(Math.abs(best)+degree<=K,'integer capacity of good row');
      return best+b[i].reduce((s,v,j)=>s+(good[j]?0:Math.abs(v)),0);
    });
    for(let i=0;i<C.n;i++)for(let j=0;j<C.n;j++) if(!good[i]||!good[j])b[i][j]=0;
    const corrected=C.edges.map(({x,i})=>(K+character(x,V-1^(1<<i))*
      (a[i]+b[i].reduce((s,v,j)=>s+v*character(x,1<<j),0)))/2);
    check(corrected.every(c=>c===0||c===1)&&C.faces.every(F=>total(F,corrected)===2),'integer repaired middle profile');
    if(C.faces.every(F=>F.reduce((s,e)=>s+((mask>>e)&1),0)===2))
      check(corrected.every((v,e)=>v===((mask>>e)&1)),'zero-defect repair fixes the input');
    else repairedArrays++;
    arrays++;
  }
  const thresholds=[];
  // Build flags directly; the general cube helper also enumerates all isometries.
  for(const n of [3,6,9,12]){
    const v=1<<n, all=v-1;
    const signed=(x,i)=>i%3===2?character(x,all^(1<<i)):
      (i%3===0?1:-1)*character(x,all^(7<<(i-i%3)));
    let odd=0,faces=0;
    for(let x=0;x<v;x++)for(let i=0;i<n;i++)for(let j=0;j<i;j++)
      if(!(x&((1<<i)|(1<<j)))){
        const w=signed(x,i)+signed(x^(1<<j),i)+signed(x,j)+signed(x^(1<<i),j);
        check(Math.abs(w)<=2,'sharp threshold example is covered');
        if(w)odd++;faces++;
      }
    check(odd*3*(n-1)===4*faces,'sharp integer-stability scale');
    thresholds.push({n,faces,odd});
  }
  return {arrays,goodRows,badRows,repairedArrays,thresholds};
}

function clippingLower() {
  const result=[];
  for(let k=1;k<=9;k++){
    const n=k+3,V=1<<n,all=V-1;
    function count(x,i){
      let affine;
      if(i===0){
        affine=0;
        for(let j=1;j<n;j++)affine+=character(x,1<<j);
        affine=Math.max(-k,Math.min(k,affine));
      }else affine=(1-(k%2))-character(x,1);
      return (k+character(x,all^(1<<i))*affine)/2;
    }
    let faces=0, squared=0;
    for(let x=0;x<V;x++)for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(!(x&((1<<i)|(1<<j)))){
      const D=count(x,i)+count(x^(1<<j),i)+count(x,j)+count(x^(1<<i),j)-2*k;
      check(Number.isInteger(D)&&Math.abs(D)<=1,'clipped star square residual');
      squared+=D*D;faces++;
    }
    check(squared*n*2**(k-1)===faces,'exponential coefficient obstruction');
    result.push({k,n,faces,nonzeroDefects:squared});
  }
  return result;
}

function twoSlotCounts() {
  // Choose and decorate the connected component containing the first label.
  const limit=32, F=[1n], E=[1n], factorial=[1n];
  for(let i=1;i<=limit;i++)factorial.push(factorial[i-1]*BigInt(i));
  for(let n=1;n<=limit;n++){
    let a=0n,b=0n;
    for(let r=1;r<=n;r++){
      const choose=factorial[n-1]/(factorial[r-1]*factorial[n-r]);
      let shared=r===1?3n:factorial[r]*2n**BigInt(r);
      if(r===2)shared+=2n;
      const cycle=r<3?0n:factorial[r-1]*2n**BigInt(r-1);
      a+=choose*(shared+cycle)*F[n-r];
      b+=choose*(shared+(r%2===0?cycle:0n))*E[n-r];
    }
    F.push(a);E.push(b);
  }
  check(F[2]===19n&&F[3]===173n&&E[3]===165n,'physical census and component formula');
  return [2,3,4,5,8,16,32].map(n=>({n,middle:String(F[n]),everywhereTwo:String(E[n])}));
}

const simple=census(3,1), pairs=new Set();
for (const H of simple.binary) for (const J of simple.binary) pairs.add(encode(H.map((a,e)=>a+J[e]),3));
const reports=Array.from({length:6},(_,j)=>census(2,j+1).report);
reports.push(simple.report,census(3,2,pairs).report);
const C=cube(3),P=C.edges.map(({x,i})=>(1+character(x,1<<((i+2)%3)))/2),
      Q=C.edges.map(({x,i})=>(1-character(x,1<<((i+1)%3)))/2);
check([P,Q].every(H=>C.faces.every(f=>total(f,H)%2===1)),"oriented triangle children");
for(const {x,i} of C.edges) {
  const permute=u=>((u&1)|((u&2)<<1)|((u&4)>>1))^7;
  check(P[C.id[x][i]]===Q[C.id[permute(x)][(3-i)%3]],"two inputs related by a cube isometry");
}
const example=P.map((p,e)=>p+Q[e]);
verify(C,2,example);check(!pairs.has(encode(example,3)),"triangle needs an odd face");
console.log(JSON.stringify({census:reports,triangle:{n:3,k:2,loads:example},
  constructed:largeChecks(),spectralGap:spectralGapChecks(),slotStatistics:slotStatistics(),integerStability:integerStability(),clippingLower:clippingLower(),twoSlotCounts:twoSlotCounts()},null,2));

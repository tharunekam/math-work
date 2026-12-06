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
  constructed:largeChecks(),spectralGap:spectralGapChecks()},null,2));

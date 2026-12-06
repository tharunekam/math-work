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

function positiveHalfPlanes(ineq,n) {
 const rows=ineq.map(r=>r.map(BigInt));
 if(n===0)return rows.every(([v])=>v>=0n);
 function accept(x,y,d){if(d<0n){x=-x;y=-y;d=-d;}return d>0n&&rows.every(r=>r[0]*x+(n===2?r[1]*y:0n)<=r[n]*d);}
 if(n===1)return rows.some(r=>accept(r[1],0n,r[0]));
 if(n!==2)throw Error('a contact mark restricts to at most two unknown offsets');
 for(let i=0;i<rows.length;i++)for(let j=i+1;j<rows.length;j++){
  const [a,b,c]=rows[i],[d,e,f]=rows[j];if(accept(c*e-b*f,a*f-c*d,a*e-b*d))return true;
 }return false;
}
function localTropical(v,F,h,O,E,clauses){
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
 const initial=unknown.map((_,i)=>[...unknown.map((_,j)=>i===j?-1:0),0]);
 function visit(i,rows){if(i===groups.length)return true;
  for(const e of groups[i]){const a=[...rows,e];if(positiveHalfPlanes(a,n)&&visit(i+1,a))return true;}return false;
 }
 return visit(0,initial);
}


function orientations(s){
 const [a,b,c]=s;
 if(c!==a+b)return [];
 if(a===1)return [[1,0,({2:7,3:9,4:9})[b],6]];
 if(a===2&&b===3)return [[0,1,8,12],[1,0,10,6]];
 if(a===3&&b===4)return [[0,1,12,12],[1,0,13,6]];
 throw Error("unlisted sum");
}


function baseOnly(d,C,X,D,H){
 const mask=(1n<<BigInt(H))-1n,dp=[Array(D+1).fill(0n)];dp[0][0]=1n;
 for(const [s,word] of [[0,C],[1,X]])for(let e=0;e<24;e++)if(word&(1<<e)){
  dp.push(Array(D+1).fill(0n));for(let k=dp.length-1;k>0;k--)for(let g=s;g<=D;g++)dp[k][g]=(dp[k][g]+(dp[k-1][g-s]<<BigInt(e)))&mask;
 }
 let factor=1n;const out=Array(D+1).fill(0n);for(let k=0;k<dp.length;k++){for(let g=0;g<=D;g++)out[g]=(out[g]+factor*dp[k][g])&mask;factor=factor*BigInt(d+k)&mask;}return out.map(Number);
}


function twoWeights(q,b,D,cap=3000){
 const N=Math.floor(D/q),K=Math.min(Math.floor(D/b),q-1),cols=[[0,0],[1,0],[0,1],[1,1]],F=Array(N+2).fill(0),cells=[];
 for(let j=0;j<=K;j++)for(let i=0;q*i+b*j<=D;i++)cells.push([i,j]);
 let front=[],ledger=[];
 for(let t=1;t<8;t++){const r=[0,t&1,(t>>1)&1,(t>>2)&1];if(r[1]&&(r[2]||r[3]))front.push([...r,...r]);}
 for(let h=1;h<=13;h++){
  if(front.length>cap)return{q,D,ledger,cap:h};
  const mask=2**(2*h)-1,small=2**h-1,ecs=new Map();
  function es(z){if(ecs.has(z))return ecs.get(z);const e=Array(K+1).fill(0);e[0]=1;for(let s=0;s<21;s++)if(z&(1<<s))for(let j=K;j;j--)e[j]=(e[j]+(e[j-1]<<s))&mask;ecs.set(z,e);return e;}
  function both(d,r){
   const out=[],e=es(r[2]),f=es(r[3]);let g=1;
   for(let j=0;j<=K;j++){
    const a=baseOnly(d+j,r[0],r[1],N,2*h),val=[];
    for(let i=0;i<=N;i++){let t=0;for(let k=0;k<=j&&k<=i;k++)t=(t+Math.imul(Math.imul(e[j-k],f[k]),a[i-k]))&mask;val.push(Math.imul(t,g)&mask);}
    out.push(val);g=Math.imul(g,d+j)&mask;
   }return out;
  }
  const next=[];let viable=0;
  for(const z of front){
   const A=z.slice(0,4),B=z.slice(4),P=both(1,A),Q=both(3,B),U=both(2,A),V=both(4,B),eq=[];
   for(const [i,j] of cells){
    const rhs=(Q[j][i]-P[j][i])&mask;if(rhs&small)throw Error('low mismatch');
    eq.push([...cols.map(([x,y])=>i<x||j<y?0:U[j-y][i-x]&small),...cols.map(([x,y])=>i<x||j<y?0:(-3*V[j-y][i-x])&small),rhs>>h]);
   }const flags=consistent(eq,h);if(!flags)continue;viable++;for(const f of flags)next.push(z.map((v,i)=>v+(((f>>i)&1)<<h)));
  }
  ledger.push([h,front.length,viable,next.length]);if(!next.length)return{q,D,ledger,closed:true};front=next;
 }return{q,D,ledger,cap:14};
}
function proofPhase(speeds,D,[a,b],cap=20000,maxH=24) {
 const s=[0,...speeds],n=s.length,padded=[...s];while(padded.length<6)padded.push(D+1);const F=Array.from({length:D+2},(_,g)=>Math.ceil(a*g/b));
 const clauses=inequalities(speeds,D);
  for(const [axis,other,limit,bits] of orientations(speeds))if(D>=limit){
   const A=speeds[axis],B=speeds[other],x=[0,0,0],y=[0,0,0];
   x[other]=A;x[axis]=-B;y[2]=A;y[axis]=-(A+B);clauses.push([[...x,bits-1],[...y,bits-1]]);
  }let front=[],ledger=[];
 for(let z=1;z<2**speeds.length;z++){
   const left=[0,...speeds.map((v,i)=>(z>>i)&1)];
   if(speeds.some((v,i)=>a*v%b===0&&left[i+1]))front.push([...left,...left]);
 }
 for(let h=1;h<=maxH;h++){
  if(front.length>cap)return{a,b,ledger,cappedAt:h};
  const ev=evaluator5(padded,D,2*h,F),highEval=(d,mask)=>{const tmp=[...mask];while(tmp.length<6)tmp.push(0);return ev(d,tmp);}, hiMask=2**h-1,fullNum=2**Math.min(2*h,28)-1,fullBig=2n**BigInt(2*h)-1n;
  const turns=Array.from({length:D+1},(_,g)=>s.map(t=>g<t?0:2**(F[t]+F[g-t]-F[g])));
  const next=[];let viable=0;
  for(const row of front){
      const O=row.slice(0,n), E=row.slice(n),dummy=0;if(!localTropical(speeds,F,h,O,E,clauses))continue;const P=highEval(1,O),T=highEval(3,E),U=highEval(2,O),V=highEval(4,E);
      const equations=[];
      if(h<=14){
       for(let g=0;g<=D;g++){
        const x=(T[g]-P[g])&fullNum;if(x&hiMask)throw Error('low mismatch');
        equations.push([...s.map((t,i)=>t>g?0:(turns[g][i]*U[g-t])&hiMask),
         ...s.map((t,i)=>t>g?0:(-3*turns[g][i]*V[g-t])&hiMask),x>>h]);
       }
      }else {
       const mask=BigInt(hiMask);
       for(let g=0;g<=D;g++){
        const x=(T[g]-P[g])&fullBig;if(x&mask)throw Error('high mismatch');
        equations.push([...s.map((t,i)=>t>g?0:Number((BigInt(turns[g][i])*U[g-t])&mask)),
         ...s.map((t,i)=>t>g?0:Number((BigInt(-3*turns[g][i])*V[g-t])&mask)),Number(x>>BigInt(h))]);
       }
      }

   const lifts=consistent(equations,h);
   if(lifts){viable++;for(const flag of lifts)next.push(row.map((v,i)=>v+(((flag>>i)&1)*2**h)));}
  }
  ledger.push([h,front.length,viable,next.length]);
  if(!next.length)return{a,b,ledger,closed:true};
  front=next;
 }
 return{a,b,ledger,cappedAt:maxH+1};
}



function verify(){
 const result=[];for(const [s,D] of [[[1,2,3],8],[[1,2,4],8],[[1,2,5],8],[[1,2,6],8],[[1,3,4],9],[[1,3,5],8],[[1,3,6],8],[[1,4,5],9],[[1,4,6],8],[[2,3,5],10],[[3,4,7],15]]){
  const sections=[];for(const [ai,bi,G,bits] of orientations(s)){
   const z=twoWeights(s[ai],s[bi],G,1000);if(!z.closed||2*z.ledger.length!==bits)throw Error("unverified transverse bound");
   sections.push({axis:s[ai],other:s[bi],degree:G,closingBits:bits,ledger:z.ledger});
  }
  const runs=qphases(s).map(p=>proofPhase(s,D,p));if(!runs.every(z=>z.closed))throw Error("unclosed "+s);
  result.push({speeds:s,degree:D,sections,phases:runs.length,systems:runs.flatMap(z=>z.ledger).reduce((n,r)=>n+r[1],0),closingBits:2*Math.max(...runs.map(z=>z.ledger.length)),runs});}
 return result;
}
if(typeof module!=='undefined')module.exports={verify};
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(),null,2));

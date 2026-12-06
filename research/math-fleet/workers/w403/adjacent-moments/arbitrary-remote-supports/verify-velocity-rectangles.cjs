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



function evaluator4(s,D,H,F) {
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
    const [C,M1,M2,M3,M4]=R,[o,p,q,r,t]=s,c=base(d,C),a=es(M1),b=es(M2),w=es(M3),y=es(M4);
    const out=big?Array(D+1).fill(0n):new Int32Array(D+1),len=c.length;
    for(let i=0;i<a.length&&i<len&&i*p<=D;i++)for(let j=0;j<b.length&&i+j<len&&i*p+j*q<=D;j++){
      const ab=big?(a[i]*b[j])&mask:Math.imul(a[i],b[j]);
      for(let k=0;k<w.length&&i+j+k<len&&i*p+j*q+k*r<=D;k++){
        const abc=big?(ab*w[k])&mask:Math.imul(ab,w[k]),start=i*p+j*q+k*r;
        for(let l=0;l<y.length&&i+j+k+l<len&&start+l*t<=D;l++){
          const g=start+l*t,carry=i*F[p]+j*F[q]+k*F[r]+l*F[t]-F[g];
          if(carry>=H)continue;
          if(big)out[g]=(out[g]+((abc*y[l]*c[i+j+k+l])<<BigInt(carry)))&mask;
          else out[g]=(out[g]+(Math.imul(Math.imul(abc,y[l]),c[i+j+k+l])<<carry))&bit;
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

function rectValue(axis,trans,N,H,F) {
 const sizes=[0,...axis];while(sizes.length<5)sizes.push(N+1);
 const base=evaluator4(sizes,N,H,F[0]),mask=2**Math.min(H,28)-1,M=2n**BigInt(H)-1n;
 return (d,row)=>{
  const xs=row.slice(0,1+axis.length);while(xs.length<5)xs.push(0);
  const a=base(d,xs),z=base(d+1,xs),m=row.slice(1+axis.length);
  const y=H>28?Array(N+1).fill(0n):new Int32Array(N+1);
  for(let k=0;k<trans.length;k++){const off=trans[k];for(let i=off;i<=N;i++){
    const carry=F[0][i-off]+F[1][off]-F[1][i];
    if(H>28)y[i]=(y[i]+(BigInt(d*m[k])*z[i-off]<<BigInt(carry)))&M;
    else y[i]=(y[i]+(Math.imul(d*m[k],z[i-off])<<carry))&mask;
  }}return[a,y];
 };
}
function rectPhase(axis,trans,N,alpha,beta,den,cap) {
 const F=[0,1].map(j=>Array.from({length:N+2},(_,i)=>Math.ceil((alpha*i+beta*j)/den)));
 const pos=[[0,0],...axis.map(i=>[i,0]),...trans.map(i=>[i,1])],n=pos.length;
 let front=[],ledger=[];
 for(let z=1;z<2**(n-1);z++){
  const masks=[0,...pos.slice(1).map((_,i)=>(z>>i)&1)];
  if(!axis.some((s,i)=>masks[i+1]&&alpha*s%den===0))continue;
  if(!trans.some((s,i)=>masks[axis.length+1+i]&&(alpha*s+beta)%den===0))continue;
  front.push([...masks,...masks]);
 }
 for(let h=1;h<=18;h++){
  if(front.length>cap)return{ledger,cap:h};
  const H=2*h,big=H>28,mod=2**Math.min(H,28)-1,hm=2**h-1,bh=BigInt(hm),bm=2n**BigInt(H)-1n;
  const both=rectValue(axis,trans,N,H,F),next=[];let passed=0;
  for(const state of front){
   const A=state.slice(0,n),B=state.slice(n),P=both(1,A),Q=both(3,B),U=both(2,A),V=both(4,B),system=[];
   for(let j=0;j<=1;j++)for(let i=0;i<=N;i++){
    const slopes=(z,m)=>pos.map(([s,t])=>{
     if(t>j||s>i)return 0;
     const carry=F[t][s]+F[j-t][i-s]-F[j][i];
     return big?Number((BigInt(m)*z[j-t][i-s]<<BigInt(carry))&bh):((m*z[j-t][i-s])<<carry)&hm;
    });
    const val=big?(Q[j][i]-P[j][i])&bm:(Q[j][i]-P[j][i])&mod;
    if(big?(val&bh)!==0n:(val&hm)!==0)throw Error('low mismatch');
    system.push([...slopes(U,1),...slopes(V,-3),big?Number(val>>BigInt(h)):val>>h]);
   }
   const parities=consistent(system,h);if(parities){passed++;for(const f of parities)next.push(state.map((x,i)=>x+(((f>>i)&1)*2**h)));}
  }
  ledger.push([h,front.length,passed,next.length]);if(!next.length)return{closed:true,ledger};front=next;
 }return {ledger,cap:19};
}
function rectProof(axis,trans,N,cap=1024){
 const rows=[];for(const [x,d] of qphases(axis))for(const y of new Set(trans.map(i=>(d-x*i%d)%d))){
  const r=rectPhase(axis,trans,N,x,y,d,cap);rows.push({alpha:x,beta:y,den:d,...r});
 }return {axis,trans,N,closed:rows.every(r=>r.closed),rows};
}
function rectShapes(v,atoms,N){
 const [a,b]=atoms,axis=[],trans=[];
 for(const s of v){if(s%a===0&&s/a<=N)axis.push(s/a);if(s>=b&&(s-b)%a===0&&(s-b)/a<=N)trans.push((s-b)/a);}
 return {axis,trans,N};
}


function auditRectangles() {
 let seed=143157;const rnd=m=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>10)%m;};
 let coefficients=0,highWordColumns=0,samples=0;
 for(let test=0;test<180;test++) {
  const N=3+rnd(15),J=rnd(3),axis=[1,...new Set(Array.from({length:J},()=>2+rnd(N-1)))].sort((a,b)=>a-b);
  const trans=[0,1,...new Set(Array.from({length:Math.max(0,3-axis.length)},()=>2+rnd(N-1)))].sort((a,b)=>a-b);
  const pos=[[0,0],...axis.map(s=>[s,0]),...trans.map(s=>[s,1])],P=qphases(axis),[x,den]=P[rnd(P.length)],y=(den-(x*trans[rnd(trans.length)]%den))%den;
  const F=[0,1].map(j=>Array.from({length:N+2},(_,i)=>Math.ceil((x*i+y*j)/den))), row=pos.map((_,i)=>i?rnd(8):2*rnd(4));
  const d=1+rnd(4), H=4+rnd(5), items=[]; 
  for(let i=0;i<pos.length;i++){const [s,t]=pos[i];for(let e=0;e<4;e++)if(row[i]&(1<<e))items.push([s,t,BigInt(e+F[t][s])]);}
  const direct=[0,1].map(()=>Array(N+1).fill(0n));
  function sub(k,i,j,n,m){if(i>N||j>1)return;if(k===items.length){direct[j][i]+=m;return;}sub(k+1,i,j,n,m);const [u,v,e]=items[k];sub(k+1,i+u,j+v,n+1,(m*BigInt(d+n))<<e);}
  sub(0,0,0,0,1n);
  for(const h of [H,32]){const val=rectValue(axis,trans,N,h,F)(d,row),mask=(1n<<BigInt(h))-1n;
   for(let j=0;j<=1;j++)for(let i=0;i<=N;i++){
    const den=1n<<BigInt(F[j][i]);if(direct[j][i]%den || ((direct[j][i]/den)&mask)!==BigInt(val[j][i]))throw Error("literal rectangle coefficient");
    coefficients++;
   }
  }
  const value=rectValue(axis,trans,N,2*H,F),base=value(d,row),slopes=value(d+1,row),gain=row.map(()=>rnd(2**H)),after=value(d,row.map((m,i)=>m+gain[i]*2**H)), mask=(1n<<BigInt(2*H))-1n;
  for(let j=0;j<=1;j++)for(let i=0;i<=N;i++){
   let v=BigInt(base[j][i]);for(let a=0;a<pos.length;a++){
    const [s,t]=pos[a];if(t<=j && s<=i)v+=BigInt(d*gain[a])*BigInt(slopes[j-t][i-s])<<BigInt(H+F[t][s]+F[j-t][i-s]-F[j][i]);
   }
   if((v&mask)!==BigInt(after[j][i]))throw Error("independent lift column");
   highWordColumns++;
  }samples++;
 }return{samples,coefficients,highWordColumns};
}

function atoms(v){const r=new Uint8Array(v[4]+1),a=[];r[0]=1;for(const x of v)if(!r[x]){a.push(x);for(let n=x;n<r.length;n++)r[n]|=r[n-x];}return a;}

function replayRectangles() {
 const {structural}=require('./verify-five-structure.cjs');
 const {spectrumProof}=require('./verify-five-spectrum.cjs');
 const independent=auditRectangles(),wide=[];
 for(let k=2;k<=4;k++)for(let l=k+1;l<=4*k;l++){
  const N=(k===4&&l===16)?17:16;
  const r=rectProof([1,k,l],[0,1],N,1024);if(!r.closed)throw Error("universal rectangle");wide.push(r);
 }
 const shapes=new Map(),two=[];
 for(let a=2;a<=4;a++)for(const v of structural(a,a).spectra){
  const ab=atoms(v);if(ab.length!==2)continue;two.push(v);
  const s=rectShapes(v,ab,Math.min(17,ab[1]-1)), key=JSON.stringify(s);
  if(!shapes.has(key))shapes.set(key,{s,v:[]});shapes.get(key).v.push(v);
 }
 const rows=[...shapes.values()].map(({s,v})=>({r:rectProof(s.axis,s.trans,s.N,128),v}));
 const good=rows.filter(x=>x.r.closed),phases=good.flatMap(x=>x.r.rows);
 const exceptions=rows.filter(x=>!x.r.closed).flatMap(x=>x.v).filter(v=>atoms(v)[1]>=17);
 const names=exceptions.map(v=>v.join(',')).sort().join(';');
 if(names!=='2,8,17,19,32;3,12,17,20,48;4,16,17,21,64')throw Error('exceptional list');
 const last=exceptions.map(v=>spectrumProof(v)).sort((a,b)=>a.v[0]-b.v[0]);
 const sumSystems=rr=>rr.flatMap(z=>z.ledger).reduce((n,z)=>n+z[1],0),wu=wide.flatMap(z=>z.rows);
 return {independentEvaluation:{examples:independent.samples,literalSubsetCoefficientComparisons:independent.coefficients,highWordColumnComparisons:independent.highWordColumns},
  universal27:{patterns:wide.length,phases:wu.length,systems:sumSystems(wu),maximumHorizontalDegree:17,maximumPrecision:2*Math.max(...wu.map(z=>z.ledger.at(-1)[0]))},
  fiveSpeedCensus:{twoAtomSpectra:two.length,testedRectangles:rows.length,closedRectangles:good.length,closedPhases:phases.length,systems:sumSystems(phases),
    closedPhysicalSpectra:good.reduce((n,x)=>n+x.v.length,0),remainingRemoteExceptions:last.map(z=>({speeds:z.v,phases:z.phases,systems:z.systems,maxPrecision:z.maxPrecision})),
    uncertifiedAfterRectangleAndThreeExceptions:rows.filter(z=>!z.r.closed).reduce((n,x)=>n+x.v.length,0)-last.length}};
}
if(typeof module!=='undefined')module.exports={rectProof,rectPhase,rectShapes,rectValue,auditRectangles,atoms,replayRectangles};
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(replayRectangles(),null,2));

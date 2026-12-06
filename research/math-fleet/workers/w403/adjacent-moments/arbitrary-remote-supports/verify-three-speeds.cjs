function elementary(mask, precision) {
  const mod = 2 ** precision - 1;
  const a = [1];
  for (let i = 0; (mask >>> i) !== 0; i++) {
    if ((mask & (1 << i)) === 0) continue;
    a.push(0);
    for (let j = a.length - 1; j > 0; j--) a[j] = (a[j] + (a[j-1] << i)) & mod;
  }
  return a;
}

function consistent(input,bits) {
  const n=input[0].length-1, mask=2**bits-1, rows=input.map(r=>r.slice());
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
  return true;
}


function model(speeds,degree,H,F) {
 const bits=2**H-1, cache=new Map(), values=new Map();
 const es=m=>{if(!cache.has(m))cache.set(m,elementary(m,H));return cache.get(m);};
 function coeff(d,C) {
  const key=5*C+d;if(values.has(key))return values.get(key);
  const e=es(C), out=[],max=Math.floor(degree/speeds[1]);
  let base=1;
  for(let n=0;n<=max;n++){
   let m=1,k=1;
   for(let j=1;j<e.length;j++){k=Math.imul(k,d+n+j-1)&bits;m=(m+Math.imul(k,e[j]))&bits;}
   out.push(Math.imul(base,m)&bits);base=Math.imul(base,d+n)&bits;
  }
  values.set(key,out);return out;
 }
 return function(d,A) {
  let f=coeff(d,A[0]),out=new Int32Array(degree+1);
  const a=es(A[1]),b=es(A[2]),c=es(A[3]),[_,p,q,r]=speeds;
  for(let i=0;i<a.length&&i*p<=degree;i++)for(let j=0;j<b.length&&i*p+j*q<=degree;j++){
    let mul=Math.imul(a[i],b[j]);
    for(let k=0;k<c.length&&i*p+j*q+k*r<=degree;k++){
     const g=i*p+j*q+k*r;
     const t=i*F[p]+j*F[q]+k*F[r]-F[g];if(t<H)out[g]=(out[g]+(Math.imul(Math.imul(mul,c[k]),f[i+j+k])<<t))&bits;
    }
  }
  return out;
 };
}
function initial3(){
 const out=[];
 for(let z=0;z<8;z++){const a=[0,z&1,(z>>1)&1,(z>>2)&1];out.push([...a,...a]);}
 return out;
}
function lift3(speeds,degree,h0,h1,front,cap,F){
 const tests=Array.from({length:degree+1},(_,i)=>i).filter(i=>!speeds.includes(i)),count=[];
 for(let h=h0;h<h1;h++) {
  const poly=model(speeds,degree,h+1,F),bit=2**h,next=[];
  for(const row of front) {
   const o=poly(1,row.slice(0,4)),t=poly(3,row.slice(4));
   if(tests.some(i=>o[i]!==t[i]))continue;
   const d=speeds.map(v=>(o[v]-t[v])&bit);
   for(let z=0;z<16;z++){
    const r=row.slice();
    for(let i=0;i<4;i++) {const b=((z>>i)&1)*bit;r[i]+=b^d[i];r[4+i]+=b;}
    
    next.push(r);if(next.length>cap)throw Error('frontier cap');
   }
  }
  count.push(next.length);front=next;
 }
 return {front,count};
}
function double3(speeds,degree,h,front,H,F){
 const poly=model(speeds,degree,H,F),mask=2**(H-h)-1,low=2**h-1,full=2**H-1,out=[];
 for(const row of front){
  const a=row.slice(0,4), b=row.slice(4), P=poly(1,a),T=poly(3,b),U=poly(2,a),V=poly(4,b),system=[];
  for(let i=0;i<=degree;i++){
   const rhs=(T[i]-P[i])&full;if(rhs&low)throw Error('bad parent');
   system.push([...speeds.map(s=>i<s?0:(U[i-s]<<(F[s]+F[i-s]-F[i]))&mask),...speeds.map(s=>i<s?0:((-3*V[i-s])<<(F[s]+F[i-s]-F[i]))&mask),rhs>>h]);
  }
  if(consistent(system,H-h))out.push(row);
 }
 return out;
}

function bigModel(speeds,degree,H,F) {
 const mask=(1n<<BigInt(H))-1n, cache=new Map(), bases=new Map();
 function elem(m){
   if(cache.has(m))return cache.get(m);
   const a=[1n];
   for(let i=0;i<31;i++) if(m & (1<<i)){
     a.push(0n);
     for(let k=a.length-1;k;k--) a[k]=(a[k]+(a[k-1]<<BigInt(i)))&mask;
   }
   cache.set(m,a);return a;
 }
 function base(d,M){
  const key=5*M+d;if(bases.has(key))return bases.get(key);
  const e=elem(M),c=[];let dk=1n;
  for(let k=0;k*speeds[1]<=degree;k++){
   let a=1n,m=1n;
   for(let j=1;j<e.length;j++){a=(a*BigInt(d+k+j-1))&mask;m=(m+a*e[j])&mask;}
   c.push((m*dk)&mask);dk=(dk*BigInt(d+k))&mask;
  }
  bases.set(key,c);return c;
 }
 return function(d,row){
  const [C,A,B,D]=row,[o,p,q,r]=speeds;
  const c=base(d,C),a=elem(A),b=elem(B),w=elem(D),out=Array(degree+1).fill(0n);
  for(let i=0;i<a.length&&i*p<=degree;i++)for(let j=0;j<b.length&&i*p+j*q<=degree;j++){
   const pair=(a[i]*b[j])&mask;
   for(let k=0;k<w.length&&i*p+j*q+k*r<=degree;k++) {
    const g=i*p+j*q+k*r;const t=i*F[p]+j*F[q]+k*F[r]-F[g];if(t<H)out[g]=(out[g]+((pair*w[k]*c[i+j+k])<<BigInt(t)))&mask;
   }
  }
  return out;
 };
}
function bigDouble(speeds,degree,h,front,H,F){
 const poly=bigModel(speeds,degree,H,F),mask=(1n<<BigInt(H-h))-1n,full=(1n<<BigInt(H))-1n,lo=(1n<<BigInt(h))-1n,out=[];
 for(const row of front){
  const a=row.slice(0,4),b=row.slice(4),P=poly(1,a),T=poly(3,b),U=poly(2,a),V=poly(4,b),system=[];
  for(let i=0;i<=degree;i++){
   const rhs=(T[i]-P[i])&full;if(rhs&lo)throw Error("bad input word");
   system.push([...speeds.map(s=>i<s?0:Number((U[i-s]<<BigInt(F[s]+F[i-s]-F[i]))&mask)),...speeds.map(s=>i<s?0:Number(((-3n*V[i-s])<<BigInt(F[s]+F[i-s]-F[i]))&mask)),Number(rhs>>BigInt(h))]);
  }
  if(consistent(system,H-h))out.push(row);
 }
 return out;
}
function phases(speeds) {
 const seen=new Set(),out=[];
 for(const n of speeds)for(let e=0;e<n;e++){
  let a=e,b=n;while(b){[a,b]=[b,a%b];}
  const pair=[e/a,n/a],id=pair.join('/');
  if(!seen.has(id)){seen.add(id);out.push(pair);}
 }
 return out;
}
function screenPhase(speeds,L,[a,b],cap=30000) {
 const s=[0,...speeds], F=Array.from({length:L+1},(_,g)=>Math.ceil(a*g/b));
 const admissible=s.map(t=>a*t%b===0);
 let front=initial3().filter(r=>[1,2,3].some(i=>admissible[i]&&r[i])),start=1;
 const row=[];
 for(let h=2;h<=26;h++){
   let low;
   try{low=lift3(s,L,start,h,front,cap,F);} catch(e){
     if(!String(e).includes('frontier cap'))throw e;return{a,b,row,cappedAt:h};
   }
   const high=h<=14?double3(s,L,h,low.front,2*h,F):bigDouble(s,L,h,low.front,2*h,F);
   row.push([h,low.front.length,high.length]);
   if(!high.length)return{a,b,row,closed:true};
   if(high.length>cap/8)return{a,b,row,cappedAt:h};
   front=high;start=h;
 }
 return {a,b,row,cappedAt:27};
}
function testPhases(speeds,L,cap=30000) {
 const runs=phases(speeds).map(ph=>screenPhase(speeds,L,ph,cap));
 return {speeds,L,runs,closed:runs.every(x=>x.closed)};
}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function hasRelation(s,t,w) {
 for(let k=1;k<=4;k++)for(let n=0;n*t<=k*s;n++)if((k*s-n*t)%w===0)return true;
 return false;
}
function requiredTriple(u,v,w) {
 const s=[u,v,w];
 if(!s.every((x,i)=>hasRelation(x,s[(i+1)%3],s[(i+2)%3]))) return false;
 for(let i=0;i<3;i++){
   const a=s[(i+1)%3],b=s[(i+2)%3],k=gcd(a,b),p=Math.min(a,b)/k,q=Math.max(a,b)/k;
   if([[1,2],[1,3],[1,4],[2,3],[3,4]].some(([l,h])=>p===l&&q===h)) {
     if(s[i]>4*q) return false;
   }
 }
 return true;
}
function scan(){
 const vals=[];
 for(let u=1;u<=16;u++)for(let v=u+1;v<=36*u;v++)for(let w=v+1;w<=36*u;w++){
   if(gcd(u,gcd(v,w))!==1)continue;
   if(requiredTriple(u,v,w))vals.push([u,v,w]);
 }
 return vals;
}

function verifyPhases() {
 let state=781313, examples=0, entries=0, derivativeEntries=0;
 function random(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;}
 for(let rep=0;rep<160;rep++) {
  const s=[0,1+random(3),4+random(4),9+random(5)],L=35,opts=phases(s.slice(1));
  const [a,b]=opts[random(opts.length)],F=Array.from({length:L+1},(_,g)=>Math.ceil(a*g/b));
  const row=[2*random(8),random(16),random(16),random(16)],d=1+random(4),h=3+random(5);
  const items=[];
  for(let i=0;i<4;i++)for(let k=0;k<4;k++)if(row[i]&(1<<k))items.push([s[i],k+F[s[i]]]);
  const result=Array(L+1).fill(0n);
  function subsets(i,g,k,w) {
   if(g>L)return;
   if(i===items.length){result[g]+=w;return;}
   subsets(i+1,g,k,w);
   subsets(i+1,g+items[i][0],k+1,(w*BigInt(d+k))<<BigInt(items[i][1]));
  }
  subsets(0,0,0,1n);
  const mod=2n**BigInt(h)-1n,got=model(s,L,h,F)(d,row);
  for(let i=0;i<=L;i++){if(result[i]%(1n<<BigInt(F[i])))throw Error('fractional loss');if(Number((result[i]>>BigInt(F[i]))&mod)!==got[i])throw Error('coefficient discrepancy');entries++;}
  const H=2*h,full=2n**BigInt(H)-1n,evalBig=bigModel(s,L,H,F);
  const old=evalBig(d,row),slope=evalBig(d+1,row),gains=Array.from({length:4},()=>random(2**h));
  const high=row.map((m,i)=>m+(gains[i]<<h));
  // The low word and the independent high word must have disjoint bit ranges.
  if(row.every(m=>m<2**h)) {
   const shifted=evalBig(d,high);
   for(let i=0;i<=L;i++) {
    let expected=old[i];
    for(let j=0;j<4;j++)if(i>=s[j])expected+=BigInt(d*gains[j])*slope[i-s[j]]<<(BigInt(h+F[s[j]]+F[i-s[j]]-F[i]));
    if((expected&full)!==shifted[i])throw Error('phase derivative discrepancy');derivativeEntries++;
   }
  }
  examples++;
 }
 return{examples,entries,derivativeEntries};
}

function report(fourTimes=false) {
 const direct=verifyPhases(), candidates=scan(), cases=[];
 let totalSystems=0, maximumInput=0, maximumPrecision=0, phaseCount=0;
 for (const speeds of candidates) {
   const degree=fourTimes?4*speeds[2]:Math.max(48,4*speeds[2]);
   const result=testPhases(speeds,degree,10000);
   if(!result.closed)throw Error("unfinished triple "+speeds);
   const details=[];
   for(const phase of result.runs){
     const total=phase.row.reduce((n,r)=>n+r[1],0);
     const peak=Math.max(...phase.row.map(r=>r[1]));
     const precision=2*phase.row.at(-1)[0];
     details.push([phase.a,phase.b,precision,total,peak]);
     totalSystems+=total;
     maximumInput=Math.max(maximumInput,peak);
     maximumPrecision=Math.max(maximumPrecision,precision);
     phaseCount++;
   }
   cases.push({speeds,degree,details});
 }
 return {direct,primitiveTriples:cases.length,phaseCount,totalSystems,maximumInput,maximumPrecision,
   columns:["phaseNumerator","phaseDenominator","closingPrecision","systemsTested","largestFrontier"],cases};
}
console.log(JSON.stringify(report(process.argv.includes("--four-times"))));

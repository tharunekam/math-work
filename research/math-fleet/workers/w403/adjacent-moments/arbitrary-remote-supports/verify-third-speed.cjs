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




function value(d,mask,q,D,H){
 const m=(1n<<BigInt(H))-1n, items=[];
 for(let g=0;g<3;g++)for(let r=0;r<24;r++)if(mask[g]&(1<<r))items.push([[0,1,q][g],1n<<BigInt(r)]);
 const dp=[Array(D+1).fill(0n)];dp[0][0]=1n;
 for(const [v,w] of items){
  dp.push(Array(D+1).fill(0n));
  for(let k=dp.length-1;k>0;k--)for(let i=v;i<=D;i++)
    dp[k][i]=(dp[k][i]+w*dp[k-1][i-v])&m;
 }
 const out=Array(D+1).fill(0n);let rising=1n;
 for(let k=0;k<dp.length;k++){for(let i=0;i<=D;i++)out[i]=(out[i]+rising*dp[k][i])&m;rising=rising*BigInt(d+k)&m;}
 return out;
}
function anchored(q){
 const D=6,s=[0,1,q],required=({2:2,3:4,4:9})[q],rows=[];
 let front=[[0,1,0,0,1,0]];
 for(let h=1;h<=20;h++){
  const hm=(1<<h)-1,mod=(1n<<BigInt(2*h))-1n,half=BigInt(hm),next=[];let viable=0;
  for(const row of front){
   const O=row.slice(0,3),E=row.slice(3),P=value(1,O,q,D,2*h),Q=value(3,E,q,D,2*h),U=value(2,O,q,D,2*h),V=value(4,E,q,D,2*h),eq=[];
   for(let i=0;i<=D;i++){
    const rhs=(Q[i]-P[i])&mod;if(rhs&half)throw Error('prefix mismatch');
    eq.push([...s.map(t=>t>i?0:Number(U[i-t]&half)),...s.map(t=>t>i?0:Number((-3n*V[i-t])&half)),Number(rhs>>BigInt(h))]);
   }
   const flags=consistent(eq,h);if(!flags)continue;viable++;
   for(const f of flags){if(h<required&&(f&36))continue;next.push(row.map((v,i)=>v+(((f>>i)&1)<<h)));}
  }
  rows.push([h,front.length,viable,next.length]);if(!next.length)return{q,minimumOffsetGap:required,degrees:6,closingBits:2*h,rows};
  front=next;
 }
 throw Error('open frontier');
}
function verify(){return [2,3,4].map(anchored);}
if(typeof module!=='undefined')module.exports={verify};
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verify(),null,2));

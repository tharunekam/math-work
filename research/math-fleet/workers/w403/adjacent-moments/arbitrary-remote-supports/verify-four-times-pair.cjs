"use strict";

// Each bit i stands for a distinct mark of weight 2^i. Different masks may overlap.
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

function evaluator(p, q, degree, precision) {
  const mod = 2 ** precision - 1;
  const symmetric = [], moments = new Map();
  const es = mask => (symmetric[mask] ??= elementary(mask,precision));
  function base(d, C) {
    const key = 5*C+d;
    if (moments.has(key)) return moments.get(key);
    const coeff = [], e = es(C);
    let rising = 1;
    for (let k = 0; k*p <= degree; k++) {
      let W = 1, r = 1;
      for (let l = 1; l < e.length; l++) {
        r = Math.imul(r,d+k+l-1) & mod;
        W = (W+Math.imul(r,e[l])) & mod;
      }
      coeff.push(Math.imul(rising,W) & mod);
      rising = Math.imul(rising,d+k) & mod;
    }
    moments.set(key,coeff);
    return coeff;
  }
  return function polynomial(d,C,A,B) {
    const a=es(A), b=es(B), c=base(d,C), out=new Int32Array(degree+1);
    for (let i=0; i<a.length && i*p<=degree; i++) {
      for (let j=0; j<b.length && i*p+j*q<=degree; j++) {
        const g=i*p+j*q;
        out[g]=(out[g]+Math.imul(Math.imul(a[i],b[j]),c[i+j])) & mod;
      }
    }
    return out;
  };
}

function initial() {
  return [[0,0,0,0,0,0],[0,0,1,0,0,1],[0,1,0,0,1,0],[0,1,1,0,1,1]];
}

function extend(p,q,degree,start,end,front) {
  const counts=[];
  for (let e=start; e<end; e++) {
    const poly=evaluator(p,q,degree,e+1), bit=2**e, next=[];
    for (const [C,X,Y,B,U,V] of front) {
      const s=poly(1,C,X,Y), t=poly(3,B,U,V);
      let ok=true;
      for (let g=0; g<=degree; g++) {
        if (g!==0 && g!==p && g!==q && s[g]!==t[g]) {ok=false; break;}
      }
      if (!ok) continue;
      const dc=(s[0]-t[0])&bit, dx=(s[p]-t[p])&bit, dy=(s[q]-t[q])&bit;
      for (const b of [0,bit]) for (const u of [0,bit]) for (const v of [0,bit]) {
        const row=[C+(dc^b),X+(dx^u),Y+(dy^v),B+b,U+u,V+v];
        if (e+1>=q && !((row[1]|row[4])&(2**p-1)) && !((row[2]|row[5])&(2**q-1))) continue;
        next.push(row);
      }
    }
    front=next;
    counts.push(front.length);
  }
  return {front,counts};
}

// A modular zero-row certificate rejects a system; a checked solution accepts it.
function consistent(input,bits) {
  const n=6, mask=2**bits-1, rows=input.map(r=>r.slice());
  const perm=[0,1,2,3,4,5], ops=[], orders=[];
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

function doubled(p,q,degree,h,front) {
  const poly=evaluator(p,q,degree,2*h), mod=2**(2*h)-1, mask=2**h-1;
  const survivors=[];
  for(const row of front) {
    const [C,X,Y,B,U,V]=row;
    const a=poly(1,C,X,Y), b=poly(3,B,U,V), left=poly(2,C,X,Y), right=poly(4,B,U,V);
    const system=[];
    for(let g=0;g<=degree;g++) {
      const z=(b[g]-a[g])&mod;
      if(z&mask) throw Error("unqualified input tuple");
      system.push([left[g]&mask,(left[g-p]||0)&mask,(left[g-q]||0)&mask,
        (-3*right[g])&mask,(-3*(right[g-p]||0))&mask,(-3*(right[g-q]||0))&mask,z>>h]);
    }
    if(consistent(system,h)) survivors.push(row);
  }
  return survivors;
}

function main() {
  const output=[];
  for(const [p,q] of [[1,2],[1,3],[1,4],[2,3],[3,4]]) {
    const degree=4*q;
    const low=extend(p,q,degree,1,10,initial());
    const first=doubled(p,q,degree,10,low.front);
    const row={p,q,firstCounts:low.counts,firstInput:low.front.length,firstSurvivors:first};
    if(first.length) {
      const next=extend(p,q,degree,10,14,first);
      const second=doubled(p,q,degree,14,next.front);
      row.middleCounts=next.counts;
      row.secondInput=next.front.length;
      row.secondSurvivors=second.length;
      if(second.length) throw Error("unclosed two-speed profile");
    }
    output.push(row);
  }
  return output;
}
console.log(JSON.stringify(main(),null,2));

'use strict';
const assert=require('node:assert/strict');

function verify() {
  let state=6186721;
  const next=n=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n;};
  const val=x=>{let a=0;while(!(x&1n)){x>>=1n;a++;}return a;};
  const pc=x=>{let a=0;while(x){a+=x%2;x=Math.floor(x/2);}return a;};
  const offsets=(n,avoid=[])=>{
    const pool=Array.from({length:26},(_,i)=>i+1).filter(x=>!avoid.includes(x));
    return Array.from({length:n},()=>pool.splice(next(pool.length),1)[0]);
  };
  function moment(d,C) {
    let row=Array(C.length+1).fill(1n);
    for(const a of C)row=row.slice(0,-1).map((v,i)=>v+(1n<<BigInt(a))*BigInt(d+i)*row[i+1]);
    return row[0];
  }
  const result={gaussTests:0,tiedRawMinima:0,hingePairs:0,intervalGroups:0,multisets:0,pairRedundant:0};
  for(let run=0;run<280;run++) {
    const k=1+next(8),A=offsets(k),V=A.map(()=>1+next(7)),C=offsets(next(4),A);
    for(const d of [1,3]) {
      const terms=[],actual=new Map();
      for(let mask=0;mask<2**k;mask++) {
        let q=0,e=0,s=0;for(let i=0;i<k;i++)if(mask&(1<<i)){q++;e+=A[i];s+=V[i];}
        let coef=moment(d+q,C)<<BigInt(e);
        for(let l=0;l<q;l++)coef*=BigInt(d+l);
        actual.set(s,coef+(actual.get(s)||0n));
        terms.push([s,e+q+pc(d-1)-pc(d+q-1)]);
      }
      const collected=[...actual].map(([s,coef])=>[s,val(coef)]);
      for(const [p,r] of [[-2,1],[0,1],[1,1],[6,1],[17,1],[57,3],[39,7],[99,11],...A.map((a,i)=>[a+1,V[i]])]) {
        const costs=terms.map(([s,v])=>r*v-p*s);
        const G=Math.min(...collected.map(([s,v])=>r*v-p*s));
        const F=A.reduce((z,a,i)=>z+Math.min(0,r*(a+1)-p*V[i]),0);
        const L=Math.floor(Math.log2(k+d))-pc(d-1);
        if(G!==Math.min(...costs)||G>F||G<F-r*L)throw Error('Gauss valuation or hinge enclosure');
        result.gaussTests++;if(costs.filter(x=>x===G).length>1)result.tiedRawMinima++;
      }
    }
  }
  for(let z=0;z<700;z++) {
    const k=1+next(7),V=Array.from({length:k},()=>1+next(6)),W=[];
    for(const v of V){let left=v;while(left){const x=1+next(left);W.push(x);left-=x;}}
    for(let i=0;i<W.length-1;i++){const h=i+next(W.length-i);[W[i],W[h]]=[W[h],W[i]];}
    if(W.length>25)continue;
    const A=offsets(k),B=offsets(W.length),Sknots=A.map((a,i)=>60*(a+1)/V[i]),Tknots=B.map((b,i)=>60*(b+1)/W[i]);
    const points=[...new Set([...Sknots,...Tknots])],knots=[...new Set(Sknots)].sort((a,b)=>a-b);
    const F=(a,v,t)=>a.reduce((s,x,i)=>s+Math.min(0,60*(x+1)-v[i]*t),0);
    const diff=points.map(t=>F(B,W,t)-F(A,V,t)),width=Math.max(...diff)-Math.min(...diff),groups=new Map();
    for(let i=0;i<W.length;i++){const key=W[i]+','+knots.filter(t=>t<=Tknots[i]).length;groups.set(key,(groups.get(key)||0)+1);}
    for(const count of groups.values()){
      if(60*Math.floor((count-1)**2/4)>2*width)throw Error('chord inequality');
      result.intervalGroups++;
    }
    result.hingePairs++;
  }
  function examine(A) {
    result.multisets++;const n=A.length,pairs=new Map();
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){const s=A[i]+A[j];pairs.set(s,(pairs.get(s)||0)+1);}
    if([...pairs.values()].some(c=>c===1))return;
    result.pairRedundant++;
    const remaining=new Set(A.map((_,i)=>i));let blocks=0;
    while(true) {
      let block;const values=new Map(),sums=new Map();
      for(const i of remaining){if(values.has(A[i])){block=[i,values.get(A[i])];break;}values.set(A[i],i);}
      if(!block)for(const i of remaining){for(const j of remaining){
        if(j>=i)continue;const s=A[i]+A[j];
        if(sums.has(s)){block=[i,j,...sums.get(s)];break;}sums.set(s,[i,j]);
      }if(block)break;}
      if(!block)break;
      if(new Set(block).size!==block.length)throw Error('overlapping relation');
      for(const i of block)remaining.delete(i);blocks++;
    }
    if(16*blocks<n)throw Error('relation packing');
    let sums=1n;for(const v of A)sums|=sums<<BigInt(v);
    let size=0n;while(sums){size+=sums&1n;sums>>=1n;}
    if(size**16n*16n**BigInt(n)>2n**BigInt(16*n)*15n**BigInt(n))throw Error('subset-count saving');
  }
  function lists(n,first,A){if(!n){examine(A);return;}for(let a=first;a<=7;a++)lists(n-1,a,[...A,a]);}
  for(let n=2;n<=11;n++)lists(n,1,[]);
  return result;
}

module.exports={verify};
if(require.main===module){const result=verify();assert.deepEqual(result,require('./velocity-multiplicity-check.json'));console.log(result);}

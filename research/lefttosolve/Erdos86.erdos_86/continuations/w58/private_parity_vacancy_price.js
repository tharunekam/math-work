"use strict";
const assert=require("node:assert/strict");
function parity(x){let s=0;while(x){x&=x-1;s^=1;}return s;}
function append(W,h){const q=new Set(W);for(const x of W)q.add(x^h);return [...q].sort((a,b)=>a-b);}
function spaces(n){const found=new Map([["0",[0]]]);for(const a of found.values())for(let v=1;v<2**n;v++){
  const w=append(a,v);found.set(w.join(","),w);}return [...found.values()];}
function common(W,A,B){
  const U=new Set(W.flatMap(w=>A.map(a=>a^w))),V=new Set(W.flatMap(w=>B.map(b=>b^w)));
  return [...U].filter(x=>V.has(x)&&!W.includes(x));
}
const result={dimensions:[],conditionalProductChecks:0,conditionalPriceChecks:0,
  conditionalSurplusChecks:0,weightedRegularizations:0,binaryRowChecks:0};
for(let n=2;n<=3;n++){
  const N=2**n,wspaces=spaces(n),axes=Array.from({length:n},(_,i)=>i),universe=axes.length*N/2;
  let total=0;
  const ids=axes.map(()=>Array(N));let c=0;
  for(const i of axes)for(let x=0;x<N;x++)if(!(x&(1<<i)))ids[i][x]=ids[i][x^(1<<i)]=c++;
  const squares=[];
  for(let x=0;x<N;x++)for(const i of axes)if(!(x&(1<<i)))for(let j=i+1;j<n;j++)if(!(x&(1<<j))){
    const s=[ids[i][x],ids[j][x],ids[i][x^(1<<j)],ids[j][x^(1<<i)]];
    squares.push(s.reduce((a,b)=>a|(1<<b),0));
  }
  for(let mask=0;mask<2**universe;mask++){
    if(squares.some(s=>(s&mask)===s))continue;
    total++;
    const rows=ids.map(a=>a.map(i=>(mask>>>i)&1));
    const V=rows.map(row=>{
      let sp=[0];
      for(let a=1;a<N;a++)if(row.reduce((z,b,x)=>z+(parity(x&a)?-b:b),0))sp=append(sp,a);
      return sp;
    });
    for(const i of axes)assert.ok(V[i].every(a=>!(a&(1<<i))));
    for(const W of wspaces){
      const blocks=new Map, fiber=[];
      for(let x=0;x<N;x++){
        const key=W.map(a=>parity(x&a)).join("");
        if(!blocks.has(key))blocks.set(key,[]);
        blocks.get(key).push(x);fiber[x]=blocks.get(key);
      }
      for(const xs of blocks.values()){
        const d=xs.length,mu=rows.map(r=>xs.reduce((s,x)=>s+r[x],0));
        // In Q2/Q3 direct exhaustive ambient surplus maximum in each restricted face <=1.
        const excess=mu.reduce((a,b)=>a+Math.max(0,2*b-d),0);
        assert.ok(excess<=2*d*W.length);result.conditionalSurplusChecks++;
        for(const i of axes)for(let j=i+1;j<n;j++){
          if(common(W,V[i],V[j]).length)continue;
          let oi=0,oj=0,zi=0,zj=0,empty=0,full=0,mi=0,mj=0;
          for(const x of xs){
            const u=rows[i][x]+rows[i][x^(1<<j)],v=rows[j][x]+rows[j][x^(1<<i)];
            oi+=+(u===2);oj+=+(v===2);zi+=+(u===0);zj+=+(v===0);
            empty+=+(u===0&&v===0);full+=+(u===2&&v===2);mi+=u;mj+=v;
          }
          assert.equal(oi*oj,full*d);assert.equal(zi*zj,empty*d);
          result.conditionalProductChecks+=2;
          assert.equal(full,0);
          assert.ok(mi+mj+2*empty-2*d<=Math.max(mi-d,0)+Math.max(mj-d,0));
          result.conditionalPriceChecks++;
        }
      }
    }
    const rank=Math.max(...V.map(v=>Math.log2(v.length)));
    for(const W of wspaces) {
      const d=Math.log2(W.length);
      const members=axes.filter(i=>W.every(h=>V[i].includes(h)));
      if(!members.length)continue;
      const blocks=new Map;
      for(let x=0;x<N;x++){
        const key=W.map(h=>parity(h&x)).join("");
        if(!blocks.has(key))blocks.set(key,[]);
        blocks.get(key).push(x);
      }
      const charged=axes.map(i=>[...blocks.values()].reduce((s,cell)=>s+Math.max(0,2*cell.reduce((q,x)=>q+rows[i][x],0)-cell.length),0));
      // Exact finite positive-surplus constants 1/2,1/2,1 suffice in ranks <=2.
      assert.ok(members.reduce((a,i)=>a+charged[i],0)<=([1,1,2][rank-d])*N);
      result.subspaceBudgets=(result.subspaceBudgets||0)+1;
      for(const i of members)for(const j of members)if(i<j&&V[i].filter(h=>V[j].includes(h)).length===W.length){
        let cost=-N;
        for(let x=0;x<N;x++){
          cost+=rows[i][x]+rows[j][x]+
            +(rows[i][x]+rows[j][x]+rows[i][x^(1<<j)]+rows[j][x^(1<<i)]===0);
        }
        assert.ok(2*cost<=charged[i]+charged[j]);
        result.intersectionCharges=(result.intersectionCharges||0)+1;
      }
    }
    for(const weights of [axes.map(()=>1),axes.map(i=>1<<i)]){
      const sum=weights.reduce((a,b)=>a+b,0),r=Math.max(...V.map(v=>Math.log2(v.length)));
      for(const reciprocalTolerance of [2,4]){
        let W=[0],moves=0;
        while(true){
          const freq=new Map;let bad=0;
          for(const i of axes){
            const Q=new Set(V[i].map(a=>Math.min(...W.map(b=>a^b))));
            for(const h of Q)if(h)freq.set(h,(freq.get(h)||0)+weights[i]);
            for(const j of axes)if(i!==j && common(W,V[i],V[j]).length)bad+=weights[i]*weights[j];
          }
          if(bad*reciprocalTolerance<=sum*sum)break;
          const [h,highest]=[...freq.entries()].sort((a,b)=>b[1]-a[1])[0];
          assert.ok(highest*(2**r-1)*reciprocalTolerance>sum);
          W=append(W,h);moves++;
        }
        assert.ok(moves<=r*(2**r-1)*reciprocalTolerance);result.weightedRegularizations++;
      }
    }
  }
  result.dimensions.push({n,squareFreeGraphs:total,characterSubspaces:wspaces.length});
}
for(const mi of [0,1,2,3,4])for(const mj of [0,1,2,3,4])for(const oi of [0,1,2])
  for(const oj of [0,1,2]){
    // Finite projection of two independent pairs with a 2-point denominator.
    const zi=2-mi+oi,zj=2-mj+oj;
    if(oi*oj||oi>mi/2||oj>mj/2||zi<0||zj<0||zi>2||zj>2)continue;
    assert.ok(2*(mi+mj)+2*zi*zj-8<=2*Math.max(0,mi-2)+2*Math.max(0,mj-2));
    result.binaryRowChecks++;
  }
result.approximatePairChecks=0;
for(let den=1;den<=8;den++)for(let ai=0;ai<=den;ai++)for(let zi=0;zi+ai<=den;zi++)
for(let aj=0;aj<=den;aj++)for(let zj=0;aj+zj<=den;zj++){
  if(ai>aj)continue;
  const mi=den+ai-zi,mj=den+aj-zj;
  assert.ok((mi+mj-2*den)*den+2*zi*zj<=den*(Math.max(mj-den,0)+2*ai));
  result.approximatePairChecks++;
}
result.expensivePairSelections=0;
const small=spaces(2);
for(let code=0;code<small.length**4;code++){
  let rest=code;
  const V=Array.from({length:4},()=>{const v=small[rest%small.length];rest=Math.floor(rest/small.length);return v;});
  const B=Math.max(...V.map(v=>v.length-1));
  if(!B)continue;
  const pairs=[];
  for(let i=0;i<4;i++)for(let j=0;j<i;j++)if(V[i].some(a=>a&&V[j].includes(a)))pairs.push([i,j]);
  for(const w of [[1,1,1,1],[1,2,3,4]])for(let e=1;e<2**pairs.length;e++){
    const total=w.reduce((a,b)=>a+b,0);
    const sel=pairs.filter((_,j)=>e&(1<<j));
    const mass=sel.reduce((a,[i,j])=>a+2*w[i]*w[j],0);
    let found=false;
    for(let h=1;h<4;h++){
      const side=w.reduce((a,p,i)=>a+(V[i].includes(h)?p:0),0);
      const inside=sel.reduce((a,[i,j])=>a+(V[i].includes(h)&&V[j].includes(h)?2*w[i]*w[j]:0),0);
      if(side && 8*B*side*total>=mass && 4*B*inside*total*total>=mass*side*side)found=true;
    }
    assert.ok(found);result.expensivePairSelections++;
  }
}
process.stdout.write(JSON.stringify(result,null,2)+"\n");

"use strict";
function run(){
  const assert=(ok,s)=>{if(!ok)throw Error(s);};
  const abs=x=>x<0n?-x:x;
  function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
  function dot(a,b){return a.reduce((s,x,i)=>s+x*b[i],0n);}
  function groups(V){
    const G=new Map();
    for(const v of V){const k=v.findIndex(x=>x!==0n),g=v.reduce(gcd,0n)*(v[k]<0n?-1n:1n),w=v.map(x=>x/g),key=w.join(",");
      if(!G.has(key))G.set(key,{w,vs:[]});G.get(key).vs.push(v);}
    return [...G.values()];
  }
  function project(V,w){
    const k=w.findIndex(x=>x!==0n);
    return V.map(v=>v.flatMap((x,i)=>i===k?[]:[w[k]*x-w[i]*v[k]])).filter(v=>v.some(x=>x!==0n));
  }
  function generic(V,d){
    for(let a=1n;;a++){let x=1n;const h=Array.from({length:d},()=>{const y=x;x*=a;return y;});
      if(V.every(v=>dot(v,h)!==0n))return h;}
  }
  function rank(V){
    if(!V.length)return 0;return 1+rank(project(V,V[0]));
  }
  const tally={already_even:0,odd_wall:0,even_line_freeze:0,odd_order_freeze:0,rank_zero:0};
  function certificate(vectors){
    let V=vectors.map(v=>v.map(BigInt)),order=V.length,r0=rank(V),loss=0;
    function restrict(w){const r=rank(V);V=project(V,w);assert(rank(V)===r-1,"rank drop");loss++;}
    if(order%2){const line=groups(V).find(g=>g.vs.length%2);assert(line,"odd class");restrict(line.w);tally.odd_order_freeze++;}
    assert(!(V.length%2),"even remaining order");let h=generic(V,V[0]?.length||0);
    const count=(vs,h)=>vs.filter(v=>dot(h,v)>0n).length;
    if(V.length===0)tally.rank_zero++;
    else if(count(V,h)%2===0)tally.already_even++;
    else{
      const G=groups(V),odd=G.find(g=>g.vs.length%2);
      if(odd){const w=odd.w,k=w.findIndex(x=>x!==0n),images=project(V,w),g=generic(images,w.length-1);
        let j=0;const h0=w.map((_,i)=>i===k?0n:w[k]*g[j++]);h0[k]=-dot(h0,w)/w[k];
        assert(dot(h0,w)===0n,"wall");const M=V.reduce((a,v)=>a+abs(dot(v,w)),1n);
        const left=h0.map((x,i)=>M*x+w[i]),right=h0.map((x,i)=>M*x-w[i]);
        assert(V.every(v=>dot(left,v)!==0n&&dot(right,v)!==0n),"generic across same wall");
        assert((count(V,left)+count(V,right))%2===1,"wall flips parity");h=count(V,left)%2?right:left;tally.odd_wall++;
      }else{
        const oddPos=G.find(g=>count(g.vs,h)%2);assert(oddPos&&oddPos.vs.length>=2,"even mixed class");
        restrict(oddPos.w);h=generic(V,V[0]?.length||0);tally.even_line_freeze++;
      }
    }
    const pos=count(V,h),neg=V.length-pos;assert(!(pos%2||neg%2),"paired even endpoints");
    assert(3*loss+V.length+6<=order+(order%2?9:7),"rank inequality constant");
    assert(r0===rank(V)+loss,"accumulated rank");return loss;
  }
  let seed=121409,rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296);},trials=0;
  for(let d=1;d<=5;d++)for(let t=0;t<800;t++){
    const n=1+rnd(22),types=[];
    for(let i=0;i<1+rnd(6);i++){let v;do{v=Array.from({length:d},()=>rnd(7)-3);}while(v.every(x=>x===0));types.push(v);}
    const V=Array.from({length:n},()=>{const v=types[rnd(types.length)],k=(rnd(2)?1:-1)*(1+rnd(3));return v.map(x=>k*x);});
    certificate(V);trials++;
  }
  for(let r=1;r<=8;r++){const V=[];for(let i=0;i<r;i++){const v=Array.from({length:r},(_,j)=>Number(j===i));V.push(v,v.map(x=>-x));}
    certificate(V);certificate([...V,V[0]]);trials+=2;}
  assert(tally.odd_wall&&tally.even_line_freeze,"all parity interventions exercised");
  return {status:"passed",exact_signed_configurations:trials,constructions:tally};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(run(),null,2));


"use strict";
function isqrt(n) {
  if (n < 0n) throw new RangeError("negative radicand");
  if (n < 2n) return n;
  let x = 1n << BigInt(Math.ceil(n.toString(2).length / 2));
  for (;;) {
    const next = (x + n / x) / 2n;
    if (next >= x) return x;
    x = next;
  }
}
function triangular(n) { return n * (n + 1n) / 2n; }
function indexOfTriangle(a) {
  const s = 8n * a + 1n;
  const r = isqrt(s);
  return r * r === s ? (r - 1n) / 2n : null;
}
function difference(a) {
  const s = String(a);
  let v = "";
  for (let i = 1; i < s.length; i++) v += Math.abs(s.charCodeAt(i) - s.charCodeAt(i - 1));
  return BigInt(v || "0");
}

function graphThrough(rows, H=12) {
  if (!Number.isInteger(H)||H<1||H>12) throw new RangeError("Verified archive covers widths through 12.");
  const archive=10n**23n, data=rows.map(([n,j])=>({ n:BigInt(n), j:BigInt(j), a:triangular(BigInt(n)) })).filter(v=>v.a>0n);
  const nodes=new Set(data.map(p=>String(p.a))), byH=[], edges=[];
  const verified=new Set();
  for(const v of data) {if(difference(v.a)!==triangular(v.j)||v.a>=archive||verified.has(String(v.a))) throw new Error("Invalid archive");verified.add(String(v.a));}
  if(data.length!==146) throw new Error("Positive archive size");
  for(let h=1;h<=H;h++) {
    const scale=10n**BigInt(h);let crossingChecked=0;const crossing=[], tested=[];
    for(const {a} of data){
      const p=a/scale;
      if(nodes.has(String(p))) edges.push([String(p),String(a),h]);
      const hi=(a+1n)*scale-1n,lo0=a*scale,lo=lo0<archive?archive:lo0;
      if(lo>hi)continue;
      let m=(isqrt(8n*lo+1n)-1n)/2n;
      if(triangular(m)<lo)m++;
      for(let x=triangular(m);x<=hi;m++,x+=m){
        crossingChecked++;const d=difference(x),j=indexOfTriangle(d);
        const floor=(isqrt(8n*d+1n)-1n)/2n; tested.push([a,x,m,d,floor,triangular(floor),triangular(floor+1n)].map(String));
        if(j!==null) crossing.push([a,x,m,d,j].map(String));
      }
    }
    byH.push({width:h,crossingChecked,crossing,tested});
  }
  if (byH.some(r=>r.crossing.length)) throw Error("Handle new vertices before classifying components");
  const all=[];
  for(let h=1;h<=H;h++){
    const adj=new Map([...nodes].map(k=>[k,[]]));const used=new Set();
    for(const [p,b,w] of edges)if(w<=h){adj.get(p).push(b);adj.get(b).push(p);}
    const components=[];
    for(const a of nodes)if(!used.has(a)){
      const stack=[a],c=[];used.add(a);
      while(stack.length){const x=stack.pop();c.push(x);for(const y of adj.get(x))if(!used.has(y)){used.add(y);stack.push(y);}}
      if(c.length>=3) components.push(c.sort((x,y)=>x.length-y.length||x.localeCompare(y)));
    }
    components.sort((a,b)=>b.length-a.length||a[0].length-b[0].length||a[0].localeCompare(b[0]));
    const sizes=components.map(c=>c.length);
    const eligibleEdges=edges.filter(e=>e[2]<=h),compVertices=new Set(components.flat());
    const triples=eligibleEdges.reduce((t,[a,b])=>t+eligibleEdges.filter(e=>e[0]===b).length,0);
    all.push({maxWidth:h,largeComponentSizes:sizes,largeComponentEdges:eligibleEdges.filter(e=>compVertices.has(e[0])).length,directedTwoStepPaths:triples,components});
  }
  return {H,archivePositive:data.length,byH,edges,all};
}
if(require.main===module){
  const rows=require("./even-widths/w125-index-pairs.json");
  process.stdout.write(JSON.stringify(graphThrough(rows),null,2)+"\n");
}

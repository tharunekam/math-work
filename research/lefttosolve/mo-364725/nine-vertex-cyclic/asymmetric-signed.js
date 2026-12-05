function signedPerturbations(seed, residual, basePrime, verifyCase=null) {
  function subsets(start, count, prefix, out) {
    if(!count) {out.push(prefix);return out;}
    for(let i=start;i<=9-count;i++) subsets(i+1,count-1,prefix.concat(i),out);
    return out;
  }
  const tris=subsets(0,3,[],[]), edges=subsets(0,2,[],[]), tets=subsets(0,4,[],[]);
  const key=f=>f.join(",");
  function signedColumns(faces, lower, apex) {
    const chart=lower.filter(f=>!f.includes(apex));
    const pos=new Map(chart.map((f,i)=>[key(f),i]));
    return faces.map(f=>{
      const c=new Int8Array(chart.length);
      for(let i=0;i<f.length;i++){
        const g=f.slice(0,i).concat(f.slice(i+1));
        const j=pos.get(key(g));if(j!==undefined)c[j]=i%2?-1:1;
      }
      return c;
    });
  }
  const allCharts=Array.from({length:9},(_,v)=>signedColumns(tets,tris,v));
  const edgeChart=signedColumns(tris,edges,8);
  const triIds=new Map(tris.map((f,i)=>[key(f),i]));
  const incidence=tets.map(f=>f.map((_,i)=>triIds.get(key(f.slice(0,i).concat(f.slice(i+1))))));
  function rowMatrix(ids,cols) {
    return Array.from({length:cols[0].length},(_,i)=>ids.map(j=>cols[j][i]));
  }
  function independentRows(matrix, order, p) {
    const basis=[], selected=[], inverses={};
    for(const i of order){
      const row=matrix[i].map(x=>(x+p)%p);
      for(let j=0;j<row.length;j++) {
        const a=row[j];if(!a)continue;
        const b=basis[j];
        if(!b) {
          let u=inverses[a];
          if(u===undefined){
            let k=a,l=p, i0=1,i1=0;
            while(l){const t=Math.floor(k/l);[k,l]=[l,k-t*l];[i0,i1]=[i1,i0-t*i1];}
            u=(i0%p+p)%p;inverses[a]=u;
          }
          basis[j]=row.map(v=>(v*u)%p);selected.push(i);break;
        }
        for(let k=j;k<row.length;k++) row[k]=(row[k]+p*p-a*b[k])%p;
      }
    }
    return selected;
  }
  function exactDeterminant(input,big=false) {
    const zero=big?0n:0,one=big?1n:1;
    const a=input.map(r=>big?r.map(BigInt):r.slice());
    let sign=one,denom=one;
    for(let j=0;j<a.length-1;j++){
      if(!a[j][j]) {
        let k=j+1;while(k<a.length&&!a[k][j]) k++;
        if(k===a.length)return 0;
        [a[j],a[k]]=[a[k],a[j]];sign=-sign;
      }
      const pivot=a[j][j];
      for(let i=j+1;i<a.length;i++) {
        const c=a[i][j];
        for(let k=j+1;k<a.length;k++){
          const v=a[i][k]*pivot,w=c*a[j][k],x=v-w;
          if(!big&&!(Number.isSafeInteger(v)&&Number.isSafeInteger(w)&&Number.isSafeInteger(x)))
            return exactDeterminant(input,true);
          if(x%denom!==zero)throw Error("inexact Bareiss division");
          a[i][k]=x/denom;
        }
      }
      denom=pivot;
    }
    const d=Number(sign*(a.length?a[a.length-1][a.length-1]:one));
    if(!Number.isSafeInteger(d))throw Error("determinant exceeds safe integer range");
    return d;
  }
  function factors(value){
    let n=Math.abs(value),answer=[];
    for(let p=2;p*p<=n;p++) if(n%p===0){
      answer.push(p);while(n%p===0)n/=p;
    }
    if(n>1)answer.push(n);return answer;
  }
  const counts={}, unresolved=[], examples={};
  for(let seq=0;seq<residual.length;seq++) {
    const [del,add]=residual[seq];
    const f=seed.filter(t=>!del.includes(t)).concat(add);
    const ts=[...new Set(f.flatMap(i=>incidence[i]))];
    const lower=rowMatrix(ts,edgeChart);
    const lowerOrder=lower.map((_,i)=>i);
    const matrices=new Map();
    const at=v=>{if(!matrices.has(v))matrices.set(v,rowMatrix(f,allCharts[v]));return matrices.get(v);};
    const natural=Array.from({length:56},(_,i)=>i);
    const seen=new Set();
    const testPrime=p=>{
      if(p>1000000 || seen.has(p))return null;
      seen.add(p);
      const k=independentRows(at(8),natural,p).length;
      if(k<f.length)return ["top_"+p,k];
      const l=independentRows(lower,lowerOrder,p).length;
      if(ts.length-l>f.length)return ["middle_"+p,l];
      return null;
    };
    let result=testPrime(basePrime);
    let rand=(basePrime*0x12345+seq+1)>>>0;
    const random=()=>{rand=(Math.imul(rand,1664525)+1013904223)>>>0;return rand;};
    for(let trial=0;!result && trial<8;trial++) for(const v of [8,7,6,5,4,3,2,1,0]){
      const mat=at(v),order=natural.slice();
      if(!trial)order.sort((i,j)=>mat[i].reduce((s,x)=>s+!!x,0)-mat[j].reduce((s,x)=>s+!!x,0));
      else for(let i=order.length-1;i>0;i--){let j=random()%(i+1);[order[i],order[j]]=[order[j],order[i]];}
      const rows=independentRows(mat,order,2);
      if(rows.length!==f.length)throw Error("unexpected binary dependence");
      const d=exactDeterminant(rows.map(i=>mat[i]));
      if(d%2===0)throw Error("unexpected even physical minor");
      if(Math.abs(d)===1){result=["unit",v,rows];break;}
      for(const p of factors(d)) {result=testPrime(p);if(result)break;}
      if(result)break;
    }
    if(!result){unresolved.push([del,add]);result=["unresolved"];}
    if (verifyCase) verifyCase(f,result);
    counts[result[0]]=(counts[result[0]]||0)+1;
    if(!examples[result[0]])examples[result[0]]={del,add,result};
  }
  return {counts,unresolved,examples};
}

if (typeof module !== "undefined") module.exports = signedPerturbations;
if (typeof require !== "undefined" && require.main === module) {
  const fs = require("node:fs");
  const inputs = JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  const results = [];
  for (const input of inputs) {
    let counts = {}, open = [];
    const p = input.p===7 ? 3 : 5;
    for (let i=0;i<input.residual.length;i+=1500) {
      const result = signedPerturbations(input.seed,input.residual.slice(i,i+1500),p);
      for (const [key,n] of Object.entries(result.counts)) counts[key]=(counts[key]||0)+n;
      open.push(...result.unresolved);
    }
    results.push({seed:input.p,counts,unresolved:open});
  }
  console.log(JSON.stringify(results));
}

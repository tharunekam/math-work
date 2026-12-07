import {readFileSync} from 'node:fs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
function det(rows){let a=rows.map(r=>r.map(BigInt)),n=a.length,sg=1n,den=1n;for(let i=0;i<n-1;i++){let p=i;while(p<n&&!a[p][i])p++;if(p===n)return 0n;if(p!==i){[a[i],a[p]]=[a[p],a[i]];sg=-sg}let d=a[i][i];for(let j=i+1;j<n;j++)for(let k=i+1;k<n;k++)a[j][k]=(a[j][k]*d-a[j][i]*a[i][k])/den;den=d}return sg*a[n-1][n-1]}
function equality(graph,data) {
  const sum=xs=>xs.reduce((a,b)=>a+b,0);
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const assert=(b,m)=>{if(!b)throw Error(m);};
  const bit=(m,i)=>(m>>i)&1;
  const legal=Array.from({length:2048},(_,i)=>i).filter(m=>graph.edges.every(([i,j])=>!(bit(m,i)&&bit(m,j))));
  const results=[];
  for (const c of data.patterns.slice(0,3)) {
    const row=m=>graph.R.map((_,i)=>bit(m,i)).concat(c.directions.map(i=>+(0===(m&data.soft[i]))));
    const score=m=>sum(row(m).map((v,i)=>v*c.coefficients[i]));
    const sites=legal.filter(m=>score(m)===c.limit), n=sites.length;
    const supply=new Map(c.supply), weights=sites.map(m=>supply.get(m));
    const K=c.total,M=c.limit, cap=weights.map(z=>2*z);
    assert(c.coefficients.every(x=>x>0),'all rows binding');
    assert(same([...sites].sort((a,b)=>a-b),graph.R.concat(c.directions.map(i=>data.hard[i])).sort((a,b)=>a-b)),'tight site support');
    assert(weights.every(w=>Number.isSafeInteger(w)&&w>0)&&sum(weights)===K,'integer ratio');
    const A=Array.from({length:n},(_,i)=>sites.map(m=>row(m)[i]));
    const determinant=Number(det(A));
    assert(determinant!==0&&A.every(r=>sum(r.map((x,i)=>x*weights[i]))===M),'unique site sizes');
    const gcd=(a,b)=>b===0?a:gcd(b,a%b);
    assert(weights.reduce(gcd)===1,'primitive class sizes');
    assert(sites.every(m=>graph.R.every((r,i)=>bit(m,i)===+((m&r)===0))),'physical realization of every marked profile');
    const edges=[];
    for(let j=0;j<n;j++) for(let i=0;i<j;i++) if((sites[i]&sites[j])===0)edges.push([i,j]);
    for(const [i,j] of edges) for(let k=0;k<n;k++) assert((sites[i]&sites[k])!==0||(sites[j]&sites[k])!==0,'physical triangle');
    assert(sites.every(m=>sum(weights.map((z,i)=>((sites[i]&m)===0?z:0)))===M),'class-wise saturation');
    const vertices=new Map(); let pivotMasks=0;
    for(let p=0;p<n;p++) for(let m=0;m<2**n;m++) {
      if(bit(m,p)) continue;
      const y=cap.map((b,i)=>bit(m,i)?b:0), r=K-sum(y);
      if(r<0||r>cap[p]) continue;
      y[p]=r; pivotMasks++;
      const energy=sum(edges.map(([i,j])=>y[i]*y[j]));
      vertices.set(y.join(','),{y,energy});
    }
    const entries=[...vertices.values()], optimum=Math.min(...entries.map(t=>t.energy));
    const opt=entries.filter(t=>t.energy===optimum).map(t=>t.y);
    const entry={directions:c.directions,ordered_profiles:sites,integer_class_sizes:weights,total:K,degree:M,edges,incidence_determinant:determinant,
      feasible_pivot_vectors:pivotMasks,distinct_box_vertices:entries.length,least_energy:[optimum,4*K*K],minimizing_vertices:opt};
    if(K===32){
      assert(opt.length===4,'32-center vertices'); const possible=[];
      for(let b=1;b<2**opt.length;b++){
        const y=opt.filter((_,i)=>bit(b,i));
        const fixed=cap.map((k,i)=>y.every(v=>v[i]===0)?0:y.every(v=>v[i]===k)?k:null);
        const free=cap.map((_,i)=>i).filter(i=>fixed[i]===null);
        const fractionalIndependent=edges.every(([i,j])=>!free.includes(i)||!free.includes(j));
        const face=entries.filter(t=>fixed.every((a,i)=>a===null||t.y[i]===a));
        if(fractionalIndependent&&face.every(t=>t.energy===optimum)&&face.length===y.length)
          possible.push({minimizer_indices:opt.flatMap((_,i)=>bit(b,i)?[i]:[]),free});
      }
      assert(possible.length===4&&possible.every(p=>p.free.length===0),'four isolated physical halves');
      entry.closure_of_minimizers=possible;
    }
    results.push(entry);
  }
  return{schema:'w113-grotzsch-first-three-equality-1',source:'verified-jin.json',models:results};
}
const original=read('./verified-jin.json');
console.log(JSON.stringify(equality(original.data??original,read('./direction-witnesses.json')),null,2));

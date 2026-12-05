// Compute and audit short positive anchors on the original interval.
import {readFileSync,writeFileSync} from "node:fs";
function allAnchors(centres,exact=false,restarts=512){
  const sites=Array.from({length:90},(_,i)=>i),bits=sites.map(i=>1n<<BigInt(i)),aps=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++)aps.push([a,a+d,a+2*d,a+3*d]);
  const count=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
  const coords=word=>sites.filter(i=>(word&bits[i])!==0n);
  function solve(M){
    if(count(M)!==40||aps.some(r=>r.every(i=>M&bits[i])))throw Error("invalid extremizer");
    const outside=sites.filter(i=>!(bits[i]&M)),families=[];
    for(const x of outside){
      const list=[];
      aps.forEach((row,id)=>{if(row.includes(x)&&row.every(i=>i===x||(M&bits[i])))list.push({id,m:row.filter(i=>i!==x).reduce((s,i)=>s|bits[i],0n)});});
      if(!list.length)throw Error("centre admits an extension");
      families.push(list);
    }
    const covered=A=>families.every(f=>f.some(q=>(q.m&A)===q.m));
    let best=M,bound=40;
    const activeRows=[],inc=sites.map(()=>[]),baseline=families.map(f=>f.length);
    for(let y=0;y<families.length;y++)for(const q of families[y]){
      const idx=activeRows.length;activeRows.push(y);
      for(const x of coords(q.m))inc[x].push(idx);
    }
    for(let k=0;k<restarts;k++){
      let seed=(0x5fb72915^k)>>>0;const next=()=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed;};
      const order=coords(M);for(let i=order.length-1;i;i--){let j=next()%(i+1);[order[i],order[j]]=[order[j],order[i]];}
      let A=M;const alive=new Uint8Array(activeRows.length).fill(1),degrees=Uint8Array.from(baseline),delta=new Uint8Array(50);
      for(const x of order){
        let ok=true;for(const id of inc[x])if(alive[id]){const y=activeRows[id];if(++delta[y]===degrees[y])ok=false;}
        if(ok){A^=bits[x];for(const id of inc[x])if(alive[id]){alive[id]=0;degrees[activeRows[id]]--;}}
        for(const id of inc[x])delta[activeRows[id]]=0;
      }
      if(count(A)<bound){bound=count(A);best=A;}
    }
    const memo=new Set();let nodes=0;
    function search(A){
      nodes++;if(memo.has(A))return;memo.add(A);let c=count(A);
      if(c>=bound)return;
      const options=[];let forced=0n;
      for(const f of families){
        if(f.some(q=>(q.m&A)===q.m))continue;
        const raw=[...new Set(f.map(q=>q.m&~A))].sort((l,r)=>count(l)-count(r));
        const opts=[];for(const q of raw)if(!opts.some(s=>(s&q)===s))opts.push(q);
        const union=opts.reduce((u,q)=>u|q,0n),common=opts.reduce((u,q)=>u&q,opts[0]);
        forced|=common;options.push({opts,union,minimum:count(opts[0])});
      }
      if(!options.length){best=A;bound=c;return;}
      if(forced){search(A|forced);return;}
      const sorted=options.slice().sort((a,b)=>b.minimum-a.minimum||count(a.union)-count(b.union));
      let occupied=0n,lb=0;
      for(const p of sorted)if(!(p.union&occupied)){occupied|=p.union;lb+=p.minimum;}
      if(c+lb>=bound)return;
      const p=options.sort((a,b)=>a.opts.length-b.opts.length||b.minimum-a.minimum)[0];
      for(const q of p.opts)search(A|q);
    }
    if(exact)search(0n);if(count(best)!==bound||!covered(best))throw Error("bad positive anchor");
    const witnesses=families.map((f,i)=>{const q=f.find(r=>(r.m&best)===r.m);return [outside[i],...aps[q.id]];});
    return {centre:String(M),anchor:coords(best),size:bound,exact_minimum:exact,search_nodes:nodes,obstructions:witnesses};
  }
  return centres.map(s=>solve(BigInt(s)));
}
function reflectBest(records){
  const reflect=m=>{let n=0n;for(let i=0;i<90;i++)if(BigInt(m)&(1n<<BigInt(i)))n|=1n<<BigInt(89-i);return String(n);};
  const by=new Map(records.map(q=>[q.centre,q]));
  return records.map(q=>{
    const p=by.get(reflect(q.centre));if(!p||p.size>=q.size)return q;
    return {...q,anchor:p.anchor.map(x=>89-x).sort((a,b)=>a-b),size:p.size,
      obstructions:p.obstructions.map(([x,a,b,c,d])=>[89-x,89-d,89-c,89-b,89-a]).sort((a,b)=>a[0]-b[0])};
  });
}
const [input,output]=process.argv.slice(2);
const result=reflectBest(allAnchors(JSON.parse(readFileSync(input)),process.argv.includes("--exact"),Number(process.argv[4]??2048)));
writeFileSync(output,JSON.stringify(result,null,2)+"\n");
console.log(JSON.stringify({centres:result.length,sizes:result.map(r=>r.size)}));
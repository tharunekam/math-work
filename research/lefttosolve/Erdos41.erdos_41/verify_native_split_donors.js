function checkSplitDonors(){
  function all(row,k){
    const set=new Set();let count=0;
    const dfs=(i,r,v)=>{if(!r){set.add(v);count++;return}
      for(let j=i;j<row.length;j++)dfs(j,r-1,v+row[j])};
    dfs(0,k,0n);return {set,count};
  }
  const out={free_split_samples:0,free_split_identity_checks:0,riesz_gadget_samples:0,
    riesz_gadget_identity_checks:0,exact_native_riesz_words:0,signed_riesz_coefficients:0};
  for(const [s,h,B0] of [[2,7,[0,1,4,13]],[3,11,[0,1,4]],[2,5,[0,1,3,7]]]){
    const B=B0.map(BigInt);
    const m=Math.floor(h/s);
    if(all(B,m).set.size!==all(B,m).count)throw Error("invalid donor");
    const Q=BigInt(32*h*(1+Math.max(...B0)));let p=Q;
    const blocks=B.map(b=>{const r=[];
      for(let j=0;j<s-1;j++){r.push(p);p*=Q}r.push(b-r.reduce((u,v)=>u+v,0n));return r});
    const A=blocks.flat().map(x=>x+p);
    const check=all(A,h);if(check.count!==check.set.size)throw Error("free split");
    const native=all(A,s).set;
    for(const b of B)if(!native.has(BigInt(s)*p+b))throw Error("missing sum");
    out.free_split_samples++;out.free_split_identity_checks+=check.count;
  }
  for(const [s,levels] of [[1,3],[2,2],[3,1]]){
    const h=3*s-1, Q=BigInt(4*h+7); let pp=1n;
    function next(){pp*=Q;return pp}
    let tern=[0n];const row=[],targets=[],freq=[];
    for(let j=0;j<levels;j++){
      const d=next();freq.push(d);const pos=tern.map(w=>d+w);
      tern=tern.concat(pos,pos.map(x=>-x));targets.push(...pos);
      for(const w of pos){
        const e=Array.from({length:2*s-1},next), tag=next();
        const last=tag+e.reduce((a,x,i)=>a+(i<s?x:-x),0n)-w;
        const b=e.map(x=>tag+x).concat(last);row.push(...b);
        if(b.slice(0,s).reduce((a,x)=>a+x,0n)-b.slice(s).reduce((a,x)=>a+x,0n)!==w)
          throw Error("digit readout");
      }
    }
    const chk=all(row,h);
    if(chk.count!==chk.set.size)throw Error("source B_h violated");
    const cloud=all(row,s).set;
    for(const w of tern){
      if(![...cloud].some(a=>cloud.has(a-w)))throw Error("missing Riesz frequency");
      out.exact_native_riesz_words++;
    }
    // Integer coefficients for the product of 2+e(d theta)+e(-d theta).
    let wf=new Map([[0n,1n]]);
    for(const d of freq){
      const z=new Map();
      const put=(k,v)=>z.set(k,(z.get(k)||0n)+v);
      for(const [k,v] of wf){put(k,2n*v);put(k+d,v);put(k-d,v)}wf=z;
    }
    if(wf.size!==3**levels)throw Error("alias");
    for(const k of tern){if(!wf.has(k))throw Error("outside spectrum");out.signed_riesz_coefficients++}
    for(const d of freq)if(2n*wf.get(d)!==wf.get(0n))throw Error("first moment");
    for(let i=0;i<freq.length;i++)for(let j=0;j<i;j++)
      if(4n*wf.get(freq[i]+freq[j])!==wf.get(0n))throw Error("second moment");
    out.riesz_gadget_samples++;out.riesz_gadget_identity_checks+=chk.count;
  }
  return out;
}

console.log(JSON.stringify(checkSplitDonors(),null,2));

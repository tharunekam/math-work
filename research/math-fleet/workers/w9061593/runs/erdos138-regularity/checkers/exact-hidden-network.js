function replay() {
  const mod = (n,k) => ((n%k)+k)%k;
  const list = (n) => Array.from({length:n},(_,i)=>i);
  const prod = xs => xs.reduce((v,x)=>v*x,1);
  const sum = xs => xs.reduce((v,x)=>v+x,0);
  function digits(code, count, base) {
    const result=[];
    for (let j=0;j<count;j++) { result.push(code%base); code=Math.floor(code/base); }
    return result;
  }
  const cases=[];
  for(const [group,zSize,vSize,n,seed] of [[3,2,2,2,1],[4,2,2,2,3],[3,2,3,1,4],[4,3,3,1,6]]) {
    const muraw=Array.from({length:group},()=>Array.from({length:zSize},()=>Array(vSize).fill(0)));
    const alive=(x,z)=>mod(x+3*z+seed,5)!==0;
    const F=(x,z)=> mod(x*x+x*z+seed*z+Math.floor(x/2), vSize);
    for(let h=0;h<group;h++) for(let z=0;z<zSize;z++) for(let x=0;x<group;x++) {
      const upper=mod(x+h,group);
      if(alive(x,z)&&alive(upper,z)) muraw[h][z][mod(F(upper,z)-F(x,z),vSize)]++;
    }
    const offsets=list(n).map(j=>mod(seed+j,zSize));
    const band=v=>sum(list(Math.max(1,vSize-1)).map(s=>mod(s-(v-(seed%vSize)),vSize)<Math.max(1,vSize-1)?1:0));
    const sites=5*n+4;
    const allV=vSize**sites;
    const vectors=[];
    for(let k=0;k<allV;k++){
      const f=digits(k,sites,vSize);
      let gate=1;
      for(let s=0;s<2;s++){
        const at=n+s*(2+2*n),v=f[at];
        gate*=band(v)*(v===f[at+1]?1:0);
        for(let j=0;j<n;j++) if(mod(f[at+2+2*j]+f[at+3+2*j]-f[j]-v,vSize)!==0)gate=0;
      }
      if(gate)vectors.push([f,gate]);
    }
    let assignments=0,nonzero=0,checks=0;const totals=[];
    for(let h=0;h<group;h++){
      const mu=muraw[h], ht=[];
      for(let t=0;t<zSize;t++){
        let expanded=0, contract=0;
        for(let z=0;z<zSize;z++){
          const zs=[z,(z+t)%zSize];
          for(let enc=0;enc<zSize**(2*n);enc++){
            const q=digits(enc,2*n,zSize),heights=offsets.slice();
            for(let s=0;s<2;s++){heights.push(zs[s],zs[s]);for(let j=0;j<n;j++)heights.push(q[s*n+j],mod(offsets[j]+zs[s]-q[s*n+j],zSize));}
            assignments+=allV;
            for(const [labels,gate] of vectors) {let weight=gate;for(let j=0;j<sites&&weight;j++)weight*=mu[heights[j]][labels[j]];expanded+=weight;if(weight)nonzero++;}
          }
          for(let k=0;k<vSize**n;k++){
            const w=digits(k,n,vSize);
            const one=zz=>sum(list(vSize).map(v=>mu[zz][v]**2*band(v)*prod(list(n).map(j=>sum(list(zSize).map(y=>sum(list(vSize).map(l=>
              mu[y][l]*mu[mod(offsets[j]+zz-y,zSize)][mod(w[j]+v-l,vSize)]))))))));
            contract+=prod(list(n).map(j=>mu[offsets[j]][w[j]]))*one(zs[0])*one(zs[1]);
          }
        }
        if(!Number.isSafeInteger(expanded)||!Number.isSafeInteger(contract)||expanded!==contract)throw Error(JSON.stringify({group,zSize,vSize,n,h,t,expanded,contract}));
        ht.push(expanded);checks++;
      }
      totals.push(ht);
    }
    cases.push({group,zSize,vSize,n,seed,sites,assignments,nonzero,checks,totals});
  }
  return {method:"Exact integer numerator on all original origins, with a separately enumerated full hidden network and collapsed convolution formula",cases,
    tested_label_assignments:sum(cases.map(c=>c.assignments)),positive_label_assignments:sum(cases.map(c=>c.nonzero)),identities:sum(cases.map(c=>c.checks))};
}

console.log(JSON.stringify(replay(), null, 2));

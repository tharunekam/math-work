'use strict';
const fs = require('node:fs');
const path = require('node:path');
function verifyOrbitFile(row) {
  const n=11, full=(1<<n)-1;
  const bit=i=>1<<i;
  const pc=new Uint8Array(full+1);
  for(let x=1;x<=full;x++)pc[x]=pc[x>>1]+(x&1);
  const range=Array.from({length:n},(_,i)=>i);
  const mask=BigInt(row.ordinary_colex);
  const coeff=Array.from({length:n},()=>new Uint16Array(n));
  const E=[];
  let index=0n;
  for(let k=2;k<n;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++,index++){
    if(!((mask>>index)&1n))continue;
    E.push([i,j,k]);
    coeff[i][j]|=bit(k);coeff[i][k]|=bit(j);
    coeff[j][i]|=bit(k);coeff[j][k]|=bit(i);
    coeff[k][i]|=bit(j);coeff[k][j]|=bit(i);
  }
  function check(b,reason){if(!b)throw new Error('row '+row.source_index+' '+reason);}
  check(index===165n && E.length===102,'ordinary size');
  const edges=e=>Boolean(coeff[e[0]][e[1]]&bit(e[2]));
  const deg=range.map(i=>E.filter(q=>q.includes(i)).length);
  const signature=range.map(i=>JSON.stringify([deg[i],range.map(j=>[deg[j],pc[coeff[i][j]]]).sort()]));
  const possible=range.map(i=>range.filter(j=>signature[i]===signature[j]));
  const order=range.slice().sort((i,j)=>possible[i].length-possible[j].length||i-j);
  const perm=new Array(n),autos=[];
  function enumeratePerm(k,used){
    if(k===n){check(E.every(q=>edges(q.map(i=>perm[i]))),'permutation changes ordinary triple');
      autos.push(perm.slice());return;}
    const i=order[k];
    for(const j of possible[i])if(!(used&bit(j))){
      let valid=true;
      for(let l=0;l<k&&valid;l++){
        const a=order[l];
        if(pc[coeff[i][a]]!==pc[coeff[j][perm[a]]])valid=false;
        for(let h=0;h<l&&valid;h++){
          const b=order[h];
          if(edges([i,a,b])!==edges([j,perm[a],perm[b]]))valid=false;
        }
      }
      if(valid){perm[i]=j;enumeratePerm(k+1,used|bit(j));}
    }
  }
  enumeratePerm(0,0);check(autos.length===row.ordinary_stabilizer,'ordinary stabilizer');
  const local=range.map(i=>{
    const choices=[],val=new Uint8Array(full+1);
    for(let s=0;s<=full;s++){
      if(s&bit(i))continue;
      if(range.some(j=>(s&bit(j))&&(coeff[i][j]&s)))continue;
      choices.push(s);val[s]=pc[s];
    }
    // Subset maximum transform, independent of the generator's graph recurrence.
    for(const j of range)for(let m=0;m<=full;m++)if(m&bit(j))val[m]=Math.max(val[m],val[m^bit(j)]);
    choices.sort((x,y)=>pc[y]-pc[x]||y-x);
    return {choices,alpha:val,legal:new Set(choices)};
  });
  const seen=new Set();
  let labelled=0;
  function compareVec(a,b){
    for(let j=0;j<a.length;j++)if(a[j]!==b[j])return a[j]-b[j];
    return 0;
  }
  for(const o of row.orbits){
    const v=o.outgoing;
    check(v.length===n&&v.reduce((a,x)=>a+pc[x],0)===40,'arc count');
    check(range.every(i=>local[i].legal.has(v[i])&&range.every(j=>
      !(v[i]&bit(j))||!(v[j]&bit(i)))),'orientation legality');
    const orbit=new Set();let fixes=0;
    for(const p of autos){
      const image=new Array(n);
      for(const i of range)image[p[i]]=range.reduce((m,j)=>m|((v[i]&bit(j))?bit(p[j]):0),0);
      const cmp=compareVec(image,v);check(cmp>=0,'noncanonical representative');
      if(!cmp)fixes++;
      orbit.add(image.join(','));
    }
    check(fixes===o.stabilizer&&orbit.size===o.fixed_skeleton_orbit&&fixes*orbit.size===autos.length,'oriented orbit');
    for(const v of orbit){check(!seen.has(v),'duplicate orbit');seen.add(v);}
    labelled+=39916800/fixes;
  }
  const expected=seen.size;
  // Fixed increasing source order; every possible subset is considered, not
  // just maximal rows. Only the independent upper maxima for future rows prune.
  const domains=range.map(i=>full^bit(i)), selected=new Array(n);let nodes=0, complete=0;
  function fixed(i,arcs){
    nodes++;
    if(i===n){
      if(arcs===40){check(seen.delete(selected.join(',')),'missing or duplicate solution');complete++;}
      return;
    }
    let others=0;for(let j=i+1;j<n;j++)others+=local[j].alpha[domains[j]];
    if(arcs+local[i].alpha[domains[i]]+others<40)return;
    for(const s of local[i].choices){
      if(arcs+pc[s]+others<40)break;
      if(s&~domains[i])continue;
      let changes=0;
      for(let j=i+1;j<n;j++)if((s&bit(j))&&(domains[j]&bit(i))){
        changes|=bit(j);domains[j]^=bit(i);}
      selected[i]=s;fixed(i+1,arcs+pc[s]);
      for(let j=i+1;j<n;j++)if(changes&bit(j))domains[j]|=bit(i);
    }
  }
  fixed(0,0);
  check(!seen.size&&complete===expected&&complete===row.fixed_skeleton_solutions,'complete orientation coverage');
  return {id:row.source_index,orbits:row.orbits.length,raw:expected,labelled,nodes};
}
const f=process.argv[2],summaries=[];
for(let i=0;i<40;i++)summaries.push(verifyOrbitFile(JSON.parse(fs.readFileSync(path.join(f,'ordinary-'+String(i).padStart(2,'0')+'.json'),'utf8'))));
const total=summaries.reduce((acc,r)=>{for(const k of ['orbits','raw','labelled','nodes'])acc[k]+=r[k];return acc;},{orbits:0,raw:0,labelled:0,nodes:0});
console.log(JSON.stringify({total,families:summaries},null,2));

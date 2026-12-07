import {readFileSync} from "node:fs";
const read = name => JSON.parse(readFileSync(new URL(name,import.meta.url)));
const proof=read("./affine-dependence-certificate.json"), six=read("./bare-sextic-certificates.json");
const rows=["010000","000010","211222","001000","100000","011111","000000","000100","000001"].map(r=>[...r].map(Number));
const sums=new Map(six.horizontal_fibres);
const mod=x=>(x%3+3)%3, encode=d=>d.reduce((s,v)=>3*s+v,0), components=n=>Array.from({length:7},(_,i)=>Math.floor(n/3**i)%3);
const check=(x,m)=>{if(!x)throw Error(m)};
for(const a of proof.affine_dependencies){
 check(a.length===9 && mod(a.reduce((s,n)=>s+n,0))===0,"affine weight");
 for(let i=0;i<6;i++)check(mod(a.reduce((v,z,j)=>v+z*rows[j][i],0))===0,"affine point relation");
}
const used=new Set(), vectors=[];
for(const row of proof.contrasts){
 const a=proof.affine_dependencies[row.dependency],[j,k]=row.columns,exp=[];
 check(a[j]===a[k],"unknown diagonal elimination");
 for(let u=0;u<9;u++)for(let v=u+1;v<9;v++){
  const c=mod((u===j?a[v]:v===j?a[u]:0)-(u===k?a[v]:v===k?a[u]:0));if(c===0)continue;
  const diff=rows[u].map((x,l)=>mod(x-rows[v][l])), id=3*Math.min(encode(diff),encode(diff.map(x=>mod(-x))));
  check(sums.has(id),"missing observed fibre");used.add(id);exp.push([id,c]);
 }
 check(JSON.stringify(exp)===JSON.stringify(row.weighted_fibres),"marked fibres");
 const w=Array.from({length:7},(_,i)=>mod(exp.reduce((s,[id,c])=>s+c*components(sums.get(id))[i],0)));
 check(JSON.stringify(w)===JSON.stringify(row.output_vector),"signed output contrast");vectors.push(w);
}
for(let l=1;l<2187;l++){
 const L=components(l);
 check(vectors.some(v=>mod(v.reduce((s,w,i)=>s+w*L[i],0))!==0),"nonzero linear projection");
}
check(used.size===25 && proof.projective_signed_labels===75 && vectors.length===7,"scope");
console.log(JSON.stringify({affine_dependencies:2,column_contrasts:7,distinct_fibres:used.size,original_signed_directions:3*used.size,nonzero_linear_functionals_separated:2186}));

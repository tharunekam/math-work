export function physicalRootRefinement(catalogue) {
 const n=2187,additions=new Uint16Array(n*n),neg=new Uint16Array(n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)additions[i*n+j]=(i+j)%3+3*additions[Math.floor(i/3)*n+Math.floor(j/3)];
 const add=(i,j)=>additions[n*i+j];for(let x=0;x<n;x++)neg[x]=add(x,x);
 const sub=(i,j)=>add(i,neg[j]),D=new Int16Array(n).fill(-1);D[1]=D[2]=0;
 for(const trip of catalogue.specification){const A=trip.map((i,j)=>3*catalogue.rows[i].reduce((s,b)=>3*s+b,0)+(catalogue.phases[i]+Number(j===2))%3);
  const t=add(A[0],add(A[1],A[2]));for(const x of A)for(const y of A)if(x!==y)D[sub(y,x)]=t;
 }
 const incident=Array.from({length:n},()=>[]);let triples=0;
 for(let x=0;x<n;x++)for(let d=1;d<n;d++){if(D[d]<0)continue;const y=add(x,d),z=sub(D[d],add(x,y));if(x<y&&y<z){
  incident[x].push(y*n+z);incident[y].push(x*n+z);incident[z].push(x*n+y);triples++;}}
 if(triples!==79461 || incident.some(row=>row.length!==109))throw Error('Incorrect partial Steiner incidence graph.');
 let colour=Array.from({length:n},(_,i)=>Number(i===0)),histogram=[2];
 for(let k=0;k<18;k++){const signatures=incident.map((rows,x)=>{
  const profiles=rows.map(pair=>{const a=colour[Math.floor(pair/n)],b=colour[pair%n];return Math.min(a,b)*n+Math.max(a,b);});
  profiles.sort((a,b)=>a-b);return colour[x]+'|'+profiles.join(',');});
  const distinct=[...new Set(signatures)].sort(),rank=new Map(distinct.map((s,i)=>[s,i]));colour=signatures.map(s=>rank.get(s));
  histogram.push(distinct.length);if(distinct.length===n||distinct.length===histogram.at(-2))break;
 }
 return {vertices:n,triples,degree:109,incidence_root_refinement_counts:histogram,
         all_points_individually_fixed:new Set(colour).size===n};
}

export function leviRootRefinement(catalogue) {
 const n=2187,powers=[1,3,9,27,81,243,729],
       coordinates=Array.from({length:n},(_,x)=>powers.map(p=>Math.floor(x/p)%3));
 const addition=(x,y)=>coordinates[x].reduce((v,a,i)=>v+powers[i]*((a+coordinates[y][i])%3),0);
 const triples=[],append=(x,y,z)=>triples.push([x,y,z].sort((a,b)=>a-b));
 for(let h=0;h<729;h++)append(3*h,3*h+1,3*h+2);
 for(const specification of catalogue.specification){
  const initial=specification.map((id,k)=>3*catalogue.rows[id].reduce((s,d)=>3*s+d,0)+(catalogue.phases[id]+Number(k===2))%3);
  for(let v=0;v<n;v++)append(...initial.map(x=>addition(x,v)));
 }
 const through=Array.from({length:n},()=>[]),pairs=new Set();
 for(let b=0;b<triples.length;b++){
  const T=triples[b];if(T[0]===T[1]||T[1]===T[2])throw Error('Repeated vertex');
  for(const x of T)through[x].push(b);
  for(let i=1;i<3;i++)for(let j=0;j<i;j++){const key=n*T[j]+T[i];if(pairs.has(key))throw Error('Repeated unordered incidence pair');pairs.add(key);}
 }
 const ranks=signatures=>{const cmp=[...new Set(signatures)].sort(),r=new Map(cmp.map((s,i)=>[s,i]));return signatures.map(s=>r.get(s));};
 let label=Array.from({length:n},(_,x)=>Number(x===0)),pointClasses=[2],blockClasses=[];
 for(let round=0;round<18;round++){
  const b=ranks(triples.map(T=>T.map(x=>label[x]).sort((a,b)=>a-b).join(',')));
  blockClasses.push(new Set(b).size);
  label=ranks(through.map((list,x)=>label[x]+'|'+list.map(h=>b[h]).sort((a,b)=>a-b).join(',')));
  const sz=new Set(label).size;pointClasses.push(sz);if(sz===n||sz===pointClasses.at(-2))break;
 }
 return {translated_primitive_triples:36*n,vertical_triples:729,
         distinct_unordered_pairs:pairs.size,block_classes:blockClasses,
         point_classes:pointClasses,all_points_singletons:new Set(label).size===n};
}

export function computeStabilizer(catalogue) {
  const N=2187,n=729,powers=[1,3,9,27,81,243];
  const addTable=new Uint16Array(n*n),digits=Array.from({length:n},(_,x)=>powers.map(v=>Math.floor(x/v)%3));
  for(let x=0;x<n;x++)for(let y=0;y<n;y++)addTable[n*x+y]=(x+y)%3+3*addTable[n*Math.floor(x/3)+Math.floor(y/3)];
  const addH=(a,b)=>addTable[n*a+b],negH=Array.from({length:n},(_,a)=>addH(a,a)),subH=(a,b)=>addH(a,negH[b]);
  const add=(a,b)=>3*addH(Math.floor(a/3),Math.floor(b/3))+(a+b)%3;
  const neg=v=>add(v,v),sub=(a,b)=>add(a,neg(b));
  const cap=catalogue.rows.map(vec=>vec.reduce((acc,x)=>3*acc+x,0));
  const base=[0,...powers],extras=cap.filter(x=>!base.includes(x));
  if(extras.length!==2||base.some(x=>!cap.includes(x)))throw Error('This marked cap must contain the affine coordinate basis.');
  const D=new Int16Array(N).fill(-1);D[1]=D[2]=0;
  for(const tri of catalogue.specification){
    const X=tri.map((j,i)=>3*cap[j]+(catalogue.phases[j]+Number(i===2))%3);
    const total=add(X[0],add(X[1],X[2]));
    for(const a of X)for(const b of X)if(a!==b){const d=sub(a,b);if(D[d]>=0&&D[d]!==total)throw Error('bad original orbit');D[d]=total;}
  }
  const signs=Array.from({length:n},(_,h)=>Array.from({length:3},(_,z)=>Math.floor(D[3*h+z]/3)));
  const edge=Array.from({length:n-1},(_,i)=>i+1).filter(h=>signs[h].every(t=>t>=0));
  if(edge.length!==72||edge.some(h=>new Set(signs[h]).size!==3))throw Error('Projected differences must distinguish all vertical phases.');
  const matrices=new Map();let affine=0;
  const linear=(columns,x)=>digits[x].reduce((s,c,i)=>c?addH(s,c===1?columns[i]:negH[columns[i]]):s,0);
  function assign(P,used){
    if(P.length<7){for(let j=0;j<9;j++)if(!(used>>j&1))assign([...P,cap[j]],used|1<<j);return;}
    const b=P[0],V=P.slice(1).map(y=>subH(y,b));
    const last=extras.map(x=>addH(b,linear(V,x)));
    if(last[0]===last[1]||last.some(y=>!cap.includes(y)||P.includes(y)))return;
    affine++;
    for(const columns of [V,V.map(x=>negH[x])])matrices.set(columns.join(','),columns);
  }
  assign([],0);
  const compatible=[],lifted=[];
  for(const columns of matrices.values()){
    const A=Uint16Array.from({length:n},(_,x)=>linear(columns,x));
    if(new Set(A).size!==n)throw Error('Singular candidate');
    const rho=new Map();
    for(const h of edge){const H=A[h],image=signs[h].map(x=>signs[H].indexOf(A[x]));if(image.includes(-1)||new Set(image).size!==3)break;rho.set(h,image);}
    if(rho.size!==72)continue;
    compatible.push(columns);
    const slope=(rho.get(1)[1]-rho.get(1)[0]+3)%3,beta=powers.map(h=>rho.get(h)[0]);
    const B=Uint8Array.from({length:n},(_,x)=>digits[x].reduce((s,v,i)=>s+v*beta[i],0)%3);
    if(!slope||edge.some(h=>rho.get(h).some((v,z)=>v!==(B[h]+slope*z)%3)))continue;
    const image=x=>3*A[Math.floor(x/3)]+(B[Math.floor(x/3)]+slope*(x%3))%3;
    if(Array.from(D).some((t,d)=>t>=0&&D[image(d)]!==image(t)))continue;
    let tripleCheck=0;
    for(let d=1;d<N;d++)if(D[d]>=0)for(let v=0;v<N;v++){
      const a=v,b=add(v,d),z=sub(D[d],add(a,b)),u=image(a),w=image(b),q=image(z);
      if(D[sub(w,u)]!==add(u,add(w,q)))throw Error('Original triple not preserved.');
      tripleCheck++;
    }
    lifted.push({columns,vertical_slope:slope,vertical_form:beta,all_oriented_pair_checks:tripleCheck,
       fixes_signed_1297_33:Math.min(image(1297),neg(image(1297)))===1297&&image(33)===33});
  }
  return {horizontal_degree:n,physical_points:N,native_horizontal_directions:edge.length,
          distinct_projected_third_labels_per_direction:[...new Set(edge.map(h=>new Set(signs[h]).size))],
          affine_marked_cap_self_maps:affine,distinct_normalized_horizontal_candidates:matrices.size,
          horizontally_compatible:compatible,normalized_incidence_automorphisms:lifted,
          total_incidence_automorphisms:N*lifted.length,
          normalized_D33_stabilizer:lifted.filter(x=>x.fixes_signed_1297_33).length};
}

export function intrinsicRootRefinement(catalogue) {
 const n=729,N=2187;
 const vec=Array.from({length:n},(_,x)=>[1,3,9,27,81,243].map(v=>Math.floor(x/v)%3));
 const pos=Array.from({length:n},(_,x)=>vec[x].reduce((s,a,i)=>s+(3-a)%3*3**i,0));
 const plus=new Uint16Array(n*n);for(let a=0;a<n;a++)for(let b=0;b<n;b++)plus[a*n+b]=(a+b)%3+3*plus[Math.floor(a/3)*n+Math.floor(b/3)];
 const sum=(a,b)=>plus[a*n+b],diff=(a,b)=>sum(a,pos[b]),add=(a,b)=>3*sum(Math.floor(a/3),Math.floor(b/3))+(a+b)%3;
 const dTable=new Int16Array(N).fill(-1);dTable[1]=dTable[2]=0;
 const cap=catalogue.rows.map(r=>r.reduce((s,a)=>3*s+a,0));
 for(const [a,b,c] of catalogue.specification){const X=[3*cap[a]+catalogue.phases[a],3*cap[b]+catalogue.phases[b],3*cap[c]+(catalogue.phases[c]+1)%3],t=add(add(X[0],X[1]),X[2]);
 for(const x of X)for(const y of X)if(x!==y)dTable[add(y,add(x,x))]=t;}
 const edges=[],rooted=Array.from({length:n},()=>[]),arrivals=Array.from({length:n},()=>[]);
 for(let h=1;h<n;h++){const third=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++){
   const x=i,y=3*h+j,d=add(y,add(x,x)),t=dTable[d];if(t<0)continue;
   const z=add(t,add(add(x,y),add(x,y)));third.push(Math.floor(z/3));
 }if(third.length){if(third.length!==9)throw Error('Non-complete inter-fibre graph');edges.push(h);
  third.sort((a,b)=>a-b);rooted[h]=third;for(const v of third)arrivals[v].push(h);}}
 const B=new Set([0,...edges]);if(B.size!==73)throw Error('Horizontal graph');
 const adjacency=Array.from({length:n},(_,x)=>edges.map(h=>sum(x,h)));
 const canon=keys=>{const vals=[...new Set(keys)].sort(),map=new Map(vals.map((v,i)=>[v,i]));return keys.map(k=>map.get(k));};
 let colour=Array.from({length:n},(_,x)=>Number(x===0)),sizes=[2],basis=[];
 const hist=(xs,col)=>xs.map(x=>col[x]).sort((a,b)=>a-b).join(',');
 for(let i=0;i<12;i++){
   const next=canon(colour.map((v,x)=>[v,hist(adjacency[x],colour),hist(rooted[x],colour),hist(arrivals[x],colour)].join('|')));
   const m=new Set(next).size;sizes.push(m);colour=next;
   basis.push([1,3,9,27,81,243].map(x=>colour.reduce((s,v)=>s+Number(v===colour[x]),0)));
   if(m===n||m===sizes.at(-2))break;
 }
 const multiplicities=[...new Set(rooted.filter(xs=>xs.length).map(xs=>[...new Set(xs)].map(x=>xs.filter(y=>y===x).length).join(',')))];
 return {quotient_points:n,closed_horizontal_neighbourhood:B.size,root_cross_pair_multiplicities:multiplicities,
         invariant_colour_counts:sizes,final_singletons:colour.filter((v,i)=>colour.indexOf(v)===i&&colour.lastIndexOf(v)===i).length,
         basis_class_sizes_by_round:basis};
}

export function rigidSignedHorizontal(catalogue) {
 const n=729,p=2187,addition=new Uint16Array(n*n);
 for(let a=0;a<n;a++)for(let b=0;b<n;b++)addition[n*a+b]=(a+b)%3+3*addition[n*Math.floor(a/3)+Math.floor(b/3)];
 const sum=(a,b)=>addition[n*a+b],neg=Array.from({length:n},(_,a)=>sum(a,a));
 const add=(a,b)=>3*sum(Math.floor(a/3),Math.floor(b/3))+(a+b)%3,minus=x=>add(x,x);
 const encode=digits=>digits.reduce((total,v)=>3*total+v,0);
 const D=new Int16Array(p).fill(-1);
 for(const trip of catalogue.specification){
   const points=trip.map((r,i)=>3*encode(catalogue.rows[r])+(catalogue.phases[r]+Number(i===2))%3);
   const t=add(add(points[0],points[1]),points[2]);
   for(const x of points)for(const y of points)if(x!==y)D[add(x,minus(y))]=t;
 }
 const outgoing=Array.from({length:n},()=>[]),incoming=Array.from({length:n},()=>[]);
 for(let h=1;h<n;h++)for(let z=0;z<3;z++)if(D[3*h+z]>=0){const t=Math.floor(D[3*h+z]/3);outgoing[h].push(t);incoming[t].push(h);}
 const encodeColors=signatures=>{const distinct=[...new Set(signatures)].sort(),id=new Map(distinct.map((s,i)=>[s,i]));return signatures.map(s=>id.get(s));};
 let colour=encodeColors(outgoing.map((v,x)=>[Number(x===0),v.length,incoming[x].length].join('/')));
 const sizes=[new Set(colour).size],units=[1,3,9,27,81,243];const history=[];
 for(let round=0;round<6;round++){
  const sig=[];
  for(let x=0;x<n;x++){
   const counts=new Map();
   for(let a=0;a<n;a++){const b=sum(x,neg[a]),key=1024*colour[a]+colour[b];counts.set(key,(counts.get(key)||0)+1);}
   const addShape=[...counts].sort((a,b)=>a[0]-b[0]).map(entry=>entry.join('.')).join(',');
   const outgoingShape=outgoing[x].map(y=>colour[y]).sort((a,b)=>a-b).join(',');
   const incomingShape=incoming[x].map(y=>colour[y]).sort((a,b)=>a-b).join(',');
   sig.push([colour[x],colour[neg[x]],outgoingShape,incomingShape,addShape].join('|'));
  }
  const next=encodeColors(sig);const size=new Set(next).size;sizes.push(size);colour=next;
  const classes=units.map(u=>colour.reduce((m,a)=>m+Number(a===colour[u]),0));history.push(classes);
  if(classes.every(z=>z===1)||size===sizes[sizes.length-2])break;
 }
 if(!history.at(-1).every(n=>n===1))throw Error('The standard horizontal basis has not been individualized.');
 return {colour_counts:sizes,horizontal_basis:units,basis_class_sizes_by_round:history,
         conclusion:'Every linear symmetry preserving the horizontal third-point multisets fixes all six coordinate vectors.'};
}

import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const data=JSON.parse(readFileSync(process.argv[2],'utf8')),c=data.catalogue;
assert.deepEqual(physicalRootRefinement(c),data.signed_difference_check);
assert.deepEqual(leviRootRefinement(c),data.direct_levi_check);
assert.deepEqual(computeStabilizer(c),data.horizontal_affine_check);
assert.deepEqual(intrinsicRootRefinement(c),data.intrinsic_quotient_check);
assert.deepEqual(rigidSignedHorizontal(c),data.additive_colour_check);
assert.equal(data.signed_difference_check.all_points_individually_fixed,true);
assert.equal(data.direct_levi_check.all_points_singletons,true);
console.log(JSON.stringify({verified:true,specimen:323,group_order:2187,root_stabilizer:1,colour_counts:data.direct_levi_check.point_classes}));

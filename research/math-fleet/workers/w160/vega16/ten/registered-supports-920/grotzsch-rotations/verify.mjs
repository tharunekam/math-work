import fs from 'node:fs';

function verifyRotationalGrtzsch(cert){
 const {tree,edges}=cert;
 const canonical=[];for(let i=0;i<5;i++)canonical.push([i,(i+1)%5],[i+5,(i+1)%5],[i+5,(i+4)%5],[i+5,10]);
 if(JSON.stringify(edges)!==JSON.stringify(canonical))throw Error("The labels must be the cycle, its shadows and its apex.");
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 const normalize=([x,y,d])=>{const g=gcd(gcd(x,y),d);return[x/g,y/g,d/g]};
 const midpoint=(p,q)=>normalize([p[0]*q[2]+q[0]*p[2],p[1]*q[2]+q[1]*p[2],2n*p[2]*q[2]]);
 const leaves=[],vertices=new Set();let halfChecks=0,crossChecks=0;
 function descend(triangle,node,depth){
  if(Array.isArray(node)){
   if(node.length!==4)throw Error("A subdivision has four children.");
   const [a,b,c]=triangle,ab=midpoint(a,b),bc=midpoint(b,c),ca=midpoint(c,a);
   const sub=[[a,ab,ca],[ab,b,bc],[ca,bc,c],[ab,bc,ca]];
   for(let j=0;j<4;j++)descend(sub[j],node[j],depth+1);return;
  }
  if(node.halves.length!==3)throw Error("Three endpoint halves are required.");
  const h=node.halves.map(r=>r.map(BigInt)),mass=[];
  for(let j=0;j<3;j++){
   const [a,b,d]=triangle[j]; vertices.add(triangle[j].join(','));
   const w=Array(5).fill(a).concat(Array(5).fill(b),[5n*(d-a-b)]);
   mass.push(5n*d);
   if(w.some(x=>x<0n)||h[j].length!==11||h[j].some((v,i)=>v<0n||v>2n*w[i])||h[j].reduce((s,v)=>s+v,0n)!==mass[j])throw Error("Infeasible half.");
   halfChecks++;
  }
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
   const raw=edges.reduce((sum,[u,v])=>sum+h[i][u]*h[j][v]+h[i][v]*h[j][u],0n);
   if(25n*raw>4n*mass[i]*mass[j])throw Error("Failed polarized inequality.");
   crossChecks++;
  }
  leaves.push(depth);
 }
 descend([[0n,0n,1n],[1n,0n,1n],[0n,1n,1n]],tree,0);
 if(halfChecks!==3*leaves.length||crossChecks!==9*leaves.length)throw Error("Incomplete affine checks.");
 const byDepth={};for(const d of leaves)byDepth[d]=(byDepth[d]??0)+1;
 return {triangles:leaves.length,endpoint_positions:vertices.size,endpoint_half_checks:halfChecks,polarized_energy_checks:crossChecks,by_depth:byDepth};
}

const cert=JSON.parse(fs.readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifyRotationalGrtzsch(cert),null,2));

function auditCoreImages(two,extra){
 const orbit=new Set();for(const sign of [1,-1])for(let k=0;k<5;k++){const image=[0,1,7,9].map(x=>(x<5?0:5)+((sign*(x%5)+k+10)%5));orbit.add(image.sort((a,b)=>a-b).join(','))}
 const G=two.patterns[1].edges;let masks=0,images=0;
 for(let m=0;m<65536;m++){
  const seeds=two.minimal_support_embeddings.filter(r=>(m&r.mask)===r.mask);
  if(seeds.some(r=>r.images[0])||!seeds.some(r=>r.images[1]))continue;
  masks++;let found=false;
  for(const {mask,map} of extra.g_only_maxima)if((m&mask)===m){
   const used=[...new Set(map.slice(0,8).filter((_,i)=>(m>>i)&1))].sort((a,b)=>a-b);
   if(!orbit.has(used.join(',')))throw Error('core images are outside the path orbit');
   if(G.filter(([u,v])=>used.includes(u)&&used.includes(v)).length!==3)throw Error('induced path edge count');
   images++;found=true;
  }if(!found)throw Error('Missing Grötzsch homomorphism');
 }
 return {masks,homomorphism_restrictions:images,old_vertices_in_each_core_image:2,shadows_in_each_core_image:2,apex_in_each_core_image:false};
}

const sibling=name=>JSON.parse(fs.readFileSync(new URL('../all-induced-homomorphisms/'+name,import.meta.url),'utf8'));
console.log(JSON.stringify(auditCoreImages(sibling('two-patterns.json'),sibling('three-targets.json')),null,2));

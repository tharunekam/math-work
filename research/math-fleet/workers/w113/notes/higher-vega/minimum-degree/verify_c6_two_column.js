'use strict';
const { createHash } = require('node:crypto');

function verify() {
  const sites=Array.from({length:12},(_,i)=>i), edges=[];
  const adjacent=(i,j)=>[2,3,9,10].includes((j-i+12)%12);
  for(const i of sites) for(const j of sites) if(i<j&&adjacent(i,j)) edges.push([i,j]);
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  const frac=(a,b)=>{if(!b)throw Error('denominator');const k=gcd(a,b)*Math.sign(b);return [a/k,b/k]};
  const cmp=(a,b)=>a[0]*b[1]-b[0]*a[1];
  const str=x=>x[1]===1?String(x[0]):x.join('/');
  const min=(a,b)=>cmp(a,b)<0?a:b,max=(a,b)=>cmp(a,b)>0?a:b;
  const lo0=[1,2],cut=[2,3],hi0=[1,1];
  const requested=[lo0,[3,5],cut,[3,4],hi0], mesh=new Map();
  for(let b=1;b<=12;b++)for(let a=0;a<=b;a++)if(2*a>=b){const r=frac(a,b);mesh.set(str(r),r)}
  const walls=[...mesh.values()].sort(cmp),samples=[...walls];
  for(let i=1;i<walls.length;i++){let [a,b]=walls[i-1],[c,d]=walls[i];samples.push(frac(a*d+c*b,2*b*d))}
  for(const w of requested)if(!samples.some(s=>!cmp(w,s)))samples.push(w);
  const paths=new Map(samples.map(x=>[str(x),new Set()]));
  const events=new Set(), source=[],attaining=[false,false];
  const product=([a,b],[x,y])=>[a*x,a*y+b*x,b*y];
  const plus=(a,b)=>a.map((x,i)=>x+b[i]);
  const cap=i=>i%2?[1,-1]:[0,1];
  let pieces=0,ids=0;
  const inequalities=(p,[n,d])=>p[0]*d*d+p[1]*n*d+p[2]*n*n;
  for(let mask=0;mask<4096;mask++){
    const full=sites.filter(i=>(mask>>i)&1), b=full.filter(i=>i%2).length, rem=[3-b,2*b-full.length];
    let pre=[0,0,0];for(const [i,j] of edges)if(((mask>>i)&(mask>>j)&1)!==0)pre=plus(pre,product(cap(i),cap(j)));
    for(const i of sites){if((mask>>i)&1)continue;
      let lo=lo0,hi=hi0,ok=true;
      for(const [a,b] of [rem,plus(cap(i),rem.map(x=>-x))]){
        if(!b){if(a<0)ok=false}else if(b>0)lo=max(lo,frac(-a,b));else hi=min(hi,frac(-a,b));
      }
      if(!ok||cmp(lo,hi)>0)continue;
      let nb=[0,0];for(const j of full)if(adjacent(i,j))nb=plus(nb,cap(j));
      const p=plus(pre,product(rem,nb));source.push([mask,i,str(lo),str(hi),p]);
      for(const [index,[l,h,f]] of [[lo0,cut,[0,1,0]],[cut,hi0,[0,3,-3]]].entries()){
        const L=max(lo,l),H=min(hi,h);if(cmp(L,H)>0)continue;pieces++;
        const v=p.map((x,j)=>x-f[j]),tests=[L,H];
        if(v[2]>0){const pt=frac(-v[1],2*v[2]);if(cmp(pt,L)>0&&cmp(pt,H)<0)tests.push(pt)}
        let identical=v.every(x=>x===0);
        if(identical){ids++;if(mask===[454,818][index]&&i===0&&cmp(lo,lo0)===0&&cmp(hi,hi0)===0)attaining[index]=true;}
        for(const t of tests){let e=inequalities(v,t);if(!Number.isSafeInteger(e)||e<0)throw Error('quadratic '+JSON.stringify([mask,i,v,t]));if(!e)events.add(str(t))}
        for(const t of samples){if(cmp(L,t)>0||cmp(t,H)>0||inequalities(v,t))continue;
          const [n,d]=t, s=sites.map(j=>((mask>>j)&1)?(j%2?d-n:n):0);s[i]=rem[0]*d+rem[1]*n;
          if(s.reduce((a,b)=>a+b)!==3*d||s.some((q,j)=>q<0||q>(j%2?d-n:n))||edges.reduce((a,[j,k])=>a+s[j]*s[k],0)!==inequalities(f,t))throw Error('point');
          paths.get(str(t)).add(s.join(','));
        }
      }
    }
  }
  if(!attaining.every(Boolean)||[...events].sort().join(',')!==['1/2','2/3','1'].sort().join(','))throw Error('events/witness');
  let faces={};
  for(const t of samples){
    const [n,d]=t,ext=[...paths.get(str(t))].sort().map(s=>s.split(',').map(Number)), caps=sites.map(i=>i%2?d-n:n);
    const family=new Map(ext.map((_,j)=>[String(j),[j]]));
    for(let free=1;free<4096;free++){
      const F=sites.filter(i=>(free>>i)&1),R=sites.filter(i=>!(free>>i&1));
      if(F.some(i=>!caps[i])||edges.some(([i,j])=>((free>>i)&(free>>j)&1)))continue;
      const fixed=new Map();
      for(const [j,P] of ext.entries()){
        if(!R.every(i=>P[i]===0||P[i]===caps[i]))continue;
        const k=R.map(i=>P[i]).join(',');if(!fixed.has(k))fixed.set(k,[]);fixed.get(k).push(j);
      }
      for(const inc of fixed.values()){
        const p=ext[inc[0]],res=3*d-R.reduce((v,i)=>v+p[i],0);
        if(res<=0||res>=F.reduce((v,i)=>v+caps[i],0))continue;
        const gradient=new Set(F.map(i=>R.reduce((v,j)=>v+(adjacent(i,j)?p[j]:0),0)));
        if(gradient.size===1)family.set(inc.join(','),inc);
      }
    }
    const all=[...family.values()], maximal=all.filter(x=>!all.some(y=>y.length>x.length&&x.every(v=>y.includes(v))));
    const sizes=a=>a.reduce((q,x)=>(q[x.length]=(q[x.length]??0)+1,q),{});
    const dims={};for(const f of maximal){const varying=sites.filter(i=>f.some(j=>ext[j][i]!==ext[f[0]][i])).length;
      let k=String(f.length)+':'+String(Math.max(0,varying-1));dims[k]=(dims[k]??0)+1}
    const components=[];let un=new Set(ext.map((_,i)=>i));
    while(un.size){let s=new Set([[...un][0]]),o=-1;while(o!==s.size){o=s.size;for(const f of maximal)if(f.some(x=>s.has(x)))for(const e of f)s.add(e)}
      for(const e of s)un.delete(e);components.push(s.size)}
    let shapes=[];un=new Set(ext.map(e=>e.join(',')));
    while(un.size){let raw=[...un].sort()[0],e=raw.split(',').map(Number),o=new Set;
      for(let k=0;k<12;k+=(2*n===d?1:2))for(const a of [1,-1])o.add(sites.map(i=>e[(24+k+a*i)%12]).join(','));
      for(const h of o){if(!un.delete(h))throw Error('orbit')}shapes.push([o.size,e])}
    const link_degrees=ext.map((_,j)=>maximal.filter(f=>f.length===2&&f.includes(j)).length).reduce((o,k)=>(o[k]=(o[k]??0)+1,o),{}); faces[str(t)]={endpoint_graph_degrees:link_degrees,endpoints:ext.length,maximal_faces_vertices_dimension:dims,all_faces_by_vertices:sizes(all),component_sizes:components.sort((a,b)=>a-b),dihedral_orbits:shapes};
  }
  const wall_counts={};for(const z of samples){let f=faces[str(z)], ref=(cmp(z,lo0)===0?'1/2':cmp(z,cut)<0?'3/5':cmp(z,cut)===0?'2/3':cmp(z,hi0)<0?'3/4':'1'); let r=faces[ref];if(JSON.stringify([f.maximal_faces_vertices_dimension,f.endpoint_graph_degrees,f.component_sizes])!==JSON.stringify([r.maximal_faces_vertices_dimension,r.endpoint_graph_degrees,r.component_sizes]))throw Error('extra wall '+str(z));wall_counts[str(z)]=ref}faces=Object.fromEntries(requested.map(w=>[str(w),faces[str(w)]]));
  const original = sites.flatMap(j=>j%2?[j]:[j,j]);
  const neighbors=original.map(x=>original.reduce((m,y,j)=>m|(adjacent(x,y)?1<<j:0),0));
  const n=1<<original.length,pop=new Uint8Array(n),edgeCount=new Uint8Array(n),edgeHistogram={},physicalOccupancies=new Set();
  for(let mask=1;mask<n;mask++){
    const prev=mask&(mask-1), vertex=31-Math.clz32(mask^prev);
    pop[mask]=1+pop[prev]; edgeCount[mask]=edgeCount[prev]+pop[prev&neighbors[vertex]];
    if(pop[mask]!==9)continue;
    const e=edgeCount[mask]; edgeHistogram[e]=(edgeHistogram[e]??0)+1;
    if(e===6){const a=sites.map(()=>0);for(let j=0;j<18;j++)if(mask>>j&1)a[original[j]]++;physicalOccupancies.add(a.join(','))}
  }
  const original18={physical_vertex_count:18,degree:6,half_size:9,ordinary_halves:Object.values(edgeHistogram).reduce((a,b)=>a+b),minimum_edges:Math.min(...Object.keys(edgeHistogram).map(Number)),minimizing_vertex_subsets:edgeHistogram[6],distinct_occupancy_patterns:physicalOccupancies.size,edge_count_histogram:edgeHistogram};
  if(original18.minimum_edges!==6||original18.ordinary_halves!==48620)throw Error('ordinary graph');
  return {summary:{original18,box_and_slope_denominator_bound:12,rational_faces_checked:wall_counts,graph:'Cayley(Z/12,{2,3,9,10})',policies:24576,feasible:source.length,tagged:pieces,identically_sharp_tags:ids,breakpoints:['1/2','2/3','1'],raw_minimum:['z','3z(1-z)'],attaining_masks_with_pivot_0:[454,818],real_optimal_faces:faces},rows:source};
}

const result = verify();
result.summary.policy_stream_sha256 = createHash('sha256').update(JSON.stringify(result.rows)).digest('hex');
console.log(JSON.stringify(result.summary, null, 2));

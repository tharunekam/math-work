"use strict";
function replay(){
 const out={schema:1,graphs:{},masks:0,matching_masks:0,positive_matching_masks:0,product_repairs:0,pair_identities:0,axis_phase_checks:0,star_min_checks:0,strict_mixed_phase_vs_horizontal:0,strict_mixed_phase_vs_both:0,strict_four_choice_vs_both:0,nonmatching_masks:0,bad_label_change_checks:0,first_strict:null};
 const ck=(x,m)=>{if(!x)throw Error(m)};
 const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
 let seed=58017;const rnd=()=>seed=(Math.imul(seed,1664525)+1013904223)>>>0;
 for(let n=2;n<=5;n++){
  const N=1<<n,K=N/2,E=[],F=[],idx=new Map();
  for(let a=0;a<n;a++)for(let x=0;x<N;x++)if(!(x>>a&1)){idx.set(x*n+a,E.length);E.push([x,a])}
  const eid=(x,a)=>idx.get((x&~(1<<a))*n+a);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let x=0;x<N;x++)if(!(x&(1<<a|1<<b)))F.push({a,b,x,es:[eid(x,a),eid(x^(1<<b),a),eid(x,b),eid(x^(1<<a),b)]});
  const counts=g=>{let z=0;for(const f of F){let s=f.es.reduce((s,e)=>s+g[e],0);ck(s!==4,"square");z+=s===0}return z};
  const valid=g=>F.every(f=>!f.es.every(e=>g[e]));
  const gs=[];
  if(n<=3){for(let g=0;g<2**E.length;g++){let v=Uint8Array.from({length:E.length},(_,i)=>g>>i&1);if(valid(v))gs.push(v)}}
  else{for(let r=0;r<16;r++){const g=new Uint8Array(E.length);let ids=E.map((_,i)=>i);for(let j=ids.length-1;j>0;j--){let k=rnd()%(j+1);[ids[j],ids[k]]=[ids[k],ids[j]]}for(const e of ids){if(r%4===0&&rnd()%3===0)continue;g[e]=1;if(!valid(g))g[e]=0}gs.push(g)}}
  out.graphs[n]=gs.length;
  for(let gi=0;gi<gs.length;gi++){
   const g=gs[gi]; const oldEdges=g.reduce((s,x)=>s+x,0);
   for(let i=0;i<n;i++){
    const sites=Array.from({length:N},(_,x)=>x).filter(x=>!(x>>i&1));const mixed=F.filter(f=>f.a===i||f.b===i);let Ts=[];
    if(n<=4)Ts=Array.from({length:2**K},(_,t)=>t);
    else Ts=[0,2**K-1,...Array.from({length:40},()=>rnd()&(2**K-1))];
    for(const T of Ts){
     out.masks++;const J=g.slice();let t0=0,ts=0;for(let k=0;k<K;k++){const e=eid(sites[k],i);t0+=g[e];J[e]=T>>k&1;ts+=J[e]}
     const D=mixed.filter(f=>f.es.every(e=>J[e]));const used=new Set(),B=[],bad=[];
     for(const f of D){const a=f.a===i?f.b:f.a,x=f.x,y=x^(1<<a);if(used.has(x)||used.has(y)){bad.push(f)}else{used.add(x);used.add(y);B.push(f)}}
     if(bad.length){
      out.nonmatching_masks++;
      if(out.nonmatching_masks%31!==0||B.length>5)continue;
      const a=J.slice(),b=J.slice();for(const f of bad){const hs=f.es.filter(e=>E[e][1]!==i);a[hs[0]]=0;b[hs[1]]=0}
      for(const f of B){const e=f.es[rnd()%4];a[e]=b[e]=0}
      const za=counts(a),zb=counts(b);ck(Math.abs(za-zb)<=(n-2)*bad.length,"bad-label Lipschitz");out.bad_label_change_checks++;
      continue;
     }
     out.matching_masks++;if(!D.length)continue;out.positive_matching_masks++;if(D.length>5)continue;
     const own=new Map(),full=new Set(D),cost=D.map(()=>[0,0,0,0]),pairs=[];let fixed=0;
     for(let d=0;d<D.length;d++)for(let k=0;k<4;k++){const e=D[d].es[k];ck(!own.has(e),"disjoint");own.set(e,[d,k])}
     for(const f of F){if(full.has(f))continue;const present=f.es.filter(e=>J[e]);if(!present.length){fixed++;continue}if(present.some(e=>!own.has(e)))continue;
      ck(present.length<=2,"pair at most");if(present.length===1){const [d,k]=own.get(present[0]);cost[d][k]++}
      else{const [d,k]=own.get(present[0]),[h,l]=own.get(present[1]);ck(d!==h&&E[present[0]][1]===E[present[1]][1],"opposite distinct");pairs.push([d,k,h,l]);}
     }
     function trial(labels){
      let z=fixed;const h=J.slice();for(let d=0;d<D.length;d++){const k=labels[d];h[D[d].es[k]]=0;z+=cost[d][k]}
      for(const [d,k,h,l] of pairs)if(labels[d]===k&&labels[h]===l)z++;
      ck(z===counts(h),"pair energy");ck(h.reduce((s,x)=>s+x,0)===oldEdges+ts-t0-D.length,"edge count");out.product_repairs++;out.pair_identities++;return z;
     }
     let all=Infinity,hor=Infinity,cross=Infinity;
     for(let m=0;m<4**D.length;m++){
      const l=D.map((_,d)=>m>>(2*d)&3),z=trial(l);all=Math.min(all,z);
      if(l.every((k,d)=>E[D[d].es[k]][1]===i))cross=Math.min(cross,z);
      if(l.every((k,d)=>E[D[d].es[k]][1]!==i))hor=Math.min(hor,z);
     }
     const chosen=(d,a,b)=>{const f=D[d],k=f.es.findIndex(e=>E[e][1]===a&&parity(E[e][0])===b);ck(k>=0,"unique phase edge");return k};
     let phase=Infinity;
     for(let m=0;m<2**n;m++){
      const l=D.map((f,d)=>{const j=f.a===i?f.b:f.a,k=chosen(d,i,m>>i&1),h=chosen(d,j,m>>j&1);return cost[d][k]<=cost[d][h]?k:h});
      const want=fixed+l.reduce((s,k,d)=>s+cost[d][k],0);ck(trial(l)===want,"phase eliminates pair vacancies");phase=Math.min(phase,want);out.axis_phase_checks++;
     }
     let star=Infinity;
     for(let b=0;b<2;b++){let v=fixed;for(let j=0;j<n;j++)if(j!==i){let s=[0,0];for(let d=0;d<D.length;d++){const f=D[d];if(f.a!==j&&f.b!==j)continue;for(let c=0;c<2;c++)s[c]+=Math.min(cost[d][chosen(d,i,b)],cost[d][chosen(d,j,c)])}v+=Math.min(...s)}star=Math.min(star,v)}
     ck(star===phase&&all<=phase&&all<=hor&&all<=cross,"star optimum");out.star_min_checks++;
     if(phase<hor)out.strict_mixed_phase_vs_horizontal++;
     if(phase<Math.min(hor,cross)){out.strict_mixed_phase_vs_both++;if(!out.first_strict)out.first_strict={n,graph:gi,edges:Array.from(g).map((x,e)=>x?e:null).filter(x=>x!==null),axis:i,T,conflicts:D.length,all,phase,hor,cross}}
     if(all<Math.min(hor,cross))out.strict_four_choice_vs_both++;
    }
   }
  }
 }
 return out;
}
console.log(JSON.stringify(replay(),null,2));
